// Copyright 2021 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Thread-safe (`std::sync::OnceLock`-backed) [`Pair`] implementation.
//!
//! [`sync::Pair`](Pair) mirrors [`cached_pair::Pair`](crate::Pair), but uses
//! [`std::sync::OnceLock`] internally so that pairs can be safely shared and lazily converted
//! across multiple threads.
//!
//! # `Send` and `Sync` behavior
//!
//! `sync::Pair<L, R, C>` does not add extra `Send` or `Sync` bounds on its type definition or
//! methods. Instead, auto-trait propagation follows [`std::sync::OnceLock`]:
//!
//! - `Pair<L, R, C>: Send` when `L: Send`, `R: Send`, and `C: Send`.
//! - `Pair<L, R, C>: Sync` when `L: Send + Sync`, `R: Send + Sync`, and `C: Sync`.
//!
//! Non-`Send` and non-`Sync` types (such as `Rc<T>` or bump-allocated references) remain usable
//! on a single thread with this type.
//!
//! # Concurrent initialization semantics
//!
//! - **Single execution**: When multiple threads concurrently request conversion on an
//!   uninitialized side, at most one conversion runs at a time, and only one successful value is
//!   stored and returned as `&L` / `&R` to all callers.
//! - **Retry on error or panic**: Like `OnceLock::get_or_try_init`, if conversion returns `Err`
//!   or panics, the cell remains uninitialized and is never poisoned; subsequent calls can retry
//!   the conversion.
//! - **Re-entrancy**: Re-entrantly initializing the same `Pair` from inside its own converter or
//!   `*_with` closure is unspecified and may deadlock or panic (matching `std::sync::OnceLock`
//!   and `std::sync::Mutex`).

#[cfg(test)]
mod tests;

#[cfg(not(feature = "nightly"))]
use ::std::sync::Mutex;
use ::std::sync::OnceLock;

use crate::pair::{impl_pair_methods, CellStorage, PairInner};
use crate::StdConverter;

// On stable, `init_lock: Mutex<()>` adds 8-16 bytes of overhead per cell on typical 64-bit
// platforms so `get_or_try_init` guarantees single execution with zero external dependencies and
// zero `unsafe`. The opt-in `nightly` feature omits this mutex via `OnceLock::get_or_try_init`.
pub(crate) struct TryOnceLock<T> {
    cell: OnceLock<T>,
    #[cfg(not(feature = "nightly"))]
    init_lock: Mutex<()>,
}

impl<T> TryOnceLock<T> {
    fn new() -> Self {
        Self {
            cell: OnceLock::new(),
            #[cfg(not(feature = "nightly"))]
            init_lock: Mutex::new(()),
        }
    }

    fn from_value(value: T) -> Self {
        Self {
            cell: OnceLock::from(value),
            #[cfg(not(feature = "nightly"))]
            init_lock: Mutex::new(()),
        }
    }

    fn get(&self) -> Option<&T> {
        self.cell.get()
    }

    fn take(&mut self) -> Option<T> {
        self.cell.take()
    }

    fn into_inner(self) -> Option<T> {
        self.cell.into_inner()
    }

    fn get_or_try_init<E, F>(&self, init: F) -> Result<&T, E>
    where
        F: FnOnce() -> Result<T, E>,
    {
        #[cfg(feature = "nightly")]
        {
            self.cell.get_or_try_init(init)
        }
        #[cfg(not(feature = "nightly"))]
        {
            if let Some(v) = self.cell.get() {
                return Ok(v);
            }
            // Ignore mutex poisoning so a panicked initializer leaves the cell retryable,
            // matching `OnceLock`'s non-poisoning behavior.
            let _guard = self.init_lock.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(v) = self.cell.get() {
                return Ok(v);
            }
            let v = init()?;
            Ok(self.cell.get_or_init(|| v))
        }
    }
}

impl<T: Clone> Clone for TryOnceLock<T> {
    fn clone(&self) -> Self {
        Self {
            cell: self.cell.clone(),
            #[cfg(not(feature = "nightly"))]
            init_lock: Mutex::new(()),
        }
    }
}

pub(crate) struct SyncCell;

impl CellStorage for SyncCell {
    type Cell<T> = TryOnceLock<T>;

    fn new<T>() -> Self::Cell<T> {
        TryOnceLock::new()
    }

    fn from_value<T>(value: T) -> Self::Cell<T> {
        TryOnceLock::from_value(value)
    }

    fn get<T>(cell: &Self::Cell<T>) -> Option<&T> {
        cell.get()
    }

    fn take<T>(cell: &mut Self::Cell<T>) -> Option<T> {
        cell.take()
    }

    fn into_inner<T>(cell: Self::Cell<T>) -> Option<T> {
        cell.into_inner()
    }

    fn clone_cell<T: Clone>(cell: &Self::Cell<T>) -> Self::Cell<T> {
        cell.clone()
    }

    fn get_or_try_init<T, E, F>(cell: &Self::Cell<T>, init: F) -> Result<&T, E>
    where
        F: FnOnce() -> Result<T, E>,
    {
        cell.get_or_try_init(init)
    }
}

/// A thread-safe pair of values where one can be converted to the other.
///
/// This is the [`std::sync::OnceLock`]-backed counterpart to [`cached_pair::Pair`](crate::Pair).
/// It provides the same lazy conversion, caching, and `&mut` invalidation semantics, while
/// allowing concurrent shared access (`&self`) across threads when `L`, `R`, and `C` are
/// thread-safe (`L: Send + Sync`, `R: Send + Sync`, `C: Sync`).
///
/// Like [`std::sync::OnceLock`], `sync::Pair` does not impose `Send` or `Sync` bounds on the
/// type itself or its methods, so `!Send` / `!Sync` types can also be stored and accessed on a
/// single thread.
/// Both `sync::Pair` and [`unsync::Pair`](crate::unsync::Pair) implement `From` for each other,
/// moving any already-cached value without invoking the converter.
///
/// # Concurrent initialization
///
/// Concurrent calls to [`try_left()`](Pair::try_left), [`try_right()`](Pair::try_right),
/// [`left()`](Pair::left), or [`right()`](Pair::right) synchronize initialization so the
/// converter runs at most once upon success. If a conversion fails with `Err` or panics, the
/// cell remains uninitialized (unpoisoned) so subsequent calls may retry.
///
/// Re-entrantly initializing the same pair from inside its own conversion function is not
/// supported; the outcome is unspecified and may deadlock or panic.
///
/// # Equality and hashing
///
/// `PartialEq` and `Hash` inspect only the currently cached state
/// `(self.left_opt(), self.right_opt())` without triggering conversion. As a result, comparing
/// or hashing a pair can change if another thread concurrently initializes the opposite side (and
/// `Eq` is intentionally not implemented). Self-comparison `p == p` uses a single snapshot so
/// reflexivity holds even under concurrent initialization (except when the underlying values
/// themselves are non-reflexive, such as `f64::NAN`).
///
/// # Example
///
/// ```rust
/// use cached_pair::{fn_converter, sync::Pair};
/// use std::convert::Infallible;
/// use std::sync::Arc;
///
/// let converter = fn_converter(
///     |s: &String| s.parse::<i32>(),
///     |i: &i32| Ok::<String, Infallible>(i.to_string()),
/// );
///
/// let pair = Arc::new(Pair::from_right_conv("42".to_string(), converter));
///
/// let handles: Vec<_> = (0..4)
///     .map(|_| {
///         let pair = Arc::clone(&pair);
///         std::thread::spawn(move || {
///             assert_eq!(pair.try_left(), Ok(&42));
///         })
///     })
///     .collect();
///
/// for h in handles {
///     h.join().unwrap();
/// }
///
/// assert_eq!(pair.left_opt(), Some(&42));
/// ```
#[derive(Clone)]
pub struct Pair<L, R, C = StdConverter> {
    pub(crate) inner: PairInner<L, R, SyncCell>,
    pub(crate) converter: C,
}

impl_pair_methods!(Pair, SyncCell);

impl<L, R, C> From<crate::unsync::Pair<L, R, C>> for Pair<L, R, C> {
    fn from(pair: crate::unsync::Pair<L, R, C>) -> Self {
        Self {
            inner: pair.inner.convert_storage(),
            converter: pair.converter,
        }
    }
}
