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

//! Single-threaded (`std::cell::OnceCell`-backed) [`Pair`] and [`BoxedFnConverter`] implementations.
//!
//! [`Pair`], [`BoxedFnConverter`], and [`boxed_fn_converter()`] are also re-exported at the crate
//! root as [`cached_pair::Pair`](crate::Pair),
//! [`cached_pair::BoxedFnConverter`](crate::BoxedFnConverter), and
//! [`cached_pair::boxed_fn_converter()`](crate::boxed_fn_converter).
//! If you need thread-safe (`Send` / `Sync`) variants that can be shared across threads,
//! see [`sync::Pair`](crate::sync::Pair) and
//! [`sync::BoxedFnConverter`](crate::sync::BoxedFnConverter).

use ::std::cell::OnceCell;

use crate::pair::{impl_pair_methods, CellStorage, PairInner};
use crate::StdConverter;

pub use crate::pair::{boxed_fn_converter, BoxedFnConverter};

pub(crate) struct UnsyncCell;

impl CellStorage for UnsyncCell {
    type Cell<T> = OnceCell<T>;

    fn new<T>() -> Self::Cell<T> {
        OnceCell::new()
    }

    fn from_value<T>(value: T) -> Self::Cell<T> {
        OnceCell::from(value)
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
        match cell.get() {
            Some(v) => Ok(v),
            None => {
                let v = init()?;
                Ok(cell.get_or_init(|| v))
            }
        }
    }
}

/// A pair of values where one can be converted to the other.
///
/// This data structure stores a pair or either a left or right value.
/// The left and right values can be converted to each other using the [`Converter`](crate::Converter) trait.
/// By default, the [`StdConverter`], which converts using `From` and `TryFrom` traits is used,
/// but you can use custom closures by using [`fn_converter()`](crate::fn_converter),
/// or you can implement [`Converter`](crate::Converter) for your own type.
///
/// The getter methods like [`left()`](Pair::left) and [`right()`](Pair::right) use this converter when that side's value is not present.
/// Once a value is accessed, it is cached and will not be converted again.
/// This caching can happen even in non-mutable methods.
///
/// On the other hand, the optional getter methods like [`left_opt()`](Pair::left_opt) and [`right_opt()`](Pair::right_opt)
/// do not use the converter and return the currently cached value if present, or `None` otherwise.
///
/// This variant uses [`std::cell::OnceCell`] internally and is `!Sync`.
/// For a thread-safe variant backed by [`std::sync::OnceLock`], use [`sync::Pair`](crate::sync::Pair).
/// Both types implement `From` for each other, moving any already-cached value without invoking
/// the converter.
///
/// # Mutable accessors
///
/// Note that mutable accessors like [`left_mut()`](Pair::left_mut) and [`right_mut()`](Pair::right_mut) will erase the other value.
/// This is because this pair is designed so that one side of the pair is a cache of the other side,
/// so once either side is mutated, the other side becomes dirty and should be cleared.
///
/// # Equality and hashing
///
/// `PartialEq` and `Hash` compare and hash only the currently cached state
/// `(self.left_opt(), self.right_opt())` without triggering conversion. As a result, comparing
/// or hashing a pair before and after lazy initialization (even via `&self` methods) can yield
/// different outcomes, and `Eq` is intentionally not implemented.
///
/// # Example
///
/// ```rust
/// use cached_pair::{Pair, fn_converter};
/// use std::convert::Infallible;
///
/// // Define a converter between i32 and String using fn_converter
/// let converter = fn_converter(
///     |s: &String| s.parse::<i32>(),  // String -> i32 (may fail)
///     |i: &i32| Ok::<String, Infallible>(i.to_string()),    // i32 -> String (never fails)
/// );
///
/// // Construct a pair from a left value.
/// let pair: Pair<i32, String, _> = Pair::from_left_conv(42i32, converter);
///
/// // Left value is present, but right value is not.
/// assert_eq!(pair.left_opt(), Some(&42));
/// assert_eq!(pair.right_opt(), None);
///
/// // Get a right value by converting the left value.
/// assert_eq!(pair.right(), &"42".to_string());
///
/// // Once we get the right value, it is cached.
/// assert_eq!(pair.right_opt(), Some(&"42".to_string()));
///
/// // mutable access
/// let mut pair = pair;
///
/// // Get a mutable reference to the left value.
/// *pair.left_opt_mut().unwrap() = 123;
///
/// // ...then the right value is cleared.
/// assert_eq!(pair.right_opt(), None);
/// ```
#[derive(Clone)]
pub struct Pair<L, R, C = StdConverter> {
    pub(crate) inner: PairInner<L, R, UnsyncCell>,
    pub(crate) converter: C,
}

impl_pair_methods!(Pair, UnsyncCell);

impl<L, R, C> From<crate::sync::Pair<L, R, C>> for Pair<L, R, C> {
    fn from(pair: crate::sync::Pair<L, R, C>) -> Self {
        Self {
            inner: pair.inner.convert_storage(),
            converter: pair.converter,
        }
    }
}
