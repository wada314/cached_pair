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

#![cfg_attr(feature = "nightly", feature(once_cell_try))]

//! A pair of values where one can be converted to the other, caching the converted value.
//!
//! This crate provides two `Pair` types depending on your concurrency requirements:
//!
//! - [`Pair`] (re-exported from [`unsync::Pair`]): Single-threaded implementation backed by
//!   [`std::cell::OnceCell`]. It is `!Sync`.
//! - [`sync::Pair`]: Thread-safe implementation backed by [`std::sync::OnceLock`]. It implements
//!   `Send` when `L, R, C: Send` and `Sync` when `L, R: Send + Sync` and `C: Sync`, while also
//!   supporting `!Send` / `!Sync` types on a single thread.
//!
//! Both types implement `From` for each other, moving any already-cached value between storage
//! modes without invoking the converter.
//!
//! For type-erased closure converters with a nameable type, use [`BoxedFnConverter`] /
//! [`boxed_fn_converter()`] (also re-exported in [`unsync`]) for single-threaded usage, or
//! [`sync::BoxedFnConverter`] / [`sync::boxed_fn_converter()`] for thread-safe (`Send + Sync`)
//! usage.
//!
//! # Features
//!
//! - `itertools`: Re-exports `itertools::EitherOrBoth` instead of defining a local [`EitherOrBoth`].
//! - `nightly`: Uses `#![feature(once_cell_try)]` (`OnceLock::get_or_try_init`) directly inside
//!   [`sync::Pair`], avoiding the auxiliary `Mutex<()>`. Requires a nightly Rust toolchain.

mod pair;
pub mod sync;
pub mod unsync;

pub use pair::{
    boxed_fn_converter, fn_converter, BoxedFnConverter, Converter, EitherOrBoth, FnConverter,
    StdConverter,
};
pub use unsync::Pair;
