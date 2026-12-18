[![Crates.io Version](https://img.shields.io/crates/v/cached-pair)](https://crates.io/crates/cached-pair)
[![docs.rs](https://img.shields.io/docsrs/cached-pair)](https://docs.rs/cached-pair/latest/cached_pair/)

# cached-pair

A simple library for caching pairs of values. Similar to `EitherOrBoth` in the [`itertools`] crate,
but with the additional assumption that both values are convertible to each other, and the conversion may be non-trivial or expensive.

For example, you can use this library to hold pairs of values that need to be kept in sync, such as a number and its string representation,
or a binary `Vec<u8>` and its base64 encoded `String`.

## Examples

### Basic Usage

```rust
use cached_pair::{Pair, fn_converter};
use std::convert::Infallible;

let converter = fn_converter(
    |s: &String| s.parse::<i32>(),  // String -> i32 (may fail)
    |i: &i32| Ok::<String, Infallible>(i.to_string()),    // i32 -> String (never fails)
);

// Create a pair from a left value
let pair: Pair<i32, String, _> = Pair::from_left_conv(42i32, converter);

// Access values. `left_opt` and `right_opt` methods return `Some` if the value is available,
// but do not try to perform the conversion if it's not available.
assert_eq!(pair.left_opt(), Some(&42));
assert_eq!(pair.right_opt(), None);

// `(try_)left` and `(try_)right` methods try to perform the conversion if it's not available,
// so they do not return `Option` values.
assert_eq!(pair.try_left(), Ok(&42));
assert_eq!(pair.right(), &"42".to_string());

// The converted value is now cached, so `right_opt` returns `Some`.
assert_eq!(pair.right_opt(), Some(&"42".to_string()));
```

### Using the `From` and `TryFrom` traits

For types that implement the `TryFrom` traits, you can use the default `StdConverter`.

```rust
use cached_pair::Pair;

// Define types that implement TryFrom for each other
#[derive(Debug, PartialEq)]
struct Small(u8);

#[derive(Debug, PartialEq)]
struct Large(u32);

impl TryFrom<&Large> for Small {
    type Error = std::num::TryFromIntError;
    fn try_from(value: &Large) -> Result<Self, Self::Error> {
        value.0.try_into().map(Small)
    }
}

impl From<&Small> for Large {
    fn from(value: &Small) -> Self {
        Large(value.0 as u32)
    }
}

// Create a pair of `(Small, Large)` using the default StdConverter.
// Left (small) to right (large) conversion is infallible.
let pair: Pair<Small, Large> = Pair::from_left(Small(42));
assert_eq!(pair.right(), &Large(42));

// Conversion from right (large) to left (small) may fail if the value is too large.
let pair: Pair<Small, Large> = Pair::from_right(Large(300));
assert!(pair.try_left().is_err());
```

### Thread-safe `sync::Pair`

`cached_pair::Pair` uses `std::cell::OnceCell` internally and is not `Sync`.
If you need to share a pair across multiple threads (for example, inside `Arc`), use
`cached_pair::sync::Pair`, which is backed by `std::sync::OnceLock`:

```rust
use cached_pair::{fn_converter, sync::Pair};
use std::convert::Infallible;
use std::sync::Arc;

let converter = fn_converter(
    |s: &String| s.parse::<i32>(),
    |i: &i32| Ok::<String, Infallible>(i.to_string()),
);

let pair = Arc::new(Pair::from_right_conv("42".to_string(), converter));

let pair2 = Arc::clone(&pair);
std::thread::spawn(move || {
    assert_eq!(pair2.try_left(), Ok(&42));
})
.join()
.unwrap();

assert_eq!(pair.left_opt(), Some(&42));
```

Like `std::sync::OnceLock`, `sync::Pair<L, R, C>` implements `Send` when `L, R, C: Send` and
`Sync` when `L, R: Send + Sync` and `C: Sync`, while remaining usable with `!Send` / `!Sync`
types on a single thread. `Pair` and `sync::Pair` also implement `From` for each other, moving
any already-cached value without invoking the converter.

If you need a nameable closure converter type that can also be shared across threads, use
`cached_pair::sync::BoxedFnConverter` (created via `cached_pair::sync::boxed_fn_converter()`)
instead of `cached_pair::BoxedFnConverter`, which is `!Send` and `!Sync`.

## Features

- `itertools`: Re-exports `itertools::EitherOrBoth` instead of using the built-in `EitherOrBoth` enum.
- `nightly`: Uses `#![feature(once_cell_try)]` (`OnceLock::get_or_try_init`) directly, avoiding the auxiliary `Mutex<()>` inside `sync::Pair`. Requires a nightly Rust toolchain (do not enable `--all-features` on stable).

[`itertools`]: https://crates.io/crates/itertools
