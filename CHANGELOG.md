## [0.15.0]

### Added

- Added a thread-safe `sync::Pair` backed by `std::sync::OnceLock`, along with `sync` and `unsync` modules (`Pair` remains re-exported at the crate root).
- Added `From` conversions between `Pair` (`unsync::Pair`) and `sync::Pair`, moving any already-cached value without invoking the converter.
- Added thread-safe `sync::BoxedFnConverter` and `sync::boxed_fn_converter()`, re-exported `BoxedFnConverter` and `boxed_fn_converter()` in `unsync`, and implemented `From<sync::BoxedFnConverter>` for `BoxedFnConverter`.
- Added an opt-in `nightly` Cargo feature to use `#![feature(once_cell_try)]` (`OnceLock::get_or_try_init`) directly in `sync::Pair` without the auxiliary `Mutex<()>`.

### Changed

- Removed internal `unsafe` code from `Pair` and improved drop/panic safety in `try_extract_*` methods.
- Set `rust-version = "1.70"` in `Cargo.toml`.
- Updated `PartialEq` self-comparison to use a single snapshot so reflexivity holds even under concurrent initialization.

## [0.14.0]

### Changed

- Added a Cargo.toml feature `itertools` to decide whether to depend on the `itertools` crate.
  - The only dependency to `itertools` is for the `EitherOrBoth` type. It might be too much if you just want to use this crate.
  - The default behavior is not to depend on the `itertools` crate.

## [0.13.0]

### Changed

- The `Converter` trait's `ToLeftError` and `ToRightError` type now not requires the lifetime parameter.
- Overhauled the method signatures according to the changes in above.

## [0.12.0]

### Changed

- Reduced the type parameters for the converter types.
  - `StdConverter` does not need type parameters anymore; thus it can be constructed with just a type name.

## [0.11.0]

### Added

- Added `converter` and `converter_mut` methods to `Pair`

## [0.10.0]

### Added

- Added `extract_left` and its variants methods to `Pair`, which allows you to take the left value out of the pair and leave the right value behind.

## [0.9.0]

### Changed

- Loosened the Default and Clone conditions for the converter types

## [0.8.0]

### Added

- Introduced a new `Converter` trait as a type parameter for `Pair`
- Added more robust test cases to improve code reliability

### Changed

- Marked methods with `_with` suffix as `unsafe` to clarify safety requirements

### Fun fact

- Most of the code in this version was written by an AI assistant (Cursor). A true `Pair` programming between human and AI! 🤖✨
- ↑ This joke is also written by an AI assistant (Cursor).
