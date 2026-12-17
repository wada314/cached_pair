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

use crate::*;
use ::std::convert::Infallible;
use ::std::num::TryFromIntError;

#[derive(Debug, Clone, PartialEq, Default)]
struct Small(u8);

#[derive(Debug, Clone, PartialEq, Default)]
struct Large(u32);

impl TryFrom<&Large> for Small {
    type Error = TryFromIntError;

    fn try_from(value: &Large) -> Result<Self, Self::Error> {
        value.0.try_into().map(Small)
    }
}

impl From<&Small> for Large {
    fn from(value: &Small) -> Self {
        Large(value.0 as u32)
    }
}

#[test]
fn test_std_converter() {
    let converter = StdConverter;

    // Small -> Large (infallible)
    assert_eq!(converter.convert_to_right(&Small(42)), Ok(Large(42)));

    // Large -> Small (fallible, success case)
    assert_eq!(converter.convert_to_left(&Large(200)), Ok(Small(200)));

    // Large -> Small (fallible, error case)
    assert!(converter.convert_to_left(&Large(300)).is_err());
}

#[test]
fn test_fn_converter() {
    // Converting i32 to u8 subtracts 10, converting u8 to i32 adds 10
    let converter = fn_converter(
        |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32).wrapping_add(10)) },
        |i: &i32| -> Result<u8, TryFromIntError> { i.wrapping_sub(10).try_into() },
    );

    // i32 -> u8 (subtract 10)
    assert_eq!(converter.convert_to_right(&42), Ok(32));

    // u8 -> i32 (add 10)
    assert_eq!(converter.convert_to_left(&32), Ok(42));

    // Error case: value out of range
    assert!(converter.convert_to_right(&300).is_err());
}

#[test]
fn test_boxed_fn_converter() {
    // Converting i32 to u8 subtracts 100, converting u8 to i32 adds 100
    let converter = boxed_fn_converter(
        |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32).wrapping_add(100)) },
        |i: &i32| -> Result<u8, TryFromIntError> { i.wrapping_sub(100).try_into() },
    );

    // i32 -> u8 (subtract 100)
    assert_eq!(converter.convert_to_right(&150), Ok(50));

    // u8 -> i32 (add 100)
    assert_eq!(converter.convert_to_left(&50), Ok(150));

    // Error case: value out of range
    assert!(converter.convert_to_right(&50).is_err());
}

#[test]
fn test_pair_basic() {
    // Test from_left constructor
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.left_opt(), Some(&Small(42)));
    assert_eq!(pair.right_opt(), None);

    // Test from_right constructor
    let pair = Pair::<Small, Large>::from_right(Large(100));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(100)));
}

#[test]
fn test_pair_try_conversion() {
    // Test when pair has only left value
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_right(), Ok(&Large(42))); // Conversion succeeds
    assert_eq!(pair.try_left(), Ok(&Small(42))); // Already exists
    assert_eq!(pair.right_opt(), Some(&Large(42))); // Value is now cached

    // Test when pair has only right value (success case)
    let pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_left(), Ok(&Small(200))); // Conversion succeeds
    assert_eq!(pair.try_right(), Ok(&Large(200))); // Already exists
    assert_eq!(pair.left_opt(), Some(&Small(200))); // Value is now cached

    // Test when pair has only right value (failure case)
    let pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_left().is_err()); // Conversion fails (value too large)
    assert_eq!(pair.try_right(), Ok(&Large(300))); // Already exists
    assert_eq!(pair.left_opt(), None); // No value is cached after failure

    // Test when pair has both values
    let pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.right(); // Fill the right value
    assert_eq!(pair.try_right(), Ok(&Large(42))); // Convert and cache right value
    assert_eq!(pair.try_left(), Ok(&Small(42))); // Left value exists
    assert_eq!(pair.try_right(), Ok(&Large(42))); // Right value is cached
}

#[test]
fn test_pair_try_into() {
    // Test try_into_right from left value
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_into_right(), Ok(Large(42)));

    // Test try_into_left from right value (success case)
    let pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_into_left(), Ok(Small(200)));

    // Test try_into_left from right value (failure case)
    let pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_into_left().is_err());

    // Test try_into_right when both values exist
    let pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.try_right(); // Cache the right value
    assert_eq!(pair.try_into_right(), Ok(Large(42)));

    // Test try_into_left when both values exist
    let pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left(); // Cache the left value
    assert_eq!(pair.try_into_left(), Ok(Small(200)));
}

#[test]
fn test_pair_try_mut() {
    // Test try_left_mut when pair has only left value
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let left = pair.try_left_mut().unwrap();
    *left = Small(43);
    assert_eq!(pair.left_opt(), Some(&Small(43)));
    assert_eq!(pair.right_opt(), None);

    // Test try_right_mut when pair has only right value
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let right = pair.try_right_mut().unwrap();
    *right = Large(201);
    assert_eq!(pair.right_opt(), Some(&Large(201)));
    assert_eq!(pair.left_opt(), None);

    // Test try_left_mut when pair has only right value (success case)
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let left = pair.try_left_mut().unwrap();
    *left = Small(42);
    assert_eq!(pair.left_opt(), Some(&Small(42)));
    assert_eq!(pair.right_opt(), None); // Right value is cleared

    // Test try_left_mut when pair has only right value (failure case)
    let mut pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_left_mut().is_err());
    assert_eq!(pair.right_opt(), Some(&Large(300))); // Right value is preserved

    // Test try_right_mut when pair has both values
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.try_right(); // Cache the right value
    assert_eq!(pair.right_opt(), Some(&Large(42)));
    let right = pair.try_right_mut().unwrap();
    *right = Large(43);
    assert_eq!(pair.right_opt(), Some(&Large(43)));
    assert_eq!(pair.left_opt(), None); // Left value is cleared

    // Test try_left_mut when pair has both values
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left(); // Cache the left value
    assert_eq!(pair.left_opt(), Some(&Small(200)));
    let left = pair.try_left_mut().unwrap();
    *left = Small(201);
    assert_eq!(pair.left_opt(), Some(&Small(201)));
    assert_eq!(pair.right_opt(), None); // Right value is cleared
}

#[test]
fn test_pair_opt_mut() {
    // Test left_opt_mut when pair has only left value
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let left = pair.left_opt_mut().unwrap();
    *left = Small(43);
    assert_eq!(pair.left_opt(), Some(&Small(43)));
    assert_eq!(pair.right_opt(), None);

    // Test right_opt_mut when pair has only right value
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let right = pair.right_opt_mut().unwrap();
    *right = Large(201);
    assert_eq!(pair.right_opt(), Some(&Large(201)));
    assert_eq!(pair.left_opt(), None);

    // Test left_opt_mut when pair has only right value
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.left_opt_mut(), None);
    assert_eq!(pair.right_opt(), Some(&Large(200))); // Right value is preserved

    // Test right_opt_mut when pair has only left value
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.right_opt_mut(), None);
    assert_eq!(pair.left_opt(), Some(&Small(42))); // Left value is preserved

    // Test left_opt_mut when pair has both values
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.try_right(); // Cache the right value
    assert_eq!(pair.right_opt(), Some(&Large(42)));
    let left = pair.left_opt_mut().unwrap();
    *left = Small(43);
    assert_eq!(pair.left_opt(), Some(&Small(43)));
    assert_eq!(pair.right_opt(), None); // Right value is cleared

    // Test right_opt_mut when pair has both values
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left(); // Cache the left value
    assert_eq!(pair.left_opt(), Some(&Small(200)));
    let right = pair.right_opt_mut().unwrap();
    *right = Large(201);
    assert_eq!(pair.right_opt(), Some(&Large(201)));
    assert_eq!(pair.left_opt(), None); // Left value is cleared
}

#[test]
fn test_try_extract_left() {
    let mut pair = Pair::<Small, Large>::from_left(Small(42));

    // When only left value exists, conversion to right is needed
    assert_eq!(pair.try_extract_left(), Ok(Some(Small(42))));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(42)));

    // When both values exist
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_right(), Ok(&Large(42))); // Cache right value
    assert_eq!(pair.try_extract_left(), Ok(Some(Small(42))));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(42)));

    // When left value doesn't exist
    let mut pair = Pair::<Small, Large>::from_right(Large(100));
    assert_eq!(pair.try_extract_left(), Ok(None));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(100)));
}

#[test]
fn test_try_extract_right() {
    let mut pair = Pair::<Small, Large>::from_right(Large(200));

    // When only right value exists, conversion to left is needed
    assert_eq!(pair.try_extract_right(), Ok(Some(Large(200))));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&Small(200)));

    // When both values exist
    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_left(), Ok(&Small(200))); // Cache left value
    assert_eq!(pair.try_extract_right(), Ok(Some(Large(200))));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&Small(200)));

    // When right value doesn't exist
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_extract_right(), Ok(None));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&Small(42)));

    // When conversion fails
    let mut pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_extract_right().is_err());
}

#[test]
fn test_pair_method_existence() {
    // Define types with infallible conversions for testing
    #[derive(Debug, Clone, PartialEq, Default)]
    struct A(u32);

    #[derive(Debug, Clone, PartialEq, Default)]
    struct B(u32);

    impl From<&A> for B {
        fn from(value: &A) -> Self {
            B(value.0)
        }
    }

    impl From<&B> for A {
        fn from(value: &B) -> Self {
            A(value.0)
        }
    }

    let pair = Pair::<A, B>::from_left(A(42));
    let mut pair_mut = Pair::<A, B>::from_left(A(42));

    // Basic constructors
    let _: Pair<A, B> = Pair::from_left(A(42));
    let _: Pair<A, B> = Pair::from_right(B(100));
    let _: Pair<A, B> = Pair::from_left_conv(A(42), StdConverter);
    let _: Pair<A, B> = Pair::from_right_conv(B(100), StdConverter);

    // Reference getters
    let _: Option<&A> = pair.left_opt();
    let _: Option<&B> = pair.right_opt();
    let _: Result<&A, Infallible> = pair.try_left();
    let _: Result<&B, Infallible> = pair.try_right();
    let _: &A = Pair::<A, B>::from_left(A(42)).left();
    let _: &B = Pair::<A, B>::from_right(B(100)).right();
    let _: &A = unsafe { pair.left_with(|r| A(r.0)) };
    let _: &B = unsafe { pair.right_with(|l| B(l.0)) };
    let _: Result<&A, &str> = unsafe { pair.try_left_with(|r| Ok(A(r.0))) };
    let _: Result<&B, &str> = unsafe { pair.try_right_with(|l| Ok(B(l.0))) };

    // Mutable reference getters
    let _: Option<&mut A> = pair_mut.left_opt_mut();
    let _: Option<&mut B> = pair_mut.right_opt_mut();
    let _: Result<&mut A, Infallible> = pair_mut.try_left_mut();
    let _: Result<&mut B, Infallible> = pair_mut.try_right_mut();
    let _: &mut A = pair_mut.left_mut();
    let _: &mut B = pair_mut.right_mut();
    let _: Result<&mut A, &str> = unsafe { pair_mut.try_left_mut_with(|r| Ok(A(r.0))) };
    let _: Result<&mut B, &str> = unsafe { pair_mut.try_right_mut_with(|l| Ok(B(l.0))) };
    let _: &mut A = unsafe { pair_mut.left_mut_with(|r| A(r.0)) };
    let _: &mut B = unsafe { pair_mut.right_mut_with(|l| B(l.0)) };

    // Into variants (using infallible conversions)
    let pair = Pair::<A, B>::from_left(A(42));
    let _: Result<A, Infallible> = pair.try_into_left();
    let pair = Pair::<A, B>::from_left(A(42));
    let _: Result<B, Infallible> = pair.try_into_right();

    // Using a pair with infallible conversions for into_left/into_right
    let converter = fn_converter(
        |_: &B| -> Result<A, Infallible> { Ok(A(42)) },
        |_: &A| -> Result<B, Infallible> { Ok(B(42)) },
    );
    let pair = Pair::from_left_conv(A(42), converter.clone());
    let _: A = pair.into_left();
    let pair = Pair::from_left_conv(A(42), converter);
    let _: B = pair.into_right();

    // Testing with_* methods
    let pair = Pair::<A, B>::from_left(A(42));
    let _: Result<A, &str> = unsafe { pair.clone().try_into_left_with(|r| Ok(A(r.0))) };
    let _: Result<B, &str> = unsafe { pair.clone().try_into_right_with(|l| Ok(B(l.0))) };
    let _: A = unsafe { pair.clone().into_left_with(|r| A(r.0)) };
    let _: B = unsafe { pair.clone().into_right_with(|l| B(l.0)) };

    // Extract methods (renamed from Clear methods)
    let _: Option<A> = pair_mut.extract_left();
    let _: Option<B> = pair_mut.extract_right();
    let _: Result<Option<A>, Infallible> = pair_mut.try_extract_left();
    let _: Result<Option<B>, Infallible> = pair_mut.try_extract_right();
    let _: Option<A> = unsafe { pair_mut.extract_left_with(|r| B(r.0)) };
    let _: Option<B> = unsafe { pair_mut.extract_right_with(|l| A(l.0)) };
    let _: Result<Option<A>, &str> = unsafe { pair_mut.try_extract_left_with(|r| Ok(B(r.0))) };
    let _: Result<Option<B>, &str> = unsafe { pair_mut.try_extract_right_with(|l| Ok(A(l.0))) };

    // Other methods
    let _: EitherOrBoth<&A, &B> = pair.as_ref();
}

#[test]
fn test_from_pair_into_either_or_both() {
    // From left only (uncached)
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(EitherOrBoth::from(pair), EitherOrBoth::Left(Small(42)));

    // From left with cached right
    let pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.right();
    assert_eq!(
        EitherOrBoth::from(pair),
        EitherOrBoth::Both(Small(42), Large(42))
    );

    // From right only (uncached)
    let pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(EitherOrBoth::from(pair), EitherOrBoth::Right(Large(200)));

    // From right with cached left
    let pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left();
    assert_eq!(
        EitherOrBoth::from(pair),
        EitherOrBoth::Both(Small(200), Large(200))
    );
}

#[test]
fn test_try_extract_drop_and_panic_safety() {
    use ::std::panic::{catch_unwind, AssertUnwindSafe};

    let converter = fn_converter(
        |r: &String| -> Result<String, &'static str> {
            match r.as_str() {
                "err" => Err("to_left_error"),
                "panic" => panic!("to_left_panic"),
                _ => Ok(format!("left:{r}")),
            }
        },
        |l: &String| -> Result<String, &'static str> {
            match l.as_str() {
                "err" => Err("to_right_error"),
                "panic" => panic!("to_right_panic"),
                _ => Ok(format!("right:{l}")),
            }
        },
    );

    // Extract left when conversion succeeds (uncached)
    let mut pair = Pair::from_left_conv(String::from("val"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_left_with(|l| converter.convert_to_right(l)) },
        Ok(Some(String::from("val")))
    );
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&String::from("right:val")));

    // Extract left when right is already cached
    let mut pair = Pair::from_left_conv(String::from("val"), converter.clone());
    assert_eq!(pair.try_right(), Ok(&String::from("right:val")));
    assert_eq!(
        unsafe {
            pair.try_extract_left_with(|_| -> Result<String, &'static str> {
                unreachable!("cached right value should be reused")
            })
        },
        Ok(Some(String::from("val")))
    );
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&String::from("right:val")));

    // Extract right when conversion succeeds (uncached)
    let mut pair = Pair::from_right_conv(String::from("val"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_right_with(|r| converter.convert_to_left(r)) },
        Ok(Some(String::from("val")))
    );
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&String::from("left:val")));

    // Extract right when left is already cached
    let mut pair = Pair::from_right_conv(String::from("val"), converter.clone());
    assert_eq!(pair.try_left(), Ok(&String::from("left:val")));
    assert_eq!(
        unsafe {
            pair.try_extract_right_with(|_| -> Result<String, &'static str> {
                unreachable!("cached left value should be reused")
            })
        },
        Ok(Some(String::from("val")))
    );
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&String::from("left:val")));

    // Extract left when conversion returns Err (original value preserved)
    let mut pair = Pair::from_left_conv(String::from("err"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_left_with(|l| converter.convert_to_right(l)) },
        Err("to_right_error")
    );
    assert_eq!(pair.left_opt(), Some(&String::from("err")));
    assert_eq!(pair.right_opt(), None);

    // Extract right when conversion returns Err (original value preserved)
    let mut pair = Pair::from_right_conv(String::from("err"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_right_with(|r| converter.convert_to_left(r)) },
        Err("to_left_error")
    );
    assert_eq!(pair.right_opt(), Some(&String::from("err")));
    assert_eq!(pair.left_opt(), None);

    // Extract left when conversion panics (original value remains intact and drops cleanly)
    let mut pair = Pair::from_left_conv(String::from("panic"), converter.clone());
    let res = catch_unwind(AssertUnwindSafe(|| unsafe {
        pair.try_extract_left_with(|l| converter.convert_to_right(l))
    }));
    assert!(res.is_err());
    assert_eq!(pair.left_opt(), Some(&String::from("panic")));
    assert_eq!(pair.right_opt(), None);

    // Extract right when conversion panics (original value remains intact and drops cleanly)
    let mut pair = Pair::from_right_conv(String::from("panic"), converter.clone());
    let res = catch_unwind(AssertUnwindSafe(|| unsafe {
        pair.try_extract_right_with(|r| converter.convert_to_left(r))
    }));
    assert!(res.is_err());
    assert_eq!(pair.right_opt(), Some(&String::from("panic")));
    assert_eq!(pair.left_opt(), None);
}

#[test]
fn test_once_cell_get_or_try_init_reentrant() {
    use crate::pair::CellStorage;
    use crate::unsync::UnsyncCell;
    use ::std::cell::OnceCell;

    let cell = OnceCell::new();
    let result = UnsyncCell::get_or_try_init(&cell, || {
        assert_eq!(
            UnsyncCell::get_or_try_init(&cell, || Ok::<i32, ()>(1)),
            Ok(&1)
        );
        Ok::<i32, ()>(2)
    });
    assert_eq!(result, Ok(&1));
    assert_eq!(cell.get(), Some(&1));
}
