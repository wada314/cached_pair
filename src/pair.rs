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

#[cfg(test)]
mod tests;

use ::std::convert::Infallible;
use ::std::fmt::Debug;
use ::std::mem;

/// Re-exporting from [`itertools`] crate.
///
/// [`itertools`]: https://docs.rs/itertools/latest/itertools/
#[cfg(feature = "itertools")]
pub use ::itertools::EitherOrBoth;

/// A simple enum that represents a left value, a right value, or both.
#[cfg(not(feature = "itertools"))]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum EitherOrBoth<L, R> {
    /// Both left and right values are present.
    Both(L, R),
    /// Only the left value is present.
    Left(L),
    /// Only the right value is present.
    Right(R),
}

/// Internal abstraction over single-assignment cell storage (`OnceCell` vs `OnceLock`).
pub(crate) trait CellStorage {
    type Cell<T>;

    fn new<T>() -> Self::Cell<T>;
    fn from_value<T>(value: T) -> Self::Cell<T>;
    fn get<T>(cell: &Self::Cell<T>) -> Option<&T>;
    fn take<T>(cell: &mut Self::Cell<T>) -> Option<T>;
    fn into_inner<T>(cell: Self::Cell<T>) -> Option<T>;
    fn clone_cell<T: Clone>(cell: &Self::Cell<T>) -> Self::Cell<T>;
    fn get_or_try_init<T, E, F>(cell: &Self::Cell<T>, init: F) -> Result<&T, E>
    where
        F: FnOnce() -> Result<T, E>;
}

pub(crate) enum PairInner<L, R, S: CellStorage> {
    GivenLeft { left: L, right_cell: S::Cell<R> },
    GivenRight { left_cell: S::Cell<L>, right: R },
}

impl<L: Clone, R: Clone, S: CellStorage> Clone for PairInner<L, R, S> {
    fn clone(&self) -> Self {
        match self {
            Self::GivenLeft { left, right_cell } => Self::GivenLeft {
                left: left.clone(),
                right_cell: S::clone_cell(right_cell),
            },
            Self::GivenRight { left_cell, right } => Self::GivenRight {
                left_cell: S::clone_cell(left_cell),
                right: right.clone(),
            },
        }
    }
}

impl<L, R, S: CellStorage> PairInner<L, R, S> {
    pub(crate) fn from_left(left: L) -> Self {
        Self::GivenLeft {
            left,
            right_cell: S::new(),
        }
    }

    pub(crate) fn from_right(right: R) -> Self {
        Self::GivenRight {
            left_cell: S::new(),
            right,
        }
    }

    pub(crate) fn left_opt(&self) -> Option<&L> {
        match self {
            Self::GivenLeft { left, .. } => Some(left),
            Self::GivenRight { left_cell, .. } => S::get(left_cell),
        }
    }

    pub(crate) fn right_opt(&self) -> Option<&R> {
        match self {
            Self::GivenLeft { right_cell, .. } => S::get(right_cell),
            Self::GivenRight { right, .. } => Some(right),
        }
    }

    pub(crate) fn left_opt_mut(&mut self) -> Option<&mut L> {
        match self {
            Self::GivenLeft { left, right_cell } => {
                let _ = S::take(right_cell);
                Some(left)
            }
            Self::GivenRight { left_cell, .. } => {
                let left = S::take(left_cell)?;
                *self = Self::from_left(left);
                if let Self::GivenLeft { left, .. } = self {
                    Some(left)
                } else {
                    unreachable!()
                }
            }
        }
    }

    pub(crate) fn right_opt_mut(&mut self) -> Option<&mut R> {
        match self {
            Self::GivenLeft { right_cell, .. } => {
                let right = S::take(right_cell)?;
                *self = Self::from_right(right);
                if let Self::GivenRight { right, .. } = self {
                    Some(right)
                } else {
                    unreachable!()
                }
            }
            Self::GivenRight { right, left_cell } => {
                let _ = S::take(left_cell);
                Some(right)
            }
        }
    }

    pub(crate) fn try_left_with<F: FnOnce(&R) -> Result<L, E>, E>(&self, f: F) -> Result<&L, E> {
        match self {
            Self::GivenLeft { left, .. } => Ok(left),
            Self::GivenRight { left_cell, right } => S::get_or_try_init(left_cell, || f(right)),
        }
    }

    pub(crate) fn try_right_with<F: FnOnce(&L) -> Result<R, E>, E>(&self, f: F) -> Result<&R, E> {
        match self {
            Self::GivenLeft { left, right_cell } => S::get_or_try_init(right_cell, || f(left)),
            Self::GivenRight { right, .. } => Ok(right),
        }
    }

    pub(crate) fn try_left_mut_with<F: FnOnce(&R) -> Result<L, E>, E>(
        &mut self,
        f: F,
    ) -> Result<&mut L, E> {
        match self {
            Self::GivenLeft { left, right_cell } => {
                let _ = S::take(right_cell);
                Ok(left)
            }
            Self::GivenRight { left_cell, right } => {
                let left = S::take(left_cell).map(Ok).unwrap_or_else(|| f(right))?;
                *self = Self::from_left(left);

                if let Self::GivenLeft { left, .. } = self {
                    Ok(left)
                } else {
                    unreachable!()
                }
            }
        }
    }

    pub(crate) fn try_right_mut_with<F: FnOnce(&L) -> Result<R, E>, E>(
        &mut self,
        f: F,
    ) -> Result<&mut R, E> {
        match self {
            Self::GivenLeft { left, right_cell } => {
                let right = S::take(right_cell).map(Ok).unwrap_or_else(|| f(left))?;
                *self = Self::from_right(right);

                if let Self::GivenRight { right, .. } = self {
                    Ok(right)
                } else {
                    unreachable!()
                }
            }
            Self::GivenRight { right, left_cell } => {
                let _ = S::take(left_cell);
                Ok(right)
            }
        }
    }

    pub(crate) fn try_extract_left_with<F: FnOnce(&L) -> Result<R, E>, E>(
        &mut self,
        f: F,
    ) -> Result<Option<L>, E> {
        match self {
            Self::GivenLeft { left, right_cell } => {
                let right = match S::take(right_cell) {
                    Some(right) => right,
                    None => f(left)?,
                };
                let old = mem::replace(self, Self::from_right(right));
                match old {
                    Self::GivenLeft { left, .. } => Ok(Some(left)),
                    Self::GivenRight { .. } => unreachable!(),
                }
            }
            Self::GivenRight { left_cell, .. } => Ok(S::take(left_cell)),
        }
    }

    pub(crate) fn try_extract_right_with<F: FnOnce(&R) -> Result<L, E>, E>(
        &mut self,
        f: F,
    ) -> Result<Option<R>, E> {
        match self {
            Self::GivenRight { right, left_cell } => {
                let left = match S::take(left_cell) {
                    Some(left) => left,
                    None => f(right)?,
                };
                let old = mem::replace(self, Self::from_left(left));
                match old {
                    Self::GivenRight { right, .. } => Ok(Some(right)),
                    Self::GivenLeft { .. } => unreachable!(),
                }
            }
            Self::GivenLeft { right_cell, .. } => Ok(S::take(right_cell)),
        }
    }

    pub(crate) fn try_into_left_with<F: FnOnce(R) -> Result<L, E>, E>(self, f: F) -> Result<L, E> {
        match self {
            Self::GivenLeft { left, .. } => Ok(left),
            Self::GivenRight { right, left_cell } => {
                S::into_inner(left_cell).map_or_else(|| f(right), Ok)
            }
        }
    }

    pub(crate) fn try_into_right_with<F: FnOnce(L) -> Result<R, E>, E>(self, f: F) -> Result<R, E> {
        match self {
            Self::GivenRight { right, .. } => Ok(right),
            Self::GivenLeft { left, right_cell } => {
                S::into_inner(right_cell).map_or_else(|| f(left), Ok)
            }
        }
    }

    pub(crate) fn as_ref(&self) -> EitherOrBoth<&L, &R> {
        match self {
            Self::GivenLeft { left, right_cell } => match S::get(right_cell) {
                Some(right) => EitherOrBoth::Both(left, right),
                None => EitherOrBoth::Left(left),
            },
            Self::GivenRight { left_cell, right } => match S::get(left_cell) {
                Some(left) => EitherOrBoth::Both(left, right),
                None => EitherOrBoth::Right(right),
            },
        }
    }

    pub(crate) fn into_either_or_both(self) -> EitherOrBoth<L, R> {
        let (left, right) = match self {
            Self::GivenLeft { left, right_cell } => (Some(left), S::into_inner(right_cell)),
            Self::GivenRight { left_cell, right } => (S::into_inner(left_cell), Some(right)),
        };
        match (left, right) {
            (Some(left), Some(right)) => EitherOrBoth::Both(left, right),
            (Some(left), None) => EitherOrBoth::Left(left),
            (None, Some(right)) => EitherOrBoth::Right(right),
            (None, None) => unreachable!(),
        }
    }

    pub(crate) fn convert_storage<S2: CellStorage>(self) -> PairInner<L, R, S2> {
        match self {
            Self::GivenLeft { left, right_cell } => PairInner::GivenLeft {
                left,
                right_cell: match S::into_inner(right_cell) {
                    Some(right) => S2::from_value(right),
                    None => S2::new(),
                },
            },
            Self::GivenRight { left_cell, right } => PairInner::GivenRight {
                left_cell: match S::into_inner(left_cell) {
                    Some(left) => S2::from_value(left),
                    None => S2::new(),
                },
                right,
            },
        }
    }
}

macro_rules! impl_pair_methods {
    ($Pair:ident, $Storage:ty) => {
        impl<L, R, C> $Pair<L, R, C> {
            /// Creates a new pair from a left value.
            pub fn from_left(left: L) -> Self
            where
                C: Default,
            {
                Self {
                    inner: $crate::pair::PairInner::<L, R, $Storage>::from_left(left),
                    converter: C::default(),
                }
            }

            /// Creates a new pair from a right value.
            pub fn from_right(right: R) -> Self
            where
                C: Default,
            {
                Self {
                    inner: $crate::pair::PairInner::<L, R, $Storage>::from_right(right),
                    converter: C::default(),
                }
            }

            /// Creates a new pair from a left value with a custom converter.
            pub fn from_left_conv(left: L, converter: C) -> Self {
                Self {
                    inner: $crate::pair::PairInner::<L, R, $Storage>::from_left(left),
                    converter,
                }
            }

            /// Creates a new pair from a right value with a custom converter.
            pub fn from_right_conv(right: R, converter: C) -> Self {
                Self {
                    inner: $crate::pair::PairInner::<L, R, $Storage>::from_right(right),
                    converter,
                }
            }

            /// Returns a reference to the left value if available.
            ///
            /// Returns `None` if the left value is not present.
            pub fn left_opt(&self) -> Option<&L> {
                self.inner.left_opt()
            }

            /// Returns a reference to the right value if available.
            ///
            /// Returns `None` if the right value is not present.
            pub fn right_opt(&self) -> Option<&R> {
                self.inner.right_opt()
            }

            /// Returns a mutable reference to the left value if available.
            ///
            /// Returns `None` if the left value is not present.
            /// Note: Obtaining a mutable reference will erase the right value.
            pub fn left_opt_mut(&mut self) -> Option<&mut L> {
                self.inner.left_opt_mut()
            }

            /// Returns a mutable reference to the right value if available.
            ///
            /// Returns `None` if the right value is not present.
            /// Note: Obtaining a mutable reference will erase the left value.
            pub fn right_opt_mut(&mut self) -> Option<&mut R> {
                self.inner.right_opt_mut()
            }

            /// Returns a left value if it is available.
            /// If the left value is not available, converts the right value using the given closure.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn left_with<F: FnOnce(&R) -> L>(&self, f: F) -> &L {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_left_with(|r| Ok::<L, ::std::convert::Infallible>(f(r)))
                    .into_ok2()
            }

            /// Returns a right value if it is available.
            /// If the right value is not available, converts the left value using the given closure.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn right_with<F: FnOnce(&L) -> R>(&self, f: F) -> &R {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_right_with(|l| Ok::<R, ::std::convert::Infallible>(f(l)))
                    .into_ok2()
            }

            /// Returns a left value if it is available.
            /// If the left value is not available, attempts to convert the right value using the given closure.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_left_with<F: FnOnce(&R) -> Result<L, E>, E>(
                &self,
                f: F,
            ) -> Result<&L, E> {
                self.inner.try_left_with(f)
            }

            /// Returns a right value if it is available.
            /// If the right value is not available, attempts to convert the left value using the given closure.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_right_with<F: FnOnce(&L) -> Result<R, E>, E>(
                &self,
                f: F,
            ) -> Result<&R, E> {
                self.inner.try_right_with(f)
            }

            /// Returns a mutable reference to the left value if it is available.
            /// Note: Obtaining a mutable reference will erase the right value.
            /// If the left value is not available, converts the right value using the given closure.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn left_mut_with<F: FnOnce(&R) -> L>(&mut self, f: F) -> &mut L {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_left_mut_with(|r| Ok::<L, ::std::convert::Infallible>(f(r)))
                    .into_ok2()
            }

            /// Returns a mutable reference to the right value if it is available.
            /// Note: Obtaining a mutable reference will erase the left value.
            /// If the right value is not available, converts the left value using the given closure.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn right_mut_with<F: FnOnce(&L) -> R>(&mut self, f: F) -> &mut R {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_right_mut_with(|l| Ok::<R, ::std::convert::Infallible>(f(l)))
                    .into_ok2()
            }

            /// Returns a mutable reference to the left value if it is available.
            /// Note: Obtaining a mutable reference will erase the right value.
            /// If the left value is not available, attempts to convert the right value using the given closure.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_left_mut_with<F: FnOnce(&R) -> Result<L, E>, E>(
                &mut self,
                f: F,
            ) -> Result<&mut L, E> {
                self.inner.try_left_mut_with(f)
            }

            /// Returns a mutable reference to the right value if it is available.
            /// Note: Obtaining a mutable reference will erase the left value.
            /// If the right value is not available, attempts to convert the left value using the given closure.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_right_mut_with<F: FnOnce(&L) -> Result<R, E>, E>(
                &mut self,
                f: F,
            ) -> Result<&mut R, E> {
                self.inner.try_right_mut_with(f)
            }

            /// Consumes the pair and returns the left value.
            /// If the left value is not available, converts the right value using the given closure.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn into_left_with<F: FnOnce(R) -> L>(self, f: F) -> L {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_into_left_with(|r| Ok::<L, ::std::convert::Infallible>(f(r)))
                    .into_ok2()
            }

            /// Consumes the pair and returns the right value.
            /// If the right value is not available, converts the left value using the given closure.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn into_right_with<F: FnOnce(L) -> R>(self, f: F) -> R {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_into_right_with(|l| Ok::<R, ::std::convert::Infallible>(f(l)))
                    .into_ok2()
            }

            /// Consumes the pair and attempts to return the left value.
            /// If the left value is not available, attempts to convert the right value using the given closure.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_into_left_with<F: FnOnce(R) -> Result<L, E>, E>(
                self,
                f: F,
            ) -> Result<L, E> {
                self.inner.try_into_left_with(f)
            }

            /// Consumes the pair and attempts to return the right value.
            /// If the right value is not available, attempts to convert the left value using the given closure.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_into_right_with<F: FnOnce(L) -> Result<R, E>, E>(
                self,
                f: F,
            ) -> Result<R, E> {
                self.inner.try_into_right_with(f)
            }

            /// Returns a reference to the pair as [`EitherOrBoth`](crate::EitherOrBoth) enum.
            ///
            /// Provides a view of the pair's current state using the [`EitherOrBoth`](crate::EitherOrBoth) type.
            /// If you specify the `itertools` feature, it uses the [`itertools::EitherOrBoth`] type.
            /// Otherwise, it uses the [`EitherOrBoth`](crate::EitherOrBoth) enum defined in this crate.
            ///
            /// [`itertools::EitherOrBoth`]: https://docs.rs/itertools/latest/itertools/enum.EitherOrBoth.html
            pub fn as_ref(&self) -> $crate::EitherOrBoth<&L, &R> {
                self.inner.as_ref()
            }

            /// Clears the left value if it exists and returns it.
            /// If the left value is the only value in the pair, converts it to a right value using the given closure before clearing.
            /// Returns None if the left value doesn't exist.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn extract_left_with<F: FnOnce(&L) -> R>(&mut self, f: F) -> Option<L> {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_extract_left_with(|l| Ok::<R, ::std::convert::Infallible>(f(l)))
                    .into_ok2()
            }

            /// Clears the right value if it exists and returns it.
            /// If the right value is the only value in the pair, converts it to a left value using the given closure before clearing.
            /// Returns None if the right value doesn't exist.
            /// The closure must not fail.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn extract_right_with<F: FnOnce(&R) -> L>(&mut self, f: F) -> Option<R> {
                use $crate::pair::ResultExt as _;
                self.inner
                    .try_extract_right_with(|r| Ok::<L, ::std::convert::Infallible>(f(r)))
                    .into_ok2()
            }

            /// Clears the left value if it exists and returns it.
            /// If the left value is the only value in the pair, attempts to convert it to a right value using the given closure before clearing.
            /// Returns None if the left value doesn't exist.
            /// Returns Err if conversion fails when needed.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_extract_left_with<F: FnOnce(&L) -> Result<R, E>, E>(
                &mut self,
                f: F,
            ) -> Result<Option<L>, E> {
                self.inner.try_extract_left_with(f)
            }

            /// Clears the right value if it exists and returns it.
            /// If the right value is the only value in the pair, attempts to convert it to a left value using the given closure before clearing.
            /// Returns None if the right value doesn't exist.
            /// Returns Err if conversion fails when needed.
            ///
            /// # Safety
            /// The conversion function must be consistent with the converter's behavior.
            /// Inconsistent conversions may lead to invalid state.
            pub unsafe fn try_extract_right_with<F: FnOnce(&R) -> Result<L, E>, E>(
                &mut self,
                f: F,
            ) -> Result<Option<R>, E> {
                self.inner.try_extract_right_with(f)
            }

            /// Returns a reference to the converter used by this pair.
            pub fn converter(&self) -> &C {
                &self.converter
            }

            /// Returns a mutable reference to the converter used by this pair.
            pub fn converter_mut(&mut self) -> &mut C {
                &mut self.converter
            }
        }

        impl<L, R, C> $Pair<L, R, C>
        where
            C: $crate::Converter<L, R>,
        {
            /// Attempts to get a reference to the left value, converting if necessary.
            ///
            /// If the left value is not available, attempts to convert the right value using the converter.
            pub fn try_left(&self) -> Result<&L, C::ToLeftError> {
                self.inner
                    .try_left_with(|r| self.converter.convert_to_left(r))
            }

            /// Attempts to get a reference to the right value, converting if necessary.
            ///
            /// If the right value is not available, attempts to convert the left value using the converter.
            pub fn try_right(&self) -> Result<&R, C::ToRightError> {
                self.inner
                    .try_right_with(|l| self.converter.convert_to_right(l))
            }

            /// Attempts to get a mutable reference to the left value, converting if necessary.
            ///
            /// If the left value is not available, attempts to convert the right value using the converter.
            /// Note: Obtaining a mutable reference will erase the right value.
            pub fn try_left_mut(&mut self) -> Result<&mut L, C::ToLeftError> {
                self.inner
                    .try_left_mut_with(|r| self.converter.convert_to_left(r))
            }

            /// Attempts to get a mutable reference to the right value, converting if necessary.
            ///
            /// If the right value is not available, attempts to convert the left value using the converter.
            /// Note: Obtaining a mutable reference will erase the left value.
            pub fn try_right_mut(&mut self) -> Result<&mut R, C::ToRightError> {
                self.inner
                    .try_right_mut_with(|l| self.converter.convert_to_right(l))
            }

            /// Attempts to consume the pair and return the left value, converting if necessary.
            ///
            /// If the left value is not available, attempts to convert the right value using the converter.
            pub fn try_into_left(self) -> Result<L, C::ToLeftError> {
                let converter = &self.converter;
                self.inner
                    .try_into_left_with(|r| converter.convert_to_left(&r))
            }

            /// Attempts to consume the pair and return the right value, converting if necessary.
            ///
            /// If the right value is not available, attempts to convert the left value using the converter.
            pub fn try_into_right(self) -> Result<R, C::ToRightError> {
                let converter = &self.converter;
                self.inner
                    .try_into_right_with(|l| converter.convert_to_right(&l))
            }

            /// Attempts to extract the left value, converting if necessary.
            ///
            /// If the left value is the only value in the pair, attempts to convert it to a right value before clearing.
            /// Returns None if the left value doesn't exist.
            /// Returns Err if conversion fails when needed.
            pub fn try_extract_left(&mut self) -> Result<Option<L>, C::ToRightError> {
                self.inner
                    .try_extract_left_with(|l| self.converter.convert_to_right(l))
            }

            /// Attempts to extract the right value, converting if necessary.
            ///
            /// If the right value is the only value in the pair, attempts to convert it to a left value before clearing.
            /// Returns None if the right value doesn't exist.
            /// Returns Err if conversion fails when needed.
            pub fn try_extract_right(&mut self) -> Result<Option<R>, C::ToLeftError> {
                self.inner
                    .try_extract_right_with(|r| self.converter.convert_to_left(r))
            }
        }

        impl<L, R, C> $Pair<L, R, C>
        where
            C: $crate::Converter<L, R, ToLeftError = ::std::convert::Infallible>,
        {
            /// Returns a reference to the left value, converting from right if necessary.
            ///
            /// If the left value is not available, converts the right value using the converter.
            /// This method is only available when the conversion is infallible.
            pub fn left(&self) -> &L {
                use $crate::pair::ResultExt as _;
                self.try_left().into_ok2()
            }

            /// Returns a mutable reference to the left value, converting from right if necessary.
            ///
            /// If the left value is not available, converts the right value using the converter.
            /// This method is only available when the conversion is infallible.
            /// Note: Obtaining a mutable reference will erase the right value.
            pub fn left_mut(&mut self) -> &mut L {
                use $crate::pair::ResultExt as _;
                self.try_left_mut().into_ok2()
            }

            /// Consumes the pair and returns the left value, converting from right if necessary.
            ///
            /// If the left value is not available, converts the right value using the converter.
            /// This method is only available when the conversion is infallible.
            pub fn into_left(self) -> L {
                use $crate::pair::ResultExt as _;
                self.try_into_left().into_ok2()
            }

            /// Extracts and returns the right value if it exists.
            ///
            /// If the right value is the only value in the pair, converts it to a left value before clearing.
            /// Returns None if the right value doesn't exist.
            /// This method is only available when the conversion is infallible.
            pub fn extract_right(&mut self) -> Option<R> {
                use $crate::pair::ResultExt as _;
                self.try_extract_right().into_ok2()
            }
        }

        impl<L, R, C> $Pair<L, R, C>
        where
            C: $crate::Converter<L, R, ToRightError = ::std::convert::Infallible>,
        {
            /// Returns a reference to the right value, converting from left if necessary.
            ///
            /// If the right value is not available, converts the left value using the converter.
            /// This method is only available when the conversion is infallible.
            pub fn right(&self) -> &R {
                use $crate::pair::ResultExt as _;
                self.try_right().into_ok2()
            }

            /// Returns a mutable reference to the right value, converting from left if necessary.
            ///
            /// If the right value is not available, converts the left value using the converter.
            /// This method is only available when the conversion is infallible.
            /// Note: Obtaining a mutable reference will erase the left value.
            pub fn right_mut(&mut self) -> &mut R {
                use $crate::pair::ResultExt as _;
                self.try_right_mut().into_ok2()
            }

            /// Consumes the pair and returns the right value, converting from left if necessary.
            ///
            /// If the right value is not available, converts the left value using the converter.
            /// This method is only available when the conversion is infallible.
            pub fn into_right(self) -> R {
                use $crate::pair::ResultExt as _;
                self.try_into_right().into_ok2()
            }

            /// Extracts and returns the left value if it exists.
            ///
            /// If the left value is the only value in the pair, converts it to a right value before clearing.
            /// Returns None if the left value doesn't exist.
            /// This method is only available when the conversion is infallible.
            pub fn extract_left(&mut self) -> Option<L> {
                use $crate::pair::ResultExt as _;
                self.try_extract_left().into_ok2()
            }
        }

        impl<L: ::std::fmt::Debug, R: ::std::fmt::Debug, C> ::std::fmt::Debug for $Pair<L, R, C> {
            fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
                f.debug_tuple("Pair")
                    .field(&self.left_opt())
                    .field(&self.right_opt())
                    .finish()
            }
        }

        impl<L: PartialEq, R: PartialEq, C> PartialEq for $Pair<L, R, C> {
            fn eq(&self, other: &Self) -> bool {
                if ::std::ptr::eq(self, other) {
                    let snap = (self.left_opt(), self.right_opt());
                    return snap == snap;
                }
                (self.left_opt(), self.right_opt()) == (other.left_opt(), other.right_opt())
            }
        }

        impl<L: ::std::hash::Hash, R: ::std::hash::Hash, C> ::std::hash::Hash for $Pair<L, R, C> {
            fn hash<H: ::std::hash::Hasher>(&self, state: &mut H) {
                self.left_opt().hash(state);
                self.right_opt().hash(state);
            }
        }

        impl<L, R, C> From<$Pair<L, R, C>> for $crate::EitherOrBoth<L, R> {
            fn from(pair: $Pair<L, R, C>) -> Self {
                pair.inner.into_either_or_both()
            }
        }
    };
}

pub(crate) use impl_pair_methods;

/// A trait for bidirectional conversion between two types.
///
/// This trait is used by [`Pair`](crate::Pair) and [`sync::Pair`](crate::sync::Pair)
/// to convert between their left and right values.
///
/// # Example
///
/// ```rust
/// use cached_pair::Converter;
/// use std::convert::Infallible;
/// use std::num::ParseIntError;
///
/// struct MyConverter;
///
/// impl Converter<i32, String> for MyConverter {
///     type ToLeftError = ParseIntError;
///     type ToRightError = Infallible;
///
///     fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
///         right.parse()
///     }
///
///     fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
///         Ok(left.to_string())
///     }
/// }
/// ```
pub trait Converter<L, R> {
    /// The error type returned when converting from right to left.
    type ToLeftError;

    /// The error type returned when converting from left to right.
    type ToRightError;

    /// Converts a reference to a right value into a left value.
    fn convert_to_left(&self, right: &R) -> Result<L, Self::ToLeftError>;

    /// Converts a reference to a left value into a right value.
    fn convert_to_right(&self, left: &L) -> Result<R, Self::ToRightError>;
}

/// A standard converter using the `TryFrom` trait.
///
/// This is the default converter used by [`Pair`](crate::Pair) and [`sync::Pair`](crate::sync::Pair)
/// when no converter is specified.
/// Note that this converter requires the `TryFrom<&L> for R` and `TryFrom<&R> for L`
/// implementations, which are not typically implemented by the library authors.
#[derive(Default, Debug, Clone)]
pub struct StdConverter;

impl<L, R, EL, ER> Converter<L, R> for StdConverter
where
    for<'a> &'a L: TryInto<R, Error = ER>,
    for<'a> &'a R: TryInto<L, Error = EL>,
{
    type ToLeftError = EL;
    type ToRightError = ER;

    fn convert_to_left(&self, right: &R) -> Result<L, Self::ToLeftError> {
        right.try_into()
    }

    fn convert_to_right(&self, left: &L) -> Result<R, Self::ToRightError> {
        left.try_into()
    }
}

/// A converter that uses closures for conversions.
///
/// This is useful when you want to provide custom conversion logic without implementing the [`TryFrom`] trait.
#[derive(Clone)]
pub struct FnConverter<F, G> {
    to_left: F,
    to_right: G,
}

impl<F, G> Debug for FnConverter<F, G> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FnConverter")
            .field("to_left", &"<function>")
            .field("to_right", &"<function>")
            .finish()
    }
}

/// Creates a new [`FnConverter`] from two functions.
///
/// This is a convenience function for creating a converter that uses closures for conversions.
/// Note that the type of the converter is not nameable if you pass closures as arguments.
/// Use [`boxed_fn_converter()`] (or [`sync::boxed_fn_converter()`](crate::sync::boxed_fn_converter)
/// for a thread-safe `Send + Sync` converter) instead if you need a nameable type.
///
/// # Example
///
/// ```rust
/// use cached_pair::{Pair, fn_converter};
/// use std::convert::Infallible;
/// use std::num::TryFromIntError;
///
/// let converter = fn_converter(
///     // Right to left
///     |i: &i32| -> Result<u8, TryFromIntError> { (*i - 10).try_into() },
///     // Left to right
///     |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32) + 10) },
/// );
///
/// let pair = Pair::from_right_conv(52i32, converter);
/// assert_eq!(pair.try_left(), Ok(&42u8));
/// ```
pub fn fn_converter<F, G>(f: F, g: G) -> FnConverter<F, G> {
    FnConverter {
        to_left: f,
        to_right: g,
    }
}

impl<L, R, F, G, EL, ER> Converter<L, R> for FnConverter<F, G>
where
    for<'a> F: Fn(&'a R) -> Result<L, EL>,
    for<'a> G: Fn(&'a L) -> Result<R, ER>,
{
    type ToLeftError = EL;
    type ToRightError = ER;

    fn convert_to_left(&self, right: &R) -> Result<L, Self::ToLeftError> {
        (self.to_left)(right)
    }

    fn convert_to_right(&self, left: &L) -> Result<R, Self::ToRightError> {
        (self.to_right)(left)
    }
}

type BoxedConvFn<In, Out, Err> = Box<dyn for<'a> Fn(&'a In) -> Result<Out, Err>>;

/// A converter that uses boxed closures for conversions.
///
/// This is similar to [`FnConverter`] but uses trait objects,
/// making its type always nameable.
///
/// Note that the boxed trait objects do not require `Send` or `Sync`, so `BoxedFnConverter`
/// is `!Send` and `!Sync`. To share a [`sync::Pair`](crate::sync::Pair) across threads with a
/// nameable closure converter, use [`sync::BoxedFnConverter`](crate::sync::BoxedFnConverter)
/// (created via [`sync::boxed_fn_converter()`](crate::sync::boxed_fn_converter)), or use
/// [`StdConverter`], [`FnConverter`] with `Send + Sync` closures, or a custom [`Converter`]
/// implementation.
///
/// # Example
///
/// ```rust
/// use cached_pair::{Pair, boxed_fn_converter, BoxedFnConverter};
/// use std::convert::Infallible;
/// use std::num::TryFromIntError;
///
/// let converter = boxed_fn_converter(
///     // Right to left
///     |i: &i32| -> Result<u8, TryFromIntError> { (*i - 100).try_into() },
///     // Left to right
///     |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32) + 100) },
/// );
///
/// // The type of the converter is nameable! This is not the case with fn_converter().
/// let pair: Pair<u8, i32, BoxedFnConverter<u8, i32, TryFromIntError, Infallible>> =
///     Pair::from_right_conv(142i32, converter);
/// assert_eq!(pair.try_left(), Ok(&42u8));
/// ```
pub struct BoxedFnConverter<L, R, EL = Infallible, ER = Infallible> {
    to_left: BoxedConvFn<R, L, EL>,
    to_right: BoxedConvFn<L, R, ER>,
}

impl<L, R, EL, ER> Debug for BoxedFnConverter<L, R, EL, ER> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BoxedFnConverter")
            .field("to_left", &"<boxed function>")
            .field("to_right", &"<boxed function>")
            .finish()
    }
}

/// Creates a new [`BoxedFnConverter`] from two closures.
///
/// This is a convenience function for creating a converter that uses boxed closures for conversions.
/// The resulting converter has a nameable type, unlike [`fn_converter()`].
///
/// Note that the returned [`BoxedFnConverter`] is `!Send` and `!Sync`. If you need a thread-safe
/// (`Send + Sync`) boxed converter for [`sync::Pair`](crate::sync::Pair), use
/// [`sync::boxed_fn_converter()`](crate::sync::boxed_fn_converter) instead.
///
/// # Example
///
/// ```rust
/// use cached_pair::{Pair, boxed_fn_converter};
/// use std::convert::Infallible;
/// use std::num::TryFromIntError;
///
/// let converter = boxed_fn_converter(
///     |i: &i32| -> Result<u8, TryFromIntError> { (*i - 100).try_into() },
///     |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32) + 100) },
/// );
///
/// let pair = Pair::from_right_conv(142i32, converter);
/// assert_eq!(pair.try_left(), Ok(&42u8));
/// ```
pub fn boxed_fn_converter<L, R, F, G, EL, ER>(f: F, g: G) -> BoxedFnConverter<L, R, EL, ER>
where
    for<'a> F: Fn(&'a R) -> Result<L, EL> + 'static,
    for<'a> G: Fn(&'a L) -> Result<R, ER> + 'static,
{
    BoxedFnConverter {
        to_left: Box::new(f),
        to_right: Box::new(g),
    }
}

impl<L, R, EL, ER> Converter<L, R> for BoxedFnConverter<L, R, EL, ER> {
    type ToLeftError = EL;
    type ToRightError = ER;

    fn convert_to_left(&self, right: &R) -> Result<L, Self::ToLeftError> {
        (self.to_left)(right)
    }

    fn convert_to_right(&self, left: &L) -> Result<R, Self::ToRightError> {
        (self.to_right)(left)
    }
}

impl<L, R, EL, ER> From<crate::sync::BoxedFnConverter<L, R, EL, ER>>
    for BoxedFnConverter<L, R, EL, ER>
{
    fn from(converter: crate::sync::BoxedFnConverter<L, R, EL, ER>) -> Self {
        Self {
            to_left: converter.to_left,
            to_right: converter.to_right,
        }
    }
}

/// A private trait for [`Result`] to use an unstable method [`Result::into_ok()`] in stable code.
pub(crate) trait ResultExt<T, E> {
    fn into_ok2(self) -> T
    where
        E: Into<Infallible>;
}

impl<T, E> ResultExt<T, E> for Result<T, E> {
    #[allow(unreachable_code)]
    fn into_ok2(self) -> T
    where
        E: Into<Infallible>,
    {
        match self {
            Ok(v) => v,
            Err(e) => match e.into() {},
        }
    }
}
