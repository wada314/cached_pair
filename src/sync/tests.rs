use crate::sync::Pair;
use crate::{fn_converter, Converter, EitherOrBoth, Pair as UnsyncPair, StdConverter};
use ::std::cell::{Cell, RefCell};
use ::std::collections::hash_map::DefaultHasher;
use ::std::convert::Infallible;
use ::std::hash::{Hash, Hasher};
use ::std::marker::PhantomData;
use ::std::num::TryFromIntError;
use ::std::panic::{catch_unwind, AssertUnwindSafe, RefUnwindSafe, UnwindSafe};
use ::std::rc::Rc;
use ::std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use ::std::sync::Barrier;
use ::std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
struct Small(u8);

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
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
fn test_sync_pair_basic() {
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.left_opt(), Some(&Small(42)));
    assert_eq!(pair.right_opt(), None);

    let pair = Pair::<Small, Large>::from_right(Large(100));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(100)));
}

#[test]
fn test_sync_pair_try_conversion() {
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_right(), Ok(&Large(42)));
    assert_eq!(pair.try_left(), Ok(&Small(42)));
    assert_eq!(pair.right_opt(), Some(&Large(42)));

    let pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_left(), Ok(&Small(200)));
    assert_eq!(pair.try_right(), Ok(&Large(200)));
    assert_eq!(pair.left_opt(), Some(&Small(200)));

    let pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_left().is_err());
    assert_eq!(pair.try_right(), Ok(&Large(300)));
    assert_eq!(pair.left_opt(), None);

    let pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.right();
    assert_eq!(pair.try_right(), Ok(&Large(42)));
    assert_eq!(pair.try_left(), Ok(&Small(42)));
}

#[test]
fn test_sync_pair_try_into() {
    let pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_into_right(), Ok(Large(42)));

    let pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_into_left(), Ok(Small(200)));

    let pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_into_left().is_err());

    let pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.try_right();
    assert_eq!(pair.try_into_right(), Ok(Large(42)));

    let pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left();
    assert_eq!(pair.try_into_left(), Ok(Small(200)));
}

#[test]
fn test_sync_pair_try_mut() {
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let left = pair.try_left_mut().unwrap();
    *left = Small(43);
    assert_eq!(pair.left_opt(), Some(&Small(43)));
    assert_eq!(pair.right_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let right = pair.try_right_mut().unwrap();
    *right = Large(201);
    assert_eq!(pair.right_opt(), Some(&Large(201)));
    assert_eq!(pair.left_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let left = pair.try_left_mut().unwrap();
    *left = Small(42);
    assert_eq!(pair.left_opt(), Some(&Small(42)));
    assert_eq!(pair.right_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_left_mut().is_err());
    assert_eq!(pair.right_opt(), Some(&Large(300)));

    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.try_right();
    assert_eq!(pair.right_opt(), Some(&Large(42)));
    let right = pair.try_right_mut().unwrap();
    *right = Large(43);
    assert_eq!(pair.right_opt(), Some(&Large(43)));
    assert_eq!(pair.left_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left();
    assert_eq!(pair.left_opt(), Some(&Small(200)));
    let left = pair.try_left_mut().unwrap();
    *left = Small(201);
    assert_eq!(pair.left_opt(), Some(&Small(201)));
    assert_eq!(pair.right_opt(), None);
}

#[test]
fn test_sync_pair_opt_mut() {
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let left = pair.left_opt_mut().unwrap();
    *left = Small(43);
    assert_eq!(pair.left_opt(), Some(&Small(43)));
    assert_eq!(pair.right_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let right = pair.right_opt_mut().unwrap();
    *right = Large(201);
    assert_eq!(pair.right_opt(), Some(&Large(201)));
    assert_eq!(pair.left_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.left_opt_mut(), None);
    assert_eq!(pair.right_opt(), Some(&Large(200)));

    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.right_opt_mut(), None);
    assert_eq!(pair.left_opt(), Some(&Small(42)));

    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    let _ = pair.try_right();
    assert_eq!(pair.right_opt(), Some(&Large(42)));
    let left = pair.left_opt_mut().unwrap();
    *left = Small(43);
    assert_eq!(pair.left_opt(), Some(&Small(43)));
    assert_eq!(pair.right_opt(), None);

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    let _ = pair.try_left();
    assert_eq!(pair.left_opt(), Some(&Small(200)));
    let right = pair.right_opt_mut().unwrap();
    *right = Large(201);
    assert_eq!(pair.right_opt(), Some(&Large(201)));
    assert_eq!(pair.left_opt(), None);
}

#[test]
fn test_sync_pair_extract() {
    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_extract_left(), Ok(Some(Small(42))));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(42)));

    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_right(), Ok(&Large(42)));
    assert_eq!(pair.try_extract_left(), Ok(Some(Small(42))));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(42)));

    let mut pair = Pair::<Small, Large>::from_right(Large(100));
    assert_eq!(pair.try_extract_left(), Ok(None));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&Large(100)));

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_extract_right(), Ok(Some(Large(200))));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&Small(200)));

    let mut pair = Pair::<Small, Large>::from_right(Large(200));
    assert_eq!(pair.try_left(), Ok(&Small(200)));
    assert_eq!(pair.try_extract_right(), Ok(Some(Large(200))));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&Small(200)));

    let mut pair = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(pair.try_extract_right(), Ok(None));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&Small(42)));

    let mut pair = Pair::<Small, Large>::from_right(Large(300));
    assert!(pair.try_extract_right().is_err());
}

#[test]
fn test_sync_pair_traits_and_as_ref() {
    let p1 = Pair::<Small, Large>::from_left(Small(42));
    assert_eq!(p1.as_ref(), EitherOrBoth::Left(&Small(42)));
    let _ = p1.right();
    assert_eq!(p1.as_ref(), EitherOrBoth::Both(&Small(42), &Large(42)));

    let p2 = Pair::<Small, Large>::from_left(Small(42));
    assert_ne!(p1, p2);
    let _ = p2.right();
    assert_eq!(p1, p2);

    let hash = |p: &Pair<Small, Large>| {
        let mut h = DefaultHasher::new();
        p.hash(&mut h);
        h.finish()
    };
    assert_eq!(hash(&p1), hash(&p2));
    assert!(format!("{p1:?}").contains("Pair"));

    let cloned = p1.clone();
    assert_eq!(cloned, p1);
    assert_eq!(
        EitherOrBoth::from(cloned),
        EitherOrBoth::Both(Small(42), Large(42))
    );

    let p3 = Pair::<Small, Large>::from_right(Large(7));
    assert_eq!(p3.as_ref(), EitherOrBoth::Right(&Large(7)));
    assert_eq!(EitherOrBoth::from(p3), EitherOrBoth::Right(Large(7)));
}

#[test]
fn test_sync_pair_method_existence() {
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

    let _: Pair<A, B> = Pair::from_left(A(42));
    let _: Pair<A, B> = Pair::from_right(B(100));
    let _: Pair<A, B> = Pair::from_left_conv(A(42), StdConverter);
    let _: Pair<A, B> = Pair::from_right_conv(B(100), StdConverter);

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

    let pair = Pair::<A, B>::from_left(A(42));
    let _: Result<A, Infallible> = pair.try_into_left();
    let pair = Pair::<A, B>::from_left(A(42));
    let _: Result<B, Infallible> = pair.try_into_right();

    let converter = fn_converter(
        |_: &B| -> Result<A, Infallible> { Ok(A(42)) },
        |_: &A| -> Result<B, Infallible> { Ok(B(42)) },
    );
    let pair = Pair::from_left_conv(A(42), converter.clone());
    let _: A = pair.into_left();
    let pair = Pair::from_left_conv(A(42), converter);
    let _: B = pair.into_right();

    let pair = Pair::<A, B>::from_left(A(42));
    let _: Result<A, &str> = unsafe { pair.clone().try_into_left_with(|r| Ok(A(r.0))) };
    let _: Result<B, &str> = unsafe { pair.clone().try_into_right_with(|l| Ok(B(l.0))) };
    let _: A = unsafe { pair.clone().into_left_with(|r| A(r.0)) };
    let _: B = unsafe { pair.clone().into_right_with(|l| B(l.0)) };

    let _: Option<A> = pair_mut.extract_left();
    let _: Option<B> = pair_mut.extract_right();
    let _: Result<Option<A>, Infallible> = pair_mut.try_extract_left();
    let _: Result<Option<B>, Infallible> = pair_mut.try_extract_right();
    let _: Option<A> = unsafe { pair_mut.extract_left_with(|l| B(l.0)) };
    let _: Option<B> = unsafe { pair_mut.extract_right_with(|r| A(r.0)) };
    let _: Result<Option<A>, &str> = unsafe { pair_mut.try_extract_left_with(|l| Ok(B(l.0))) };
    let _: Result<Option<B>, &str> = unsafe { pair_mut.try_extract_right_with(|r| Ok(A(r.0))) };

    let _: EitherOrBoth<&A, &B> = pair.as_ref();
    let _: &StdConverter = pair.converter();
    let _: &mut StdConverter = pair_mut.converter_mut();
}

#[test]
fn test_sync_pair_send_sync_bounds() {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}
    fn assert_unwind_safe<T: UnwindSafe>() {}
    fn assert_ref_unwind_safe<T: RefUnwindSafe>() {}

    assert_send::<Pair<i32, String>>();
    assert_sync::<Pair<i32, String>>();
    assert_unwind_safe::<Pair<i32, String>>();
    assert_ref_unwind_safe::<Pair<i32, String>>();

    // L, R: Send + Sync and C: Sync (even if C: !Send) => Sync
    struct SyncNotSendConverter(PhantomData<*const ()>);
    // SAFETY: `SyncNotSendConverter` contains no data and is only used for trait-bound checks.
    unsafe impl Sync for SyncNotSendConverter {}
    assert_sync::<Pair<i32, String, SyncNotSendConverter>>();

    // L, R, C: Send (even if !Sync) => Send; verify moving across threads works
    struct SendNotSync(Cell<i32>);
    assert_send::<Pair<SendNotSync, i32>>();
    let conv = fn_converter(
        |r: &i32| Ok::<SendNotSync, Infallible>(SendNotSync(Cell::new(*r))),
        |l: &SendNotSync| Ok::<i32, Infallible>(l.0.get()),
    );
    let send_pair = Pair::from_left_conv(SendNotSync(Cell::new(7)), conv);
    let moved_right = std::thread::spawn(move || *send_pair.right())
        .join()
        .unwrap();
    assert_eq!(moved_right, 7);

    // Exact generic propagation bounds matching `OnceLock`
    fn assert_generic_send<L: Send, R: Send, C: Send>() {
        assert_send::<Pair<L, R, C>>();
    }
    fn assert_generic_sync<L: Send + Sync, R: Send + Sync, C: Sync>() {
        assert_sync::<Pair<L, R, C>>();
    }
    assert_generic_send::<SendNotSync, Vec<u8>, StdConverter>();
    assert_generic_sync::<i32, Vec<u8>, SyncNotSendConverter>();
}

#[test]
fn test_sync_pair_non_send_non_sync_types() {
    #[derive(Clone)]
    struct RcConverter(Rc<Cell<usize>>);

    impl Converter<Rc<RefCell<i32>>, Rc<String>> for RcConverter {
        type ToLeftError = TryFromIntError;
        type ToRightError = Infallible;

        fn convert_to_left(
            &self,
            right: &Rc<String>,
        ) -> Result<Rc<RefCell<i32>>, Self::ToLeftError> {
            self.0.set(self.0.get() + 1);
            let parsed = right
                .parse::<i32>()
                .map_err(|_| u8::try_from(300u16).unwrap_err())?;
            Ok(Rc::new(RefCell::new(parsed)))
        }

        fn convert_to_right(
            &self,
            left: &Rc<RefCell<i32>>,
        ) -> Result<Rc<String>, Self::ToRightError> {
            self.0.set(self.0.get() + 1);
            Ok(Rc::new(left.borrow().to_string()))
        }
    }

    let calls = Rc::new(Cell::new(0));
    let conv = RcConverter(Rc::clone(&calls));

    let mut pair = Pair::from_right_conv(Rc::new("42".to_string()), conv.clone());
    assert_eq!(
        pair.as_ref(),
        EitherOrBoth::Right(&Rc::new("42".to_string()))
    );

    assert_eq!(*pair.try_left().unwrap().borrow(), 42);
    assert_eq!(calls.get(), 1);
    assert_eq!(
        pair.as_ref(),
        EitherOrBoth::Both(&Rc::new(RefCell::new(42)), &Rc::new("42".to_string()))
    );

    let cloned = pair.clone();
    assert_eq!(*cloned.left_opt().unwrap().borrow(), 42);

    // left_opt_mut clears right
    *pair.left_opt_mut().unwrap().borrow_mut() = 99;
    assert_eq!(pair.right_opt(), None);

    // right_opt_mut when None returns None
    assert!(pair.right_opt_mut().is_none());

    // extract_left converts using converter
    assert_eq!(*pair.extract_left().unwrap().borrow(), 99);
    assert_eq!(pair.right_opt(), Some(&Rc::new("99".to_string())));
    assert_eq!(calls.get(), 2);

    // try_left_mut promotes to GivenLeft and drops right
    let mut pair2 = Pair::from_right_conv(Rc::new("123".to_string()), conv.clone());
    *pair2.try_left_mut().unwrap().borrow_mut() += 1;
    assert_eq!(pair2.right_opt(), None);
    assert_eq!(*pair2.left_opt().unwrap().borrow(), 124);

    // try_into_left extracts ownership
    let pair3 = Pair::from_right_conv(Rc::new("7".to_string()), conv);
    assert_eq!(*pair3.try_into_left().unwrap().borrow(), 7);
}

#[test]
fn test_unsync_sync_conversions_without_calling_converter() {
    #[derive(Clone)]
    struct CountingConv(Rc<Cell<usize>>);

    impl Converter<i32, String> for CountingConv {
        type ToLeftError = std::num::ParseIntError;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            self.0.set(self.0.get() + 1);
            right.parse()
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            self.0.set(self.0.get() + 1);
            Ok(left.to_string())
        }
    }

    let calls = Rc::new(Cell::new(0));
    let conv = CountingConv(Rc::clone(&calls));

    // GivenLeft uninitialized
    let u = UnsyncPair::<i32, String, _>::from_left_conv(10, conv.clone());
    let s = Pair::from(u);
    assert_eq!(s.left_opt(), Some(&10));
    assert_eq!(s.right_opt(), None);
    let u2 = UnsyncPair::from(s);
    assert_eq!(u2.left_opt(), Some(&10));
    assert_eq!(u2.right_opt(), None);
    assert_eq!(calls.get(), 0);

    // GivenRight uninitialized
    let u = UnsyncPair::<i32, String, _>::from_right_conv("20".to_string(), conv.clone());
    let s = Pair::from(u);
    assert_eq!(s.left_opt(), None);
    assert_eq!(s.right_opt(), Some(&"20".to_string()));
    let u2 = UnsyncPair::from(s);
    assert_eq!(u2.left_opt(), None);
    assert_eq!(u2.right_opt(), Some(&"20".to_string()));
    assert_eq!(calls.get(), 0);

    // GivenRight Both cached
    let u = UnsyncPair::from_right_conv("30".to_string(), conv.clone());
    assert_eq!(u.try_left(), Ok(&30));
    assert_eq!(calls.get(), 1);

    let s = Pair::from(u);
    assert_eq!(s.as_ref(), EitherOrBoth::Both(&30, &"30".to_string()));
    assert_eq!(calls.get(), 1);

    let u2 = UnsyncPair::from(s);
    assert_eq!(u2.as_ref(), EitherOrBoth::Both(&30, &"30".to_string()));
    assert_eq!(calls.get(), 1);

    // GivenLeft Both cached
    let u = UnsyncPair::<i32, String, _>::from_left_conv(40, conv);
    assert_eq!(u.try_right(), Ok(&"40".to_string()));
    assert_eq!(calls.get(), 2);

    let s = Pair::from(u);
    assert_eq!(s.as_ref(), EitherOrBoth::Both(&40, &"40".to_string()));
    assert_eq!(calls.get(), 2);

    let u2 = UnsyncPair::from(s);
    assert_eq!(u2.as_ref(), EitherOrBoth::Both(&40, &"40".to_string()));
    assert_eq!(calls.get(), 2);
}

#[test]
fn test_sync_pair_concurrent_try_left_runs_once() {
    struct CountingParser {
        calls: AtomicUsize,
    }

    impl Converter<i32, String> for CountingParser {
        type ToLeftError = std::num::ParseIntError;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            std::thread::yield_now();
            right.parse()
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            Ok(left.to_string())
        }
    }

    const THREADS: usize = 8;
    let pair = Pair::from_right_conv(
        "12345".to_string(),
        CountingParser {
            calls: AtomicUsize::new(0),
        },
    );
    let barrier = Barrier::new(THREADS);

    let ptrs: Vec<usize> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..THREADS)
            .map(|_| {
                s.spawn(|| {
                    barrier.wait();
                    let r = pair.try_left().unwrap();
                    assert_eq!(*r, 12345);
                    r as *const i32 as usize
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    assert_eq!(pair.converter().calls.load(Ordering::SeqCst), 1);
    assert!(ptrs.windows(2).all(|w| w[0] == w[1]));
}

#[test]
fn test_sync_pair_concurrent_right_and_try_right_runs_once() {
    struct CountingFormatter {
        calls: AtomicUsize,
    }

    impl Converter<i32, String> for CountingFormatter {
        type ToLeftError = std::num::ParseIntError;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            right.parse()
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            std::thread::yield_now();
            Ok(left.to_string())
        }
    }

    const THREADS: usize = 8;
    let pair = Pair::from_left_conv(
        9876,
        CountingFormatter {
            calls: AtomicUsize::new(0),
        },
    );
    let barrier = Barrier::new(THREADS);

    let ptrs: Vec<usize> = std::thread::scope(|s| {
        let pair = &pair;
        let barrier = &barrier;
        let handles: Vec<_> = (0..THREADS)
            .map(|idx| {
                s.spawn(move || {
                    barrier.wait();
                    let r = if idx % 2 == 0 {
                        pair.right()
                    } else {
                        pair.try_right().unwrap()
                    };
                    assert_eq!(r, "9876");
                    r as *const String as usize
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    assert_eq!(pair.converter().calls.load(Ordering::SeqCst), 1);
    assert!(ptrs.windows(2).all(|w| w[0] == w[1]));
}

#[test]
fn test_sync_pair_retry_after_error() {
    struct FlakyConverter {
        should_fail: AtomicBool,
        calls: AtomicUsize,
    }

    impl Converter<i32, String> for FlakyConverter {
        type ToLeftError = &'static str;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if self.should_fail.swap(false, Ordering::SeqCst) {
                Err("transient failure")
            } else {
                Ok(right.parse().unwrap())
            }
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            Ok(left.to_string())
        }
    }

    let pair = Pair::from_right_conv(
        "77".to_string(),
        FlakyConverter {
            should_fail: AtomicBool::new(true),
            calls: AtomicUsize::new(0),
        },
    );

    assert_eq!(pair.try_left(), Err("transient failure"));
    assert_eq!(pair.left_opt(), None);

    const THREADS: usize = 6;
    let barrier = Barrier::new(THREADS);
    std::thread::scope(|s| {
        for _ in 0..THREADS {
            s.spawn(|| {
                barrier.wait();
                assert_eq!(pair.try_left(), Ok(&77));
            });
        }
    });

    assert_eq!(pair.converter().calls.load(Ordering::SeqCst), 2);
    assert_eq!(pair.left_opt(), Some(&77));
}

#[test]
fn test_sync_pair_does_not_poison_on_panic() {
    struct PanickingOnceConverter {
        should_panic: AtomicBool,
        calls: AtomicUsize,
    }

    impl Converter<i32, String> for PanickingOnceConverter {
        type ToLeftError = std::num::ParseIntError;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if self.should_panic.swap(false, Ordering::SeqCst) {
                panic!("boom during conversion");
            }
            right.parse()
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            Ok(left.to_string())
        }
    }

    let pair = Pair::from_right_conv(
        "555".to_string(),
        PanickingOnceConverter {
            should_panic: AtomicBool::new(true),
            calls: AtomicUsize::new(0),
        },
    );

    let res = catch_unwind(AssertUnwindSafe(|| {
        let _ = pair.try_left();
    }));
    assert!(res.is_err());
    assert_eq!(pair.left_opt(), None);

    const THREADS: usize = 6;
    let barrier = Barrier::new(THREADS);
    std::thread::scope(|s| {
        for _ in 0..THREADS {
            s.spawn(|| {
                barrier.wait();
                assert_eq!(pair.try_left(), Ok(&555));
            });
        }
    });

    assert_eq!(pair.converter().calls.load(Ordering::SeqCst), 2);
    assert_eq!(pair.left_opt(), Some(&555));
}

#[test]
fn test_sync_pair_concurrent_readers_and_clone() {
    let conv = fn_converter(
        |s: &String| s.parse::<i32>(),
        |i: &i32| Ok::<String, Infallible>(i.to_string()),
    );
    let pair = Pair::from_right_conv("314".to_string(), conv);

    const THREADS: usize = 8;
    let barrier = Barrier::new(THREADS);

    std::thread::scope(|s| {
        let pair = &pair;
        let barrier = &barrier;
        for idx in 0..THREADS {
            s.spawn(move || {
                barrier.wait();
                match idx % 4 {
                    0 => assert_eq!(pair.try_left(), Ok(&314)),
                    1 => match pair.as_ref() {
                        EitherOrBoth::Right(r) => assert_eq!(r, "314"),
                        EitherOrBoth::Both(l, r) => {
                            assert_eq!(*l, 314);
                            assert_eq!(r, "314");
                        }
                        EitherOrBoth::Left(_) => unreachable!(),
                    },
                    2 => {
                        if let Some(l) = pair.left_opt() {
                            assert_eq!(*l, 314);
                        }
                    }
                    _ => {
                        let cloned = pair.clone();
                        assert_eq!(cloned.try_left(), Ok(&314));
                    }
                }
            });
        }
    });

    assert_eq!(pair.as_ref(), EitherOrBoth::Both(&314, &"314".to_string()));
}

#[test]
fn test_sync_pair_waiter_retries_after_concurrent_error() {
    struct ContendedErrorConverter {
        entered: Barrier,
        first_attempt: AtomicBool,
        calls: AtomicUsize,
    }

    impl Converter<i32, String> for ContendedErrorConverter {
        type ToLeftError = &'static str;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if self.first_attempt.swap(false, Ordering::SeqCst) {
                self.entered.wait();
                std::thread::sleep(Duration::from_millis(20));
                Err("transient error")
            } else {
                right.parse().map_err(|_| "parse error")
            }
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            Ok(left.to_string())
        }
    }

    let pair = Pair::from_right_conv(
        "99".to_string(),
        ContendedErrorConverter {
            entered: Barrier::new(2),
            first_attempt: AtomicBool::new(true),
            calls: AtomicUsize::new(0),
        },
    );

    std::thread::scope(|s| {
        let pair_ref = &pair;
        let t1 = s.spawn(move || pair_ref.try_left());
        let t2 = s.spawn(move || {
            pair_ref.converter().entered.wait();
            pair_ref.try_left()
        });

        assert_eq!(t1.join().unwrap(), Err("transient error"));
        assert_eq!(t2.join().unwrap(), Ok(&99));
    });

    assert_eq!(pair.converter().calls.load(Ordering::SeqCst), 2);
    assert_eq!(pair.left_opt(), Some(&99));
}

#[test]
fn test_sync_pair_waiter_retries_after_concurrent_panic() {
    struct ContendedPanicConverter {
        entered: Barrier,
        first_attempt: AtomicBool,
        calls: AtomicUsize,
    }

    impl Converter<i32, String> for ContendedPanicConverter {
        type ToLeftError = std::num::ParseIntError;
        type ToRightError = Infallible;

        fn convert_to_left(&self, right: &String) -> Result<i32, Self::ToLeftError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if self.first_attempt.swap(false, Ordering::SeqCst) {
                self.entered.wait();
                std::thread::sleep(Duration::from_millis(20));
                panic!("boom while waiter is blocked");
            }
            right.parse()
        }

        fn convert_to_right(&self, left: &i32) -> Result<String, Self::ToRightError> {
            Ok(left.to_string())
        }
    }

    let pair = Pair::from_right_conv(
        "88".to_string(),
        ContendedPanicConverter {
            entered: Barrier::new(2),
            first_attempt: AtomicBool::new(true),
            calls: AtomicUsize::new(0),
        },
    );

    std::thread::scope(|s| {
        let pair_ref = &pair;
        let t1 = s.spawn(move || catch_unwind(AssertUnwindSafe(|| pair_ref.try_left().cloned())));
        let t2 = s.spawn(move || {
            pair_ref.converter().entered.wait();
            pair_ref.try_left()
        });

        assert!(t1.join().unwrap().is_err());
        assert_eq!(t2.join().unwrap(), Ok(&88));
    });

    assert_eq!(pair.converter().calls.load(Ordering::SeqCst), 2);
    assert_eq!(pair.left_opt(), Some(&88));
}

#[test]
fn test_sync_pair_panic_then_mut_invalidation_then_reconvert() {
    let should_panic = AtomicBool::new(true);
    let converter = fn_converter(
        |r: &String| r.parse::<i32>(),
        |l: &i32| -> Result<String, Infallible> {
            if should_panic.swap(false, Ordering::SeqCst) {
                panic!("boom on to_right");
            }
            Ok(l.to_string())
        },
    );

    let mut pair = Pair::from_left_conv(10, converter);
    let res = catch_unwind(AssertUnwindSafe(|| {
        let _ = pair.try_right();
    }));
    assert!(res.is_err());
    assert_eq!(pair.right_opt(), None);

    // Mutate left via `&mut self` (keeps the same TryOnceLock after panic) and re-convert.
    *pair.left_opt_mut().unwrap() = 20;
    assert_eq!(pair.right(), "20");
    assert_eq!(pair.right_opt(), Some(&"20".to_string()));
}

#[test]
fn test_sync_pair_partial_eq_self_reflexivity_and_nan() {
    let conv = fn_converter(
        |r: &String| r.parse::<i32>(),
        |l: &i32| -> Result<String, Infallible> {
            std::thread::yield_now();
            Ok(l.to_string())
        },
    );
    let pair = Pair::from_left_conv(42, conv);
    let barrier = Barrier::new(2);

    std::thread::scope(|s| {
        let pair_ref = &pair;
        let barrier_ref = &barrier;
        s.spawn(move || {
            barrier_ref.wait();
            assert_eq!(pair_ref.right(), "42");
        });
        s.spawn(move || {
            barrier_ref.wait();
            for _ in 0..64 {
                assert_eq!(pair_ref, pair_ref);
            }
        });
    });

    // Self-comparison preserves underlying non-reflexive types such as f64::NAN.
    let nan_conv = fn_converter(
        |r: &f64| Ok::<f64, Infallible>(*r),
        |l: &f64| Ok::<f64, Infallible>(*l),
    );
    let nan_pair = Pair::<f64, f64, _>::from_left_conv(f64::NAN, nan_conv);
    assert_ne!(nan_pair, nan_pair);
}

#[test]
fn test_sync_pair_zst() {
    let calls = AtomicUsize::new(0);
    let conv = fn_converter(
        |_: &()| -> Result<(), Infallible> {
            calls.fetch_add(1, Ordering::SeqCst);
            Ok(())
        },
        |_: &()| -> Result<(), Infallible> {
            calls.fetch_add(1, Ordering::SeqCst);
            Ok(())
        },
    );

    let mut pair = Pair::from_left_conv((), conv);
    assert_eq!(pair.as_ref(), EitherOrBoth::Left(&()));
    assert_eq!(pair.try_right(), Ok(&()));
    assert_eq!(pair.as_ref(), EitherOrBoth::Both(&(), &()));
    assert_eq!(calls.load(Ordering::SeqCst), 1);

    assert_eq!(pair.left_opt_mut(), Some(&mut ()));
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.try_extract_left(), Ok(Some(())));
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&()));
    assert_eq!(pair.try_into_right(), Ok(()));
    assert_eq!(calls.load(Ordering::SeqCst), 2);
}

#[test]
fn test_sync_pair_concurrent_try_with() {
    const THREADS: usize = 8;

    let pair_left = Pair::<i32, String>::from_right("101".to_string());
    let barrier = Barrier::new(THREADS);
    let calls = AtomicUsize::new(0);
    let left_ptrs: Vec<usize> = std::thread::scope(|s| {
        let pair_ref = &pair_left;
        let barrier_ref = &barrier;
        let calls_ref = &calls;
        let handles: Vec<_> = (0..THREADS)
            .map(|_| {
                s.spawn(move || {
                    barrier_ref.wait();
                    let r = unsafe {
                        pair_ref.try_left_with(|s| {
                            calls_ref.fetch_add(1, Ordering::SeqCst);
                            std::thread::yield_now();
                            s.parse()
                        })
                    }
                    .unwrap();
                    assert_eq!(*r, 101);
                    r as *const i32 as usize
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(left_ptrs.windows(2).all(|w| w[0] == w[1]));

    let pair_right = Pair::<i32, String>::from_left(202);
    let barrier = Barrier::new(THREADS);
    let calls = AtomicUsize::new(0);
    let right_ptrs: Vec<usize> = std::thread::scope(|s| {
        let pair_ref = &pair_right;
        let barrier_ref = &barrier;
        let calls_ref = &calls;
        let handles: Vec<_> = (0..THREADS)
            .map(|_| {
                s.spawn(move || {
                    barrier_ref.wait();
                    let r = unsafe {
                        pair_ref.try_right_with(|l| {
                            calls_ref.fetch_add(1, Ordering::SeqCst);
                            std::thread::yield_now();
                            Ok::<String, Infallible>(l.to_string())
                        })
                    }
                    .unwrap();
                    assert_eq!(r, "202");
                    r as *const String as usize
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(right_ptrs.windows(2).all(|w| w[0] == w[1]));
}

#[test]
fn test_sync_pair_try_extract_drop_and_panic_safety() {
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

    let mut pair = Pair::from_left_conv(String::from("val"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_left_with(|l| converter.convert_to_right(l)) },
        Ok(Some(String::from("val")))
    );
    assert_eq!(pair.left_opt(), None);
    assert_eq!(pair.right_opt(), Some(&String::from("right:val")));

    let mut pair = Pair::from_right_conv(String::from("val"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_right_with(|r| converter.convert_to_left(r)) },
        Ok(Some(String::from("val")))
    );
    assert_eq!(pair.right_opt(), None);
    assert_eq!(pair.left_opt(), Some(&String::from("left:val")));

    let mut pair = Pair::from_left_conv(String::from("err"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_left_with(|l| converter.convert_to_right(l)) },
        Err("to_right_error")
    );
    assert_eq!(pair.left_opt(), Some(&String::from("err")));
    assert_eq!(pair.right_opt(), None);

    let mut pair = Pair::from_right_conv(String::from("err"), converter.clone());
    assert_eq!(
        unsafe { pair.try_extract_right_with(|r| converter.convert_to_left(r)) },
        Err("to_left_error")
    );
    assert_eq!(pair.right_opt(), Some(&String::from("err")));
    assert_eq!(pair.left_opt(), None);

    let mut pair = Pair::from_left_conv(String::from("panic"), converter.clone());
    let res = catch_unwind(AssertUnwindSafe(|| unsafe {
        pair.try_extract_left_with(|l| converter.convert_to_right(l))
    }));
    assert!(res.is_err());
    assert_eq!(pair.left_opt(), Some(&String::from("panic")));
    assert_eq!(pair.right_opt(), None);

    let mut pair = Pair::from_right_conv(String::from("panic"), converter.clone());
    let res = catch_unwind(AssertUnwindSafe(|| unsafe {
        pair.try_extract_right_with(|r| converter.convert_to_left(r))
    }));
    assert!(res.is_err());
    assert_eq!(pair.right_opt(), Some(&String::from("panic")));
    assert_eq!(pair.left_opt(), None);
}

#[test]
fn test_sync_boxed_fn_converter_basic_and_debug() {
    use crate::sync::{boxed_fn_converter, BoxedFnConverter};

    let converter: BoxedFnConverter<i32, u8, Infallible, TryFromIntError> = boxed_fn_converter(
        |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32).wrapping_add(100)) },
        |i: &i32| -> Result<u8, TryFromIntError> { i.wrapping_sub(100).try_into() },
    );

    assert_eq!(converter.convert_to_right(&150), Ok(50));
    assert_eq!(converter.convert_to_left(&50), Ok(150));
    assert!(converter.convert_to_right(&50).is_err());

    let debug_str = format!("{converter:?}");
    assert!(debug_str.contains("BoxedFnConverter"));
    assert!(debug_str.contains("<boxed function>"));

    let pair: Pair<i32, u8, BoxedFnConverter<i32, u8, Infallible, TryFromIntError>> =
        Pair::from_right_conv(50u8, converter);
    assert_eq!(pair.left(), &150);
}

#[test]
fn test_sync_boxed_fn_converter_send_sync_and_multithreaded() {
    use crate::sync::{boxed_fn_converter, BoxedFnConverter};
    use ::std::sync::Arc;

    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}

    assert_send::<BoxedFnConverter<i32, String, std::num::ParseIntError, Infallible>>();
    assert_sync::<BoxedFnConverter<i32, String, std::num::ParseIntError, Infallible>>();
    // Even when L/R are !Send + !Sync, the boxed closures themselves are Send + Sync.
    assert_send::<BoxedFnConverter<Rc<i32>, Rc<String>>>();
    assert_sync::<BoxedFnConverter<Rc<i32>, Rc<String>>>();
    assert_send::<Pair<i32, String, BoxedFnConverter<i32, String, std::num::ParseIntError>>>();
    assert_sync::<Pair<i32, String, BoxedFnConverter<i32, String, std::num::ParseIntError>>>();

    let calls = Arc::new(AtomicUsize::new(0));
    let calls_for_conv = Arc::clone(&calls);
    let converter = boxed_fn_converter(
        move |s: &String| -> Result<i32, std::num::ParseIntError> {
            calls_for_conv.fetch_add(1, Ordering::SeqCst);
            std::thread::yield_now();
            s.parse()
        },
        |i: &i32| -> Result<String, Infallible> { Ok(i.to_string()) },
    );

    type SharedPair = Pair<i32, String, BoxedFnConverter<i32, String, std::num::ParseIntError>>;
    let pair: Arc<SharedPair> = Arc::new(Pair::from_right_conv("4242".to_string(), converter));

    const THREADS: usize = 8;
    let barrier = Arc::new(Barrier::new(THREADS));
    let handles: Vec<_> = (0..THREADS)
        .map(|_| {
            let pair = Arc::clone(&pair);
            let barrier = Arc::clone(&barrier);
            std::thread::spawn(move || {
                barrier.wait();
                assert_eq!(pair.try_left(), Ok(&4242));
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }

    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert_eq!(pair.left_opt(), Some(&4242));
}

#[test]
fn test_sync_boxed_fn_converter_into_unsync_and_reexports() {
    use crate::sync::{boxed_fn_converter as sync_boxed, BoxedFnConverter as SyncBoxed};
    use crate::unsync::{boxed_fn_converter as unsync_boxed, BoxedFnConverter as UnsyncBoxed};

    let sync_conv: SyncBoxed<u8, i32, TryFromIntError, Infallible> = sync_boxed(
        |i: &i32| -> Result<u8, TryFromIntError> { (*i - 100).try_into() },
        |u: &u8| -> Result<i32, Infallible> { Ok((*u as i32) + 100) },
    );

    let unsync_conv: crate::BoxedFnConverter<u8, i32, TryFromIntError, Infallible> =
        sync_conv.into();
    assert_eq!(unsync_conv.convert_to_left(&142), Ok(42));
    assert!(unsync_conv.convert_to_left(&50).is_err());
    assert_eq!(unsync_conv.convert_to_right(&42), Ok(142));

    let pair = UnsyncPair::from_right_conv(142i32, unsync_conv);
    assert_eq!(pair.try_left(), Ok(&42u8));

    // Verify `unsync::BoxedFnConverter` and `unsync::boxed_fn_converter` match root exports.
    let reexported: UnsyncBoxed<u8, i32, TryFromIntError, Infallible> = unsync_boxed(
        |i: &i32| -> Result<u8, TryFromIntError> { (*i).try_into() },
        |u: &u8| -> Result<i32, Infallible> { Ok(*u as i32) },
    );
    let root_typed: crate::BoxedFnConverter<u8, i32, TryFromIntError, Infallible> = reexported;
    assert_eq!(root_typed.convert_to_left(&7), Ok(7));
}
