fn weight(i: i128, t: i128, k: usize) -> i128 {
    (0..5)
        .map(|j| {
            if j < k {
                i + t + 10 - j as i128
            } else {
                i + j as i128 + 1
            }
        })
        .product()
}

fn residual(i: i128, t: i128, a: usize, b: usize) -> i128 {
    weight(i, t, 0) + weight(i, t, 5) - weight(i, t, a) - weight(i, t, b)
}

enum Sign {
    InitialNegative,
    Bracket(i128),
    Zero(i128),
}

fn certificate(t: i128, a: usize, b: usize) -> Sign {
    let first = residual(0, t, a, b);
    if first < 0 {
        return Sign::InitialNegative;
    }
    if first == 0 {
        return Sign::Zero(0);
    }
    let mut lo = 0;
    let mut hi = 18 * (t + 6);
    assert!(residual(hi, t, a, b) < 0, "missing upper sign for {t},{a},{b}");
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        let sign = residual(mid, t, a, b);
        if sign == 0 {
            return Sign::Zero(mid);
        }
        if sign > 0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    assert!(residual(lo, t, a, b) > 0);
    assert!(residual(hi, t, a, b) < 0);
    Sign::Bracket(lo)
}

fn main() {
    for (name, a, b) in [
        ("mixedSecondFourth", 2, 4),
        ("repeatedThird", 3, 3),
        ("mixedThirdFourth", 3, 4),
        ("repeatedFourth", 4, 4),
    ] {
        println!("def {name} : List ℕ := [");
        for t in 0..=1000 {
            let code = match certificate(t, a, b) {
                Sign::InitialNegative => 0,
                Sign::Bracket(i) => i + 1,
                Sign::Zero(i) => {
                    assert_eq!((a, b, t, i), (3, 4, 10, 16));
                    0
                }
            };
            print!("{code}");
            if t < 1000 {
                print!(",");
                if t % 16 == 15 {
                    println!();
                } else {
                    print!(" ");
                }
            }
        }
        println!("]\n");
    }
}
