fn weight(i: i128, t: i128, k: usize) -> i128 {
    (0..7)
        .map(|j| {
            if j < k {
                i + t + 14 - j as i128
            } else {
                i + j as i128 + 1
            }
        })
        .product()
}

fn residual(i: i128, t: i128, a: usize, b: usize) -> i128 {
    weight(i, t, 0) + weight(i, t, 7) - weight(i, t, a) - weight(i, t, b)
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
    let mut hi = 18 * (t + 8);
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
    for a in 1..7 {
        for b in a..7 {
            if a + b <= 7 {
                continue;
            }
            println!("private def sign{a}{b} : List ℕ := [");
            for t in 0..=1000 {
                let code = match certificate(t, a, b) {
                    Sign::InitialNegative => 0,
                    Sign::Bracket(i) => i + 1,
                    Sign::Zero(i) => panic!("exact root at t={t}, i={i}, shape={a},{b}"),
                };
                print!("{code}");
                if t < 1000 {
                    if t % 16 == 15 { println!(","); } else { print!(", "); }
                }
            }
            println!("]\n");
        }
    }
}
