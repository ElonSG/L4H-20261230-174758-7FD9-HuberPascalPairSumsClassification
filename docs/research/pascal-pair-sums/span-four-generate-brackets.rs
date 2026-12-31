fn residual(i: i128, t: i128, a: usize, b: usize) -> i128 {
    let weight = |k: usize| -> i128 {
        (0..4)
            .map(|j| {
                let q = j as i128;
                if j < k { i + t + 8 - q } else { i + q + 1 }
            })
            .product()
    };
    weight(0) + weight(4) - weight(a) - weight(b)
}

fn main() {
    for (name, a, b) in [("leftMixed", 2, 3), ("leftRepeated", 3, 3)] {
        println!("def {name} : List ℕ := [");
        for t in 0..=1000_i128 {
            let mut encoded = 0;
            if residual(0, t, a, b) >= 0 {
                let mut low = 0;
                let mut high = 18 * (t + 6);
                assert!(residual(0, t, a, b) > 0);
                assert!(residual(high, t, a, b) < 0);
                while low + 1 < high {
                    let midpoint = (low + high) / 2;
                    if residual(midpoint, t, a, b) > 0 {
                        low = midpoint;
                    } else {
                        high = midpoint;
                    }
                }
                assert!(residual(low, t, a, b) > 0);
                assert!(residual(high, t, a, b) < 0);
                encoded = low + 1;
            }
            print!("{encoded}");
            if t < 1000 {
                print!(", ");
            }
            if t % 16 == 15 {
                println!();
            }
        }
        println!("]\n");
    }
}
