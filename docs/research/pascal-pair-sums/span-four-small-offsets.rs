fn weights(i: i128, t: i128) -> [i128; 5] {
    let mut weights = [0; 5];
    for (k, weight) in weights.iter_mut().enumerate() {
        *weight = (0..4)
            .map(|j| {
                let j = j as i128;
                if j < k as i128 {
                    i + t + 8 - j
                } else {
                    i + j + 1
                }
            })
            .product();
    }
    weights
}

fn main() {
    let mut checked = 0;
    let mut hits = Vec::new();
    for t in 0..=1000_i128 {
        for n in ((t + 8)..(18 * (t + 6))).step_by(2) {
            let i = (n - t - 8) / 2;
            let w = weights(i, t);
            for (a, b) in [(2, 3), (3, 3)] {
                if w[0] + w[4] == w[a] + w[b] {
                    hits.push((n, i, t, a, b));
                }
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 4_304_550);
    assert!(hits.is_empty(), "unexpected folded collision {hits:?}");
    println!("Checked {checked} folded candidates for each of two left-longer shapes.");
    assert_eq!(weights(0, 0), [24, 192, 672, 1344, 1680]);
    for (t, i, left, right) in [(0, 13, 840, -84), (1, 39, 3216, -672), (2, 125, 12744, -4320)] {
        let difference = |i| {
            let w = weights(i, t);
            w[0] + w[4] - w[1] - w[2]
        };
        assert_eq!(difference(i), left);
        assert_eq!(difference(i + 1), right);
        println!("Right mixed, t={t}, consecutive starts {i}, {}: {left}, {right}.", i + 1);
    }
}
