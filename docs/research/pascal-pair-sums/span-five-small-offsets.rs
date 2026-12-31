fn weights(i: i128, t: i128) -> [i128; 6] {
    std::array::from_fn(|k| {
        (0..5)
            .map(|j| {
                let j = j as i128;
                if j < k as i128 {
                    i + t + 10 - j
                } else {
                    i + j + 1
                }
            })
            .product()
    })
}

fn main() {
    let shapes = [(2, 4), (3, 3)];
    let mut hits = Vec::new();
    let mut checked = 0;
    for t in 0_i128..=1000 {
        for n in ((t + 10)..(18 * (t + 6))).step_by(2) {
            let i = (n - t - 10) / 2;
            let w = weights(i, t);
            for (a, b) in shapes {
                if w[0] + w[5] == w[a] + w[b] {
                    hits.push((n, i, t, a, b));
                }
            }
            checked += 1;
        }
    }

    assert_eq!(checked, 4_303_549);
    assert!(hits.is_empty(), "unexpected folded collision {hits:?}");

    let boundary = weights(0, 0);
    assert_eq!(boundary, [120, 1200, 5400, 14_400, 25_200, 30_240]);
    println!("Checked {checked} folded candidates per shape.");
    for (a, b) in shapes {
        println!(
            "Shape ({a},{b}) has no collision and row 10 starts with residual {}.",
            boundary[0] + boundary[5] - boundary[a] - boundary[b]
        );
    }
}
