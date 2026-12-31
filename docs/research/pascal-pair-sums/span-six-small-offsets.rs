fn weights(i: i128, t: i128) -> [i128; 7] {
    std::array::from_fn(|k| {
        (0..6)
            .map(|j| {
                let j = j as i128;
                if j < k as i128 {
                    i + t + 12 - j
                } else {
                    i + j + 1
                }
            })
            .product()
    })
}

fn main() {
    let shapes = [(2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)];
    let mut checked = 0;
    let mut hits = Vec::new();
    for t in 0_i128..=1000 {
        for n in ((t + 12)..(18 * (t + 7))).step_by(2) {
            let i = (n - t - 12) / 2;
            let w = weights(i, t);
            for (a, b) in shapes {
                if w[0] + w[6] == w[a] + w[b] {
                    hits.push((n, i, t, a, b));
                }
            }
            checked += 1;
        }
    }
    println!("Checked {checked} candidates per shape, across {} shapes.", shapes.len());
    println!("Exact zeros (row, start, offset, inner offsets): {hits:?}");
}
