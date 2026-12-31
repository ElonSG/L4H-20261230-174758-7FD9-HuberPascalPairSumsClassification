fn leading_coefficients(span: i128, outer_gap: i128, shift: i128) -> [i128; 7] {
    let product = |split| {
        let mut coefficients = [0; 7];
        coefficients[0] = 1;
        for index in 0..span {
            let sign = if index < split { 1 } else { -1 };
            let centered = span - 1 - 2 * index;
            let quadratic = 1 - shift + sign * centered;
            for degree in (1..=6).rev() {
                coefficients[degree] += sign * coefficients[degree - 1];
                if degree >= 2 {
                    coefficients[degree] += quadratic * coefficients[degree - 2];
                }
            }
        }
        coefficients
    };
    let lower = product(0);
    let upper = product(span);
    let first = product(outer_gap);
    let second = product(span - outer_gap);
    let mut residual = [0; 7];
    for degree in 0..=6 {
        residual[degree] = lower[degree] + upper[degree] - first[degree] - second[degree];
    }
    residual
}

fn check_fourth_coefficient(span: i128, gap: i128, shift: i128) {
    let residual = leading_coefficients(span, gap, shift);
    let numerator = span * span + (span - 2 * gap).pow(2) + 8;
    assert_eq!(6 * residual[4], 4 * gap * (span - gap) * (6 * shift - numerator));
    assert_eq!(residual[..4], [0; 4]);
    assert_eq!(residual[5], 0);
}

fn main() {
    let mut cases = 0;
    for span in 2_i128..=128 {
        for gap in 1..=span / 2 {
            let numerator = span * span + (span - 2 * gap).pow(2) + 8;
            for shift in [numerator / 6 - 1, numerator / 6, numerator / 6 + 1] {
                check_fourth_coefficient(span, gap, shift);
                cases += 1;
            }
        }
    }
    println!("Checked {cases} exact coefficient comparisons through span 128.");
    let exceptional = leading_coefficients(61, 2, 1163);
    let next = leading_coefficients(61, 2, 1164);
    let nonexceptional = leading_coefficients(62, 2, 1204);
    assert_eq!((exceptional[4], exceptional[6], next[4]), (0, -507_660_544, 472));
    assert_eq!(nonexceptional[4], 640);
    println!("(61,2,1163): t4={}, t6={}, next t4={}", exceptional[4], exceptional[6], next[4]);
    println!("(62,2,1204): t4={}", nonexceptional[4]);
}
