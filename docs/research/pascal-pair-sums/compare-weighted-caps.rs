use std::env;

fn previous_numerator(span: i64, left: i64, offset: i64) -> i64 {
    left * (offset + span - left) * (span - 1) * offset
}

fn refined_numerator(span: i64, left: i64, offset: i64) -> i64 {
    (0..left)
        .map(|j| (offset + span - 2 * j - 1) * (span - 1 - j) * (offset - j))
        .sum()
}

fn eligible_starts(numerator: i64, mass_difference: i64, offset: i64) -> i64 {
    assert!(mass_difference > 0);
    (numerator / mass_difference - offset - 1).max(0)
}

fn main() {
    let mut args = env::args().skip(1);
    let maximum_span: i64 = args
        .next()
        .expect("maximum span")
        .parse()
        .expect("integer span");
    let extra_offsets: i64 = args
        .next()
        .expect("maximum extra offset")
        .parse()
        .expect("integer offset");
    assert!(args.next().is_none());
    assert!((7..=60).contains(&maximum_span));
    assert!((0..=10_000).contains(&extra_offsets));

    let row_nineteen = (3, 2, 8);
    assert_eq!(
        previous_numerator(row_nineteen.0, row_nineteen.1, row_nineteen.2),
        288
    );
    assert_eq!(
        refined_numerator(row_nineteen.0, row_nineteen.1, row_nineteen.2),
        216
    );

    let mut cases = 0;
    let mut fewer_starts = 0;
    let mut newly_empty = 0;
    let mut previous_total = 0;
    let mut refined_total = 0;
    for span in 7..=maximum_span {
        for left in 2..span {
            for right in 1..=(left - 1).min(span - left) {
                for offset in span..=span + extra_offsets {
                    let difference =
                        left * (offset + span - left) - right * (offset - span + right);
                    let previous =
                        eligible_starts(previous_numerator(span, left, offset), difference, offset);
                    let refined =
                        eligible_starts(refined_numerator(span, left, offset), difference, offset);
                    assert!(refined <= previous);
                    cases += 1;
                    fewer_starts += i64::from(refined < previous);
                    newly_empty += i64::from(refined == 0 && previous > 0);
                    previous_total += previous;
                    refined_total += refined;
                }
            }
        }
    }
    println!("cases={cases} fewer_starts={fewer_starts} newly_empty={newly_empty}");
    println!("previous_starts={previous_total} refined_starts={refined_total}");
}
