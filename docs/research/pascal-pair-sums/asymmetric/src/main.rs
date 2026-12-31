use num_bigint::BigUint;
use std::{cmp::Ordering, env};

#[derive(Clone, Copy)]
struct Shape {
    span: u64,
    left: u64,
    right: u64,
}

impl Shape {
    fn residual_sign(self, offset: u64, start: u64) -> Ordering {
        let inner_right = self.span - self.right;
        let outer_left: BigUint = (1..=self.span).map(|step| start + step).product();
        let mut current = outer_left.clone();
        let mut inner_left = BigUint::default();
        let mut inner_right_value = BigUint::default();
        for step in 1..=self.span {
            current *= start + offset + self.span + 1 - step;
            current /= start + step;
            if step == self.left {
                inner_left = current.clone();
            }
            if step == inner_right {
                inner_right_value = current.clone();
            }
        }
        (outer_left + current).cmp(&(inner_left + inner_right_value))
    }

    fn last_offset(self) -> u64 {
        let numerator = self.span * (self.left + self.right)
            - self.left * self.left
            - self.right * self.right;
        (numerator - 1) / (self.right - self.left)
    }

    fn search(self, offset: u64) -> Pivot {
        match self.residual_sign(offset, 0) {
            Ordering::Less => return Pivot::InitiallyNegative,
            Ordering::Equal => return Pivot::Collision(0),
            Ordering::Greater => {}
        }
        let mut low = 0;
        let mut high = 1;
        loop {
            match self.residual_sign(offset, high) {
                Ordering::Less => break,
                Ordering::Equal => return Pivot::Collision(high),
                Ordering::Greater => {
                    low = high;
                    high = high.checked_mul(2).expect("search start exceeds u64");
                }
            }
        }
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            match self.residual_sign(offset, middle) {
                Ordering::Less => high = middle,
                Ordering::Equal => return Pivot::Collision(middle),
                Ordering::Greater => low = middle,
            }
        }
        assert_eq!(self.residual_sign(offset, low), Ordering::Greater);
        assert_eq!(self.residual_sign(offset, high), Ordering::Less);
        Pivot::AdjacentRows
    }
}

enum Pivot {
    InitiallyNegative,
    AdjacentRows,
    Collision(u64),
}

fn main() {
    let mut args = env::args().skip(1);
    let span_limit: u64 = args
        .next()
        .expect("maximum span")
        .parse()
        .expect("integer span");
    let left_window = match args.next().as_deref() {
        None => false,
        Some("--left-window") => true,
        Some(_) => panic!("expected --left-window"),
    };
    assert!(args.next().is_none(), "unexpected arguments");
    let first_span = if left_window { 7 } else { 3 };
    assert!((first_span..=60).contains(&span_limit));
    let mut shapes = 0;
    let mut offsets = 0;
    let mut initially_negative = 0;
    let mut adjacent_rows = 0;
    let mut collisions = 0;
    for span in first_span..=span_limit {
        for left in 1..span {
            let right_start = if left_window { 1 } else { left + 1 };
            let right_end = if left_window {
                (left - 1).min(span - left)
            } else {
                span - left
            };
            for right in right_start..=right_end {
                let shape = Shape { span, left, right };
                shapes += 1;
                let last_offset = if left_window { span + 100 } else { shape.last_offset() };
                for offset in span..=last_offset {
                    offsets += 1;
                    match shape.search(offset) {
                        Pivot::InitiallyNegative => initially_negative += 1,
                        Pivot::AdjacentRows => adjacent_rows += 1,
                        Pivot::Collision(start) => {
                            collisions += 1;
                            let row = 2 * start + span + offset;
                            println!(
                                "collision n={row} i={start} span={span} left={left} right={right}"
                            );
                        }
                    }
                }
            }
        }
    }
    assert_eq!(offsets, initially_negative + adjacent_rows + collisions);
    println!(
        "span {span_limit}: {shapes} shapes, {offsets} offsets, \
         {initially_negative} initially negative, {adjacent_rows} adjacent rows, \
         {collisions} explicit collisions"
    );
}
