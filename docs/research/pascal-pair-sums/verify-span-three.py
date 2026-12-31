from sage.all import EllipticCurve, QQ, ZZ, binomial
from sage.version import version


def check_models():
    models = (
        (1, "5360n1", (0, 0, 0, -32, -144), 1, (), (QQ(17),)),
        (2, "21440u1", (0, 0, 0, -8, -18), 4, (), (QQ(11),)),
        (3, "3015b1", (0, 0, 1, -18, -61), 4, (2,), (QQ(7), QQ(9), QQ(1161)/4)),
        (6, "192960df1", (0, 0, 0, -72, -486), 4, (), (QQ(63),)),
    )
    offsets = set()
    collisions = set()
    print(f"SageMath {version}")
    for s, label, coefficients, scale, primes, expected in models:
        curve = EllipticCurve(coefficients)
        basis = curve.gens(proof=True, use_database=False, only_use_mwrank=True)
        if len(basis) != 1 or curve.torsion_order() != 1:
            raise ArithmeticError(f"{label}: unexpected Mordell–Weil data")
        if primes:
            points = curve.S_integral_points(list(map(ZZ, primes)), mw_base=basis, proof=True)
        else:
            points = curve.integral_points(mw_base=basis)
        xs = tuple(sorted({point[0] for point in points}))
        if xs != expected:
            raise ArithmeticError(f"{label}: expected {expected}, got {xs}")
        print(f"{label}  basis={basis}  S={primes}  x={xs}")

        for x in xs:
            t = (scale*x - 12*s) / (5*s)
            if t not in ZZ or t < 1 or not (t/s).is_square():
                continue
            t = ZZ(t)
            discriminant = t*(5*t**3 + 36*t**2 + 80*t + 48)
            if not discriminant.is_square():
                raise ArithmeticError(f"{label}: mapped candidate t={t} has a nonsquare discriminant")
            root = discriminant.sqrt()
            offsets.add((t, root))
            for signed_root in (root, -root):
                i = QQ(t**2 - 6*t - 36 + signed_root) / (2*(t+6))
                if i not in ZZ or i < 0:
                    continue
                i = ZZ(i)
                n = 2*i + t + 5
                left = binomial(n, i) + binomial(n, i+3)
                right = 2*binomial(n, i+2)
                if not (i+3 <= n//2 and left == right):
                    raise ArithmeticError(f"Invalid collision after substitution at {(n, i)}")
                collisions.add((n, i, left))
    if offsets != {(1, 13), (2, 28), (6, 132), (75, 13185)}:
        raise ArithmeticError(f"Unexpected offsets: {sorted(offsets)}")
    if collisions != {(19, 4, 54264)}:
        raise ArithmeticError(f"Unexpected collisions: {sorted(collisions)}")
    print(f"Offset and discriminant-root pairs: {sorted(offsets)}")
    print(f"Collision row, start and common sum: {sorted(collisions)}")


if __name__ == "__main__":
    check_models()
