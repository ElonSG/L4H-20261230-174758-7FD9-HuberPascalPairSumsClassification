/-
Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
The two certificates and their supporting argument are from @neurofoo.
Source: https://github.com/lefttosolve2/open-math-agents/blob/f4488b5cd84648d74f4bc3c9f8625a7ff8fc4985/reductions/oeis-a394957.R1.H2.R2.H1.R1.lean
Adapted to a standalone module with two cases, explicit formulas and adjusted imports.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
namespace PascalSpanFourTail
private theorem cutoff {u p K : ℤ} (hu : 1000 ≤ u) (hp : 0 < p)
    (upper : p ≤ K*u^3) (dv : u^4 ∣ p) : u ≤ K := by
  obtain ⟨v, hv⟩ := dv
  have hu3 : 0 < u^3 := pow_pos (by omega) _
  have hu4 : 0 < u^4 := pow_pos (by omega) _
  have hv1 : 1 ≤ v := by
    by_contra! bad
    have h := mul_nonpos_of_nonneg_of_nonpos hu4.le (show v ≤ 0 by omega)
    omega
  have hle := mul_le_mul_of_nonneg_left hv1 hu4.le
  apply le_of_mul_le_mul_right _ hu3
  rw [← pow_succ']
  rw [mul_one, ← hv] at hle
  exact hle.trans upper
set_option maxHeartbeats 1600000 in
theorem cert1 (n u : ℤ) (hn : 0 ≤ n) (hu : 1000 ≤ u) (hn' : n ≤ 18*u)
    (e : -u*n^3 + 3*u^2*n^2 + u^3*n + u^4 - 27*u*n^2 - 6*u^2*n - 11*u^3 + 36*n^2 - 15*u*n + 35*u^2 + 48*n - 37*u + 12 = 0) :
    u ≤ 224554511232 ∧ u^4 ∣ (668860416*u*n^2 + 263078784*u^2*n + 192504960*u^3 - 1486460160*n^2 + 84354048*u*n - 1087519104*u^2 - 1981946880*n + 1397440512*u - 495486720) := by
  have dv : u^4 ∣ (668860416*u*n^2 + 263078784*u^2*n + 192504960*u^3 - 1486460160*n^2 + 84354048*u*n - 1087519104*u^2 - 1981946880*n + 1397440512*u - 495486720) := by
    refine ⟨-885*n^6 + 2655*u*n^5 + 885*u^2*n^4 + 885*u^3*n^3 - 77704*n^5 + 156117*u*n^4 + 44074*u^2*n^3 + 53809*u^3*n^2 - 2157905*n^4 + 2102082*u*n^3 + 227328*u^2*n^2 + 787367*u^3*n - 20408128*n^3 + 2357030*u*n^2 - 6065322*u^2*n + 1476331*u^3 - 47081791*n^2 + 11211871*u*n - 12561365*u^2 - 35926136*n + 22069733*u - 4045051, ?_⟩
    linear_combination (-885*u^3*n^3 - 53809*u^3*n^2 - 31860*u^2*n^2 - 787367*u^3*n - 1119384*u^2*n - 1476331*u^3 - 1146960*u*n - 3678276*u^2 - 10859184*u - 41290560) * e
  refine ⟨cutoff hu ?_ ?_ dv, dv⟩
  · have pu : 0 ≤ u := by omega
    have pn := sq_nonneg n
    have a : 1000*u ≤ u^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu pu
    have b : 1000*u^2 ≤ u^3 := by simpa only [pow_succ' u 2] using mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith only [hu, hn, pn, a, b, mul_le_mul_of_nonneg_right hu hn,
      mul_le_mul_of_nonneg_right a hn, mul_le_mul_of_nonneg_right hu pn]
  · have pu : 0 ≤ u := by omega
    have a : u ≤ u^3 := by
      have x := pow_le_pow_right₀ (show 1 ≤ u by omega) (show 1 ≤ (3:ℕ) by decide)
      simpa using x
    have b : u^2 ≤ u^3 := pow_le_pow_right₀ (show 1 ≤ u by omega) (by decide : (2:ℕ) ≤ 3)
    have c : u*n ≤ 18*u^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' pu]
    have d : u^2*n ≤ 18*u^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg u)]
    have f : u*n^2 ≤ 324*u^3 := by
      have r : n^2 ≤ 324*u^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 18*u-n by omega) (show 0 ≤ 18*u+n by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left r pu]
    nlinarith only [hu, hn, hn', a, b, c, d, f, sq_nonneg n, sq_nonneg u, mul_nonneg pu hn]

set_option maxHeartbeats 1600000 in
theorem cert2 (n u : ℤ) (hn : 0 ≤ n) (hu : 1000 ≤ u) (hn' : n ≤ 18*u)
    (e : -u*n^3 + 7*u^2*n^2 + u^3*n + u^4 - 107*u*n^2 - 6*u^2*n - 27*u^3 + 360*n^2 - 87*u*n + 271*u^2 + 480*n - 1213*u + 2040 = 0) :
    u ≤ 96024779627520 ∧ u^4 ∣ (271351296000*u*n^2 + 42821683200*u^2*n + 38424529920*u^3 - 3376028160000*n^2 - 196701696000*u*n - 932899276800*u^2 - 4501370880000*n + 7297744896000*u - 19130826240000) := by
  have dv : u^4 ∣ (271351296000*u*n^2 + 42821683200*u^2*n + 38424529920*u^3 - 3376028160000*n^2 - 196701696000*u*n - 932899276800*u^2 - 4501370880000*n + 7297744896000*u - 19130826240000) := by
    refine ⟨-201*n^6 + 1407*u*n^5 + 201*u^2*n^4 + 201*u^3*n^3 - 79408*n^5 + 404101*u*n^4 + 52474*u^2*n^3 + 57901*u^3*n^2 - 10173041*n^4 + 31046094*u*n^3 + 2975700*u^2*n^2 + 4466667*u^3*n - 468877512*n^3 + 543454930*u*n^2 - 29784666*u^2*n + 77617023*u^3 - 5997146203*n^2 + 814493859*u*n - 1695625341*u^2 - 9698727432*n + 12232108473*u - 30330464619, ?_⟩
    linear_combination (-201*u^3*n^3 - 57901*u^3*n^2 - 72360*u^2*n^2 - 4466667*u^3*n - 13198320*u^2*n - 77617023*u^3 - 26049600*u*n - 400034280*u^2 - 1998820800*u - 9377856000) * e
  refine ⟨cutoff hu ?_ ?_ dv, dv⟩
  · have pu : 0 ≤ u := by omega
    have pn := sq_nonneg n
    have a : 1000*u ≤ u^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu pu
    have b : 1000*u^2 ≤ u^3 := by simpa only [pow_succ' u 2] using mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith only [hu, hn, pn, a, b, mul_le_mul_of_nonneg_right hu hn,
      mul_le_mul_of_nonneg_right a hn, mul_le_mul_of_nonneg_right hu pn]
  · have pu : 0 ≤ u := by omega
    have a : u ≤ u^3 := by
      have x := pow_le_pow_right₀ (show 1 ≤ u by omega) (show 1 ≤ (3:ℕ) by decide)
      simpa using x
    have b : u^2 ≤ u^3 := pow_le_pow_right₀ (show 1 ≤ u by omega) (by decide : (2:ℕ) ≤ 3)
    have c : u*n ≤ 18*u^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' pu]
    have d : u^2*n ≤ 18*u^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg u)]
    have f : u*n^2 ≤ 324*u^3 := by
      have r : n^2 ≤ 324*u^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 18*u-n by omega) (show 0 ≤ 18*u+n by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left r pu]
    nlinarith only [hu, hn, hn', a, b, c, d, f, sq_nonneg n, sq_nonneg u, mul_nonneg pu hn]

end PascalSpanFourTail
