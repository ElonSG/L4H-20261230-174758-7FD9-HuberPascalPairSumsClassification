/-
Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/lefttosolve2/open-math-agents/blob/f4488b5cd84648d74f4bc3c9f8625a7ff8fc4985/reductions/oeis-a394957.R1.H2.R2.H1.R1.lean
Adapted from @neurofoo by extracting the third quartic case and adjusting imports.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
namespace OMA.R_oeis_a394957_R1_H2_R2_H1_R1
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
theorem cert3 (n u : ℤ) (hn : 0 ≤ n) (hu : 1000 ≤ u) (hn' : n ≤ 18*u)
    (e : -u*n^3 + 5*u^2*n^2 + u^3*n + 3*u^4 - 62*u*n^2 - 8*u^2*n - 58*u^3 + 144*n^2 - 40*u*n + 384*u^2 + 192*n - 1040*u + 960 = 0) :
    u ≤ 1983489735168 ∧ u^4 ∣ (3801157632*u*n^2 + 679320576*u^2*n + 2686321152*u^3 - 161243136000*n^2 - 48181837824*u*n - 107148810240*u^2 - 214990848000*n + 737000570880*u - 1074954240000) := by
  have dv : u^4 ∣ (3801157632*u*n^2 + 679320576*u^2*n + 2686321152*u^3 - 161243136000*n^2 - 48181837824*u*n - 107148810240*u^2 - 214990848000*n + 737000570880*u - 1074954240000) := by
    refine ⟨-375*n^6 + 1875*u*n^5 + 375*u^2*n^4 + 1125*u^3*n^3 - 90227*n^5 + 331885*u*n^4 + 45227*u^2*n^3 + 200931*u^3*n^2 - 7307950*n^4 + 16714064*u*n^3 - 312290*u^2*n^2 + 10231128*u^3*n - 228171400*n^3 + 227025088*u*n^2 - 133625296*u^2*n + 135211344*u^3 - 2292001040*n^2 + 749139968*u*n - 2175560768*u^2 - 4079094272*n + 10164939072*u - 13212936448, ?_⟩
    linear_combination (-375*u^3*n^3 - 66977*u^3*n^2 - 54000*u^2*n^2 - 3410376*u^3*n - 6368688*u^2*n - 45070448*u^3 - 7776000*u*n - 146175072*u^2 - 445347072*u - 1119744000) * e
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
end OMA.R_oeis_a394957_R1_H2_R2_H1_R1
