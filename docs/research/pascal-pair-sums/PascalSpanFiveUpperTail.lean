/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanFiveSourceMap
import PascalSpanFiveMergedCutoff
import PascalSpanFiveMergedTail

namespace PascalSpanFiveSourceMap

theorem large_offset_exclusion {h i : ℤ} (hi : 0 ≤ i) (hh : 1000 < h) :
    huber h i ≠ 0 := by
  intro he
  let n := 2*i+h+10
  let u := h+10
  have hn : 0 < n := by dsimp [n]; omega
  have hu : 1000 ≤ u := by dsimp [u]; omega
  have hr : residual512 n h = 0 := by
    dsimp [n]
    rw [source_polynomial_identity, he, mul_zero]
  have hn18 : n ≤ 18*u := by
    have hregion := upper_region (show 0 ≤ h by omega) hr
    dsimp [u]
    omega
  have hshift :
      -u*n^3 + 5*u^2*n^2 + u^3*n + 3*u^4 - 62*u*n^2 - 8*u^2*n - 58*u^3
        + 144*n^2 - 40*u*n + 384*u^2 + 192*n - 1040*u + 960 = 0 := by
    unfold residual512 at hr
    dsimp [u]
    linear_combination hr
  have hmax := (OMA.R_oeis_a394957_R1_H2_R2_H1_R1.cert3 n u hn.le hu hn18 hshift).1
  exact OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H1.checkedThirdCase hu hmax hn hshift

end PascalSpanFiveSourceMap

#print axioms PascalSpanFiveSourceMap.large_offset_exclusion
