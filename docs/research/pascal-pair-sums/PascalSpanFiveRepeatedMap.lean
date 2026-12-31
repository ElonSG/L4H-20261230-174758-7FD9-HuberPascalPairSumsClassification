/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PascalSpanFiveRepeatedMap

def residual511 (n t : ℤ) : ℤ :=
  -3*n^4*t - 23*n^4 + 8*n^3*t^2 + 44*n^3*t - 44*n^3 + 2*n^2*t^3
    + 30*n^2*t^2 + 16*n^2*t - 532*n^2 + 8*n*t^4 + 156*n*t^3
    + 1004*n*t^2 + 2200*n*t + 464*n + t^5 + 33*t^4 + 384*t^3
    + 1932*t^2 + 3920*t + 1920

def cleared (i t : ℤ) : ℤ :=
  (i+1)*(i+2)*(i+3)*(i+4)*(i+5)
    - (i+4-t)*(i+t+7)*(i+t+8)*(i+t+9)*(i+t+10)

theorem source_polynomial_identity (i t : ℤ) :
    residual511 (2*i+t+10) t = 16*cleared i t := by
  unfold residual511 cleared
  ring

theorem source_product_identity (i t : ℤ) :
    cleared i t =
      (i+1)*(i+2)*(i+3)*(i+4)*(i+5)
        -(i+4-t)*(i+t+7)*(i+t+8)*(i+t+9)*(i+t+10) := rfl

theorem head_region {n t : ℤ} (ht : 0 ≤ t) (h : residual511 n t = 0) :
    n < 18*(t+6) := by
  by_contra! hbad
  let j := n-18*(t+6)
  have hj : 0 ≤ j := by dsimp [j]; omega
  have hrep : n = 18*(t+6)+j := by dsimp [j]; ring
  have hp : 0 < -residual511 (18*(t+6)+j) t := by
    unfold residual511
    ring_nf
    positivity
  rw [← hrep,h] at hp
  omega

theorem lower_region {i t : ℤ} (hi : 0 ≤ i) (ht : 0 ≤ t)
    (h : cleared i t = 0) : 3*t ≤ 2*i+t+10 := by
  by_contra! hbad
  have hm : i+4-t < 0 := by omega
  have hp : 0 < (i+1)*(i+2)*(i+3)*(i+4)*(i+5) := by positivity
  have hq : 0 < (i+t+7)*(i+t+8)*(i+t+9)*(i+t+10) := by positivity
  have hmul : (i+4-t)*((i+t+7)*(i+t+8)*(i+t+9)*(i+t+10)) < 0 :=
    mul_neg_of_neg_of_pos hm hq
  unfold cleared at h
  nlinarith only [h,hp,hmul]

end PascalSpanFiveRepeatedMap

#print axioms PascalSpanFiveRepeatedMap.source_polynomial_identity
#print axioms PascalSpanFiveRepeatedMap.head_region
#print axioms PascalSpanFiveRepeatedMap.lower_region
