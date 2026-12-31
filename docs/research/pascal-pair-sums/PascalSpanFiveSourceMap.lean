/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PascalSpanFiveSourceMap

/-- Felix Huber's equation in the folded half-row, with h = n - 2i - 10. -/
def huber (h i : ℤ) : ℤ :=
  h^4 + 2*h^3*i + 24*h^3 + h^2*i^2 + 27*h^2*i + 181*h^2
    - h*i^3 - 11*h*i^2 + 2*h*i + 314*h - 10*i^3 - 138*i^2 - 632*i - 840

/-- The polynomial f512 in the Open Math Agents short-span proof submission. -/
def residual512 (n h : ℤ) : ℤ :=
  -n^3*h - 10*n^3 + 5*n^2*h^2 + 38*n^2*h + 24*n^2 + n*h^3
    + 22*n*h^2 + 100*n*h - 8*n + 3*h^4 + 62*h^3 + 444*h^2 + 1240*h + 960

theorem source_polynomial_identity (i h : ℤ) :
    residual512 (2*i+h+10) h = 8*huber h i := by
  unfold residual512 huber
  ring

theorem clearing_identity (i h : ℤ) :
    (i+1)*(i+2)*(i+3)*(i+4)*(i+5)
    + (i+h+10)*(i+h+9)*(i+h+8)*(i+h+7)*(i+h+6)
    - (i+h+10)*(i+h+9)*(i+h+8)*(i+4)*(i+5)
    - (i+h+10)*(i+h+9)*(i+h+8)*(i+h+7)*(i+5)
    = (2*i+h+11)*huber h i := by
  unfold huber
  ring

theorem lower_region {i h : ℤ} (hi : 0 ≤ i) (he : huber h i = 0) :
    3*h+2 < 2*i+h+10 := by
  by_contra! hbad
  let j := h-i-4
  have hj : 0 ≤ j := by dsimp [j]; omega
  have hrep : h = i+j+4 := by dsimp [j]; ring
  have hp : 0 < huber (i+j+4) i := by
    unfold huber
    ring_nf
    positivity
  rw [← hrep, he] at hp
  omega

theorem upper_region {n h : ℤ} (hh : 0 ≤ h) (he : residual512 n h = 0) :
    n < 18*(h+6) := by
  by_contra! hbad
  let j := n-18*(h+6)
  have hj : 0 ≤ j := by dsimp [j]; omega
  have hrep : n = 18*(h+6)+j := by dsimp [j]; ring
  have hp : 0 < -residual512 (18*(h+6)+j) h := by
    unfold residual512
    ring_nf
    positivity
  rw [← hrep, he] at hp
  omega

end PascalSpanFiveSourceMap

#print axioms PascalSpanFiveSourceMap.source_polynomial_identity
#print axioms PascalSpanFiveSourceMap.clearing_identity
