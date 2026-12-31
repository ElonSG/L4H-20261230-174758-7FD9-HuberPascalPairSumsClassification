/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PascalSpanFour

def w0 {R : Type*} [Ring R] (i : R) := (i+1)*(i+2)*(i+3)*(i+4)
def w1 {R : Type*} [Ring R] (i t : R) := (i+t+8)*(i+2)*(i+3)*(i+4)
def w2 {R : Type*} [Ring R] (i t : R) := (i+t+8)*(i+t+7)*(i+3)*(i+4)
def w3 {R : Type*} [Ring R] (i t : R) := (i+t+8)*(i+t+7)*(i+t+6)*(i+4)
def w4 {R : Type*} [Ring R] (i t : R) := (i+t+8)*(i+t+7)*(i+t+6)*(i+t+5)

def f411 (n t : ℤ) : ℤ :=
  -n^3*t - 7*n^3 + 3*n^2*t^2 + 15*n^2*t - 6*n^2 + n*t^3 + 15*n*t^2
    + 48*n*t - 8*n + t^4 + 17*t^3 + 98*t^2 + 208*t + 96

def f412 (n t : ℤ) : ℤ :=
  -n^3*t - 11*n^3 + 7*n^2*t^2 + 47*n^2*t + 30*n^2 + n*t^3 + 27*n*t^2
    + 144*n*t + 128*n + t^4 + 17*t^3 + 106*t^2 + 272*t + 192

theorem map411 (i t : ℤ) :
    f411 (2*i+t+8) t = 4*(w0 i+w4 i t-2*w3 i t) := by
  unfold f411 w0 w4 w3
  ring

theorem map412 (i t : ℤ) :
    f412 (2*i+t+8) t = 8*(w0 i+w4 i t-w2 i t-w3 i t) := by
  unfold f412 w0 w4 w2 w3
  ring

theorem right_repeated_pos {i t : ℤ} (hi : 0 ≤ i) (ht : 0 ≤ t) :
    0 < w0 i + w4 i t - 2*w1 i t := by
  unfold w0 w4 w1
  ring_nf
  positivity

theorem right_mixed_pos {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < w0 i + w4 i (j+3) - w1 i (j+3) - w2 i (j+3) := by
  unfold w0 w4 w1 w2
  ring_nf
  positivity

def equal_gap (i v : ℤ) : ℤ :=
  (v-3)*(i+v+4)*(i+v+3)*(i+v+2) - (v+3)*(i+2)*(i+3)*(i+4)

theorem gap_factor (i t : ℤ) :
    w0 i+w4 i t-w1 i t-w3 i t = equal_gap i (t+4) := by
  unfold w0 w4 w1 w3 equal_gap
  ring

theorem equal_gap_bracket {v : ℤ} (hv : 4 ≤ v) :
    let x := (v*(v-1)-10)/2
    0 < equal_gap x v ∧ equal_gap (x+1) v < 0 := by
  have heven : 2 ∣ v*(v-1)-10 := by
    rcases (show v % 2=0 ∨ v % 2=1 by omega) with h | h
    · obtain ⟨q,hq⟩ : ∃ q : ℤ, v=2*q := ⟨v/2,by omega⟩
      refine ⟨q*(2*q-1)-5,?_⟩
      rw [hq]
      ring
    · obtain ⟨q,hq⟩ : ∃ q : ℤ, v=2*q+1 := ⟨v/2,by omega⟩
      refine ⟨q*(2*q+1)-5,?_⟩
      rw [hq]
      ring
  obtain ⟨k,hk⟩ := heven
  have hx : (v*(v-1)-10)/2 = k := by rw [hk]; omega
  rw [hx]
  have hs : 2*k = v*(v-1)-10 := hk.symm
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ v = 4+u := ⟨v-4,by omega,by omega⟩
  have hp : 0 < 8*equal_gap k (4+u) := by
    calc
      0 < (4+u-3)*(2*k+2*(4+u)+8)*(2*k+2*(4+u)+6)*(2*k+2*(4+u)+4) -
          (4+u+3)*(2*k+4)*(2*k+6)*(2*k+8) := by rw [hs]; ring_nf; positivity
      _ = _ := by unfold equal_gap; ring
  have hn : 0 < -(8*equal_gap (k+1) (4+u)) := by
    calc
      0 < (4+u+3)*(2*k+6)*(2*k+8)*(2*k+10) -
          (4+u-3)*(2*k+2*(4+u)+10)*(2*k+2*(4+u)+8)*(2*k+2*(4+u)+6) := by rw [hs]; ring_nf; positivity
      _ = _ := by unfold equal_gap; ring
  constructor <;> linarith
theorem midpoint_factor (i t : ℤ) :
    w0 i+w4 i t-2*w2 i t = ((t+4)^2-(2*i+t+8)-4)*(2*i+t+9)*(2*i+t+10) := by
  unfold w0 w4 w2
  ring

end PascalSpanFour
