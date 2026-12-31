/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PascalSpanFiveOther
def f513 (n t : ℤ) : ℤ :=
  -n^4*t - 15*n^4 + 10*n^3*t^2 + 90*n^3*t + 108*n^3 + 24*n^2*t^2 + 220*n^2*t + 252*n^2 + 6*n*t^4 + 110*n*t^3 + 692*n*t^2 + 1720*n*t + 1104*n + t^5 + 31*t^4 + 340*t^3 + 1628*t^2 + 3280*t + 1920

def f522 (n t : ℤ) : ℤ :=
  -n^4*t - 17*n^4 + 12*n^3*t^2 + 104*n^3*t + 100*n^3 + 2*n^2*t^3 + 78*n^2*t^2 + 536*n^2*t + 596*n^2 + 4*n*t^4 + 96*n*t^3 + 860*n*t^2 + 3160*n*t + 3344*n - t^5 - 21*t^4 - 136*t^3 - 156*t^2 + 1040*t + 1920

def w0 (i : ℤ) := (i+1)*(i+2)*(i+3)*(i+4)*(i+5)
def w2 (i t : ℤ) := (i+t+10)*(i+t+9)*(i+3)*(i+4)*(i+5)
def w3 (i t : ℤ) := (i+t+10)*(i+t+9)*(i+t+8)*(i+4)*(i+5)
def w4 (i t : ℤ) := (i+t+10)*(i+t+9)*(i+t+8)*(i+t+7)*(i+5)
def w5 (i t : ℤ) := (i+t+10)*(i+t+9)*(i+t+8)*(i+t+7)*(i+t+6)

theorem map513 (i t : ℤ) :
    f513 (2*i+t+10) t = 16*(w0 i+w5 i t-w2 i t-w4 i t) := by
  unfold f513 w0 w5 w2 w4
  ring

theorem map522 (i t : ℤ) :
    f522 (2*i+t+10) t = 16*(w0 i+w5 i t-2*w3 i t) := by
  unfold f522 w0 w5 w3
  ring

theorem head513 {n t : ℤ} (ht : 0 ≤ t) (h : f513 n t = 0) : n < 18*(t+6) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n = 18*(t+6)+j := ⟨n-18*(t+6),by omega,by ring⟩
  have hp : 0 < -f513 (18*(t+6)+j) t := by unfold f513; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact lt_irrefl _ hp

theorem head522 {n t : ℤ} (ht : 0 ≤ t) (h : f522 n t = 0) : n < 18*(t+6) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n = 18*(t+6)+j := ⟨n-18*(t+6),by omega,by ring⟩
  have hp : 0 < -f522 (18*(t+6)+j) t := by unfold f522; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact lt_irrefl _ hp

theorem lower513 {i t : ℤ} (hi : 0 ≤ i) (h : f513 (2*i+t+10) t = 0) :
    3*t ≤ 2*i+t+10 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t = i+5+j := ⟨t-i-5,by omega,by ring⟩
  have hp : 0 < f513 (2*i+(i+5+j)+10) (i+5+j) := by unfold f513; ring_nf; positivity
  exact hp.ne' h

theorem lower522 {i t : ℤ} (hi : 0 ≤ i) (h : f522 (2*i+t+10) t = 0) :
    3*t ≤ 2*i+t+10 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t = i+5+j := ⟨t-i-5,by omega,by ring⟩
  have hp : 0 < f522 (2*i+(i+5+j)+10) (i+5+j) := by unfold f522; ring_nf; positivity
  exact hp.ne' h

end PascalSpanFiveOther

#print axioms PascalSpanFiveOther.map513
#print axioms PascalSpanFiveOther.map522
