/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanFourForms
import PascalSpanFourCutoffs
import PascalSpanFourStrips
import Mathlib.Tactic.LinearCombination

namespace PascalSpanFour

theorem head411 {n t : ℤ} (ht : 0 ≤ t) (h : f411 n t = 0) : n < 18*(t+6) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n = 18*(t+6)+j := ⟨n-18*(t+6),by omega,by ring⟩
  have hp : 0 < -f411 (18*(t+6)+j) t := by unfold f411; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem head412 {n t : ℤ} (ht : 0 ≤ t) (h : f412 n t = 0) : n < 18*(t+6) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n = 18*(t+6)+j := ⟨n-18*(t+6),by omega,by ring⟩
  have hp : 0 < -f412 (18*(t+6)+j) t := by unfold f412; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem no_large411 {n t : ℤ} (hn : 0 < n) (ht : 1000 ≤ t) : f411 n t ≠ 0 := by
  intro hz
  let u := t+7
  have hs : 1000 ≤ u := by dsimp [u]; omega
  have hu : n ≤ 18*u := by have := head411 (by omega) hz; dsimp [u]; omega
  have h :
      -u*n^3 + 3*u^2*n^2 + u^3*n+u^4-27*u*n^2-6*u^2*n-11*u^3+
        36*n^2-15*u*n+35*u^2+48*n-37*u+12 = 0 := by
    dsimp [u]
    unfold f411 at hz
    linear_combination hz
  exact PascalSpanFourStrips.firstCase hs (PascalSpanFourTail.cert1 n u hn.le hs hu h).1 hn h

theorem no_large412 {n t : ℤ} (hn : 0 < n) (ht : 1000 ≤ t) : f412 n t ≠ 0 := by
  intro hz
  let u := t+11
  have hs : 1000 ≤ u := by dsimp [u]; omega
  have hu : n ≤ 18*u := by have := head412 (by omega) hz; dsimp [u]; omega
  have h :
      -u*n^3 + 7*u^2*n^2 + u^3*n+u^4-107*u*n^2-6*u^2*n-27*u^3+
        360*n^2-87*u*n+271*u^2+480*n-1213*u+2040 = 0 := by
    dsimp [u]
    unfold f412 at hz
    linear_combination hz
  exact PascalSpanFourStrips.secondCase hs (PascalSpanFourTail.cert2 n u hn.le hs hu h).1 hn h

end PascalSpanFour

#print axioms PascalSpanFour.no_large411
#print axioms PascalSpanFour.no_large412
