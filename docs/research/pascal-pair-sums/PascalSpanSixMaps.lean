/-
Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/lefttosolve2/open-math-agents/blob/a8e7d75a9036b491e0000bf68d5cc0a7d0df2c76/reductions/oeis-a394957.R1.H2.R2.lean#L1142-L1147
Parton69 supplied the reflected equations. The binomial transfer and positivity bounds are original additions.
Credit to @para1lel, @parton69, @PythonProgrammer77, @SubLebOw and @sunidhiashtekar.
-/
import PascalClearedResidual

namespace PascalSpanSixMaps

def f611 (n t : ℤ) : ℤ :=
  -2*n^5*t - 17*n^5 + 5*n^4*t^2 + 30*n^4*t - 50*n^4 - 10*n^3*t^2 - 260*n^3*t - 1300*n^3 + 10*n^2*t^4 + 220*n^2*t^3 + 1560*n^2*t^2 + 3440*n^2*t - 760*n^2 + 2*n*t^5 + 75*n*t^4 + 980*n*t^3 + 5380*n*t^2 + 10800*n*t + 1632*n + t^6 + 38*t^5 + 570*t^4 + 4240*t^3 + 15944*t^2 + 26592*t + 11520

def f612 (n t : ℤ) : ℤ :=
  -3*n^5*t - 31*n^5 + 13*n^4*t^2 + 105*n^4*t + 8*n^4 + 2*n^3*t^3 + 58*n^3*t^2 + 172*n^3*t - 1172*n^3 + 18*n^2*t^4 + 434*n^2*t^3 + 3596*n^2*t^2 + 11044*n^2*t + 6688*n^2 + n*t^5 + 69*n*t^4 + 1268*n*t^3 + 9332*n*t^2 + 27360*n*t + 20544*n + t^6 + 37*t^5 + 556*t^4 + 4316*t^3 + 17920*t^2 + 35904*t + 23040

def f613 (n t : ℤ) : ℤ :=
  -n^5*t - 13*n^5 + 7*n^4*t^2 + 69*n^4*t + 74*n^4 + 22*n^3*t^2 + 194*n^3*t + 4*n^3 + 8*n^2*t^4 + 182*n^2*t^3 + 1470*n^2*t^2 + 4816*n^2*t + 4264*n^2 + n*t^5 + 39*n*t^4 + 526*n*t^3 + 3116*n*t^2 + 7920*n*t + 5472*n + t^6 + 37*t^5 + 536*t^4 + 3824*t^3 + 13800*t^2 + 22752*t + 11520

def f614 (n t : ℤ) : ℤ :=
  -n^5*t - 19*n^5 + 13*n^4*t^2 + 147*n^4*t + 260*n^4 - 2*n^3*t^3 - 14*n^3*t^2 + 76*n^3*t - 20*n^3 + 18*n^2*t^4 + 390*n^2*t^3 + 2804*n^2*t^2 + 7548*n^2*t + 4720*n^2 + 3*n*t^5 + 129*n*t^4 + 1844*n*t^3 + 11060*n*t^2 + 26880*n*t + 17664*n + t^6 + 39*t^5 + 616*t^4 + 4932*t^3 + 20368*t^2 + 38784*t + 23040

def f622 (n t : ℤ) : ℤ :=
  -n^4*t - 14*n^4 + 8*n^3*t^2 + 76*n^3*t + 72*n^3 + 2*n^2*t^3 + 60*n^2*t^2 + 356*n^2*t + 56*n^2 + 8*n*t^4 + 212*n*t^3 + 1976*n*t^2 + 7248*n*t + 7392*n - t^5 - 14*t^4 + 76*t^3 + 1976*t^2 + 9312*t + 11520

def f623 (n t : ℤ) : ℤ :=
  -n^5*t - 23*n^5 + 17*n^4*t^2 + 183*n^4*t + 256*n^4 + 2*n^3*t^3 + 122*n^3*t^2 + 1080*n^3*t + 1436*n^3 + 14*n^2*t^4 + 358*n^2*t^3 + 3416*n^2*t^2 + 13796*n^2*t + 16736*n^2 - n*t^5 - 3*n*t^4 + 360*n*t^3 + 4804*n*t^2 + 21600*n*t + 28224*n + t^6 + 35*t^5 + 488*t^4 + 3484*t^3 + 13632*t^2 + 28224*t + 23040

theorem map611 (i t : ℤ) :
    f611 (2*i+t+12) t = 16*PascalClearedResidual.residual 6 i t 5 5 := by
  unfold f611 PascalClearedResidual.residual PascalClearedResidual.weight
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring

theorem head611 {n t : ℤ} (ht : 0 ≤ t) (h : f611 n t = 0) : n < 18*(t+7) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=18*(t+7)+j := ⟨n-18*(t+7),by omega,by ring⟩
  have hp : 0 < -f611 (18*(t+7)+j) t := by unfold f611; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem lower611 {i t : ℤ} (hi : 0 ≤ i) (h : f611 (2*i+t+12) t = 0) :
    3*t ≤ 2*i+t+12 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t=i+7+j := ⟨t-i-7,by omega,by ring⟩
  have hp : 0 < f611 (2*i+(i+7+j)+12) (i+7+j) := by unfold f611; ring_nf; positivity
  exact hp.ne' h

theorem map612 (i t : ℤ) :
    f612 (2*i+t+12) t = 32*PascalClearedResidual.residual 6 i t 4 5 := by
  unfold f612 PascalClearedResidual.residual PascalClearedResidual.weight
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring

theorem head612 {n t : ℤ} (ht : 0 ≤ t) (h : f612 n t = 0) : n < 18*(t+7) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=18*(t+7)+j := ⟨n-18*(t+7),by omega,by ring⟩
  have hp : 0 < -f612 (18*(t+7)+j) t := by unfold f612; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem lower612 {i t : ℤ} (hi : 0 ≤ i) (h : f612 (2*i+t+12) t = 0) :
    3*t ≤ 2*i+t+12 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t=i+7+j := ⟨t-i-7,by omega,by ring⟩
  have hp : 0 < f612 (2*i+(i+7+j)+12) (i+7+j) := by unfold f612; ring_nf; positivity
  exact hp.ne' h

theorem map613 (i t : ℤ) :
    f613 (2*i+t+12) t = 16*PascalClearedResidual.residual 6 i t 3 5 := by
  unfold f613 PascalClearedResidual.residual PascalClearedResidual.weight
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring

theorem head613 {n t : ℤ} (ht : 0 ≤ t) (h : f613 n t = 0) : n < 18*(t+7) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=18*(t+7)+j := ⟨n-18*(t+7),by omega,by ring⟩
  have hp : 0 < -f613 (18*(t+7)+j) t := by unfold f613; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem lower613 {i t : ℤ} (hi : 0 ≤ i) (h : f613 (2*i+t+12) t = 0) :
    3*t ≤ 2*i+t+12 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t=i+7+j := ⟨t-i-7,by omega,by ring⟩
  have hp : 0 < f613 (2*i+(i+7+j)+12) (i+7+j) := by unfold f613; ring_nf; positivity
  exact hp.ne' h

theorem map614 (i t : ℤ) :
    f614 (2*i+t+12) t = 32*PascalClearedResidual.residual 6 i t 2 5 := by
  unfold f614 PascalClearedResidual.residual PascalClearedResidual.weight
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring

theorem head614 {n t : ℤ} (ht : 0 ≤ t) (h : f614 n t = 0) : n < 18*(t+7) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=18*(t+7)+j := ⟨n-18*(t+7),by omega,by ring⟩
  have hp : 0 < -f614 (18*(t+7)+j) t := by unfold f614; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem lower614 {i t : ℤ} (hi : 0 ≤ i) (h : f614 (2*i+t+12) t = 0) :
    3*t ≤ 2*i+t+12 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t=i+7+j := ⟨t-i-7,by omega,by ring⟩
  have hp : 0 < f614 (2*i+(i+7+j)+12) (i+7+j) := by unfold f614; ring_nf; positivity
  exact hp.ne' h

theorem map622 (i t : ℤ) :
    (2*i+t+13)*f622 (2*i+t+12) t = 16*PascalClearedResidual.residual 6 i t 4 4 := by
  unfold f622 PascalClearedResidual.residual PascalClearedResidual.weight
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring

theorem head622 {n t : ℤ} (ht : 0 ≤ t) (h : f622 n t = 0) : n < 18*(t+7) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=18*(t+7)+j := ⟨n-18*(t+7),by omega,by ring⟩
  have hp : 0 < -f622 (18*(t+7)+j) t := by unfold f622; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem lower622 {i t : ℤ} (hi : 0 ≤ i) (h : f622 (2*i+t+12) t = 0) :
    3*t ≤ 2*i+t+12 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t=i+7+j := ⟨t-i-7,by omega,by ring⟩
  have hp : 0 < f622 (2*i+(i+7+j)+12) (i+7+j) := by unfold f622; ring_nf; positivity
  exact hp.ne' h

theorem map623 (i t : ℤ) :
    f623 (2*i+t+12) t = 32*PascalClearedResidual.residual 6 i t 3 4 := by
  unfold f623 PascalClearedResidual.residual PascalClearedResidual.weight
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring

theorem head623 {n t : ℤ} (ht : 0 ≤ t) (h : f623 n t = 0) : n < 18*(t+7) := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=18*(t+7)+j := ⟨n-18*(t+7),by omega,by ring⟩
  have hp : 0 < -f623 (18*(t+7)+j) t := by unfold f623; ring_nf; positivity
  rw [h,neg_zero] at hp
  exact (lt_irrefl _ hp)

theorem lower623 {i t : ℤ} (hi : 0 ≤ i) (h : f623 (2*i+t+12) t = 0) :
    3*t ≤ 2*i+t+12 := by
  by_contra! hbad
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t=i+7+j := ⟨t-i-7,by omega,by ring⟩
  have hp : 0 < f623 (2*i+(i+7+j)+12) (i+7+j) := by unfold f623; ring_nf; positivity
  exact hp.ne' h

end PascalSpanSixMaps

#print axioms PascalSpanSixMaps.map622
#print axioms PascalSpanSixMaps.lower623
