import PascalCollisionAsymptotic
import Mathlib.Data.Nat.Squarefree

namespace PascalSpanThreeDescent

/-- Huber's quadratic discriminant after translating the offset by two. -/
def cubic (t : ℕ) : ℕ := 5*t^3+36*t^2+80*t+48

theorem discriminant_identity (i t : ℤ)
    (h : (t+6)*i^2 + (-t^2+6*t+36)*i -t^3-6*t^2+7*t+54 = 0) :
    (2*(t+6)*i - t^2+6*t+36)^2 = t*(5*t^3+36*t^2+80*t+48) := by
  linear_combination 4*(t+6)*h

theorem twist_factorization {t y : ℕ} (ht : 0 < t)
    (he : y^2 = t*cubic t) :
    ∃ s u z : ℕ, (s=1 ∨ s=2 ∨ s=3 ∨ s=6) ∧
      t = s*u^2 ∧ cubic t = s*z^2 ∧ y = s*u*z := by
  obtain ⟨s,u,hs,hu,hts,hsq⟩ := Nat.sq_mul_squarefree_of_pos ht
  have htu : t = s*u^2 := hts.symm.trans (mul_comm _ _)
  have hus : u^2 ∣ y^2 := by
    rw [he, ← hts]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hus
  have hew : w^2 = s*cubic t := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hu 2)
    rw [← mul_pow, ← hw, he, ← mul_assoc, hts]
  have hsw : s ∣ w := (hsq.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    (by rw [hew]; exact dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := hsw
  have hf : cubic t = s*z^2 := by
    apply Nat.eq_of_mul_eq_mul_left hs
    rw [← hew, hz]
    ring
  have hst : s ∣ t := ⟨u^2,htu⟩
  have h48 : s ∣ 48 := by
    have hdiv : s ∣ cubic t := ⟨z^2, hf⟩
    have hsum : cubic t = t*(5*t^2+36*t+80)+48 := by unfold cubic; ring
    rw [hsum] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hst _)).mp hdiv
  have hc : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 6 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 48) h48
    have hnot4 : ¬ 4 ∣ s :=
      (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two
    have hm : s ∈ (Finset.Icc 0 48).filter (fun k : ℕ => k ∣ 48 ∧ ¬ 4 ∣ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le s, hle⟩, h48, hnot4⟩
    have he : (Finset.Icc 0 48).filter (fun k : ℕ => k ∣ 48 ∧ ¬ 4 ∣ k) =
        ({1, 2, 3, 6} : Finset ℕ) := by decide
    rw [he] at hm
    simpa using hm
  refine ⟨s,u,z,hc,htu,hf,?_⟩
  rw [hw, hz]
  ring

theorem short_weierstrass {t s z : ℤ}
    (hf : 5*t^3+36*t^2+80*t+48=s*z^2) :
    (5*s^2*z)^2 = (5*s*t+12*s)^3 - 32*s^2*(5*s*t+12*s) - 144*s^3 := by
  linear_combination -25*s^3*hf

theorem cleared_collision_identity (i t : ℤ) :
    (i+1)*(i+2)*(i+3)+(i+t+3)*(i+t+4)*(i+t+5)
      -2*(i+3)*(i+t+4)*(i+t+5) =
    -((t+6)*i^2 + (-t^2+6*t+36)*i -t^3-6*t^2+7*t+54) := by
  ring

theorem model_one {t z : ℚ} (h : 5*t^3+36*t^2+80*t+48=z^2) :
    (5*z)^2 = (5*t+12)^3 - 32*(5*t+12) - 144 := by
  linear_combination -25*h

theorem model_two {t z : ℚ} (h : 5*t^3+36*t^2+80*t+48=2*z^2) :
    (5*z/2)^2 = ((5*t+12)/2)^3 - 8*((5*t+12)/2) - 18 := by
  linear_combination -(25/8)*h

theorem model_three {t z : ℚ} (h : 5*t^3+36*t^2+80*t+48=3*z^2) :
    ((45*z-4)/8)^2 + (45*z-4)/8 =
      (3*(5*t+12)/4)^3 - 18*(3*(5*t+12)/4)-61 := by
  linear_combination -(675/64)*h

theorem model_six {t z : ℚ} (h : 5*t^3+36*t^2+80*t+48=6*z^2) :
    (45*z/2)^2 = (3*(5*t+12)/2)^3-72*(3*(5*t+12)/2)-486 := by
  linear_combination -(675/8)*h

theorem candidate_starts {i t : ℕ} (ht : t=1 ∨ t=2 ∨ t=6 ∨ t=75)
    (h : ((t : ℤ)+6)*(i : ℤ)^2 + (-(t : ℤ)^2+6*(t : ℤ)+36)*(i : ℤ)
      -(t : ℤ)^3-6*(t : ℤ)^2+7*(t : ℤ)+54 = 0) :
    t=6 ∧ i=4 := by
  rcases ht with rfl|rfl|rfl|rfl <;> push_cast at h <;> norm_num at h
  · nlinarith [Int.natCast_nonneg i, sq_nonneg (i : ℤ)]
  · nlinarith [Int.natCast_nonneg i, sq_nonneg (i : ℤ)]
  · have hfactor : ((i : ℤ)-4)*((i : ℤ)+7) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with he|he
    · exact ⟨rfl,by omega⟩
    · omega
  · have hilo : (i : ℤ) ≤ 113 ∨ 114 ≤ (i : ℤ) := by omega
    rcases hilo with hlo|hhi
    · have hmul := mul_nonneg
        (show 0 ≤ 113 - (i : ℤ) by omega)
        (show 0 ≤ 81*(i : ℤ)+4014 by positivity)
      nlinarith
    · have hmul := mul_nonneg
        (show 0 ≤ (i : ℤ)-114 by omega)
        (show 0 ≤ 81*(i : ℤ)+4095 by positivity)
      nlinarith

end PascalSpanThreeDescent
