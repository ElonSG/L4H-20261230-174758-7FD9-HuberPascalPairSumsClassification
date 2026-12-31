/-
Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/lefttosolve2/open-math-agents/blob/36754c214f2e5bcecf0a4b2fae02a0fc2a20c70a/proofs/oeis-a394957.R1.H2.R2.H1.R1.H1.lean
Adapted from @mikkolaaks0 by extracting the third quartic case and adjusting imports.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A394957 (Felix Huber)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264524 (@neurofoo)
/-!
Each of the three quartic equations is cubic in x. We exclude all positive
integer roots on the specified u interval, without the parity or auxiliary
divisibility conditions. The data below only suggest lines and subdivisions.
Lean checks the cover, polynomial inequalities and all remaining candidates.

On each interval two rational lines trap the positive root by comparing F/x²
on these lines with the value at the root. Horner evaluation with interval
bounds proves the requisite signs. Writing w = q*x - p*u then puts w in a
short interval and fixes u mod q. The certificate includes a Bezout witness
for this last step. All arithmetic in the checker is exact.
-/

namespace OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H1

structure Params where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  l : ℤ

structure Row where
  U : ℤ
  V : ℤ
  p : ℤ
  q : ℤ
  L : ℤ
  R : ℤ
  inv : ℤ
  mul : ℤ
  H : ℕ

def A (s : Params) (u : ℤ) := s.a*u^2 - s.c*u + s.f
def B (s : Params) (u : ℤ) := u^3 - s.d*u^2 - s.g*u + s.i
def C (s : Params) (u : ℤ) := s.b*u^4 - s.e*u^3 + s.h*u^2 - s.j*u + s.l

def F (s : Params) (u x q : ℤ) :=
  -u*x^3 + A s u*x^2*q + B s u*x*q^2 + C s u*q^3

def coeff (s : Params) (p q w : ℤ) : List ℤ := [
  -p^3 + s.a*p^2*q + p*q^2 + s.b*q^3,
  -3*p^2*w + (2*s.a*p*w-s.c*p^2)*q + (w-s.d*p)*q^2 - s.e*q^3,
  -3*p*w^2 + (s.a*w^2-2*s.c*p*w+s.f*p^2)*q + (-s.d*w-s.g*p)*q^2 + s.h*q^3,
  -w^3 + (2*s.f*p*w-s.c*w^2)*q + (s.i*p-s.g*w)*q^2 - s.j*q^3,
  s.f*w^2*q + s.i*w*q^2 + s.l*q^3]

def lower (r : Row) (sg : ℤ) (cs : List ℤ) : ℤ :=
  cs.foldl (fun v c => sg*c + min (v*r.U) (v*r.V)) 0

def test (s : Params) (r : Row) : Bool :=
  (List.range (r.R-r.L-1).toNat).all fun j =>
    let w := r.L+1+(j : ℤ)
    let start := r.U + (r.inv*w-r.U) % r.q
    (List.range r.H).all fun k =>
      let u := start + r.q*(k : ℤ)
      decide (F s u (r.p*u+w) r.q ≠ 0)

def verify (s : Params) (r : Row) : Bool :=
  decide (0 < r.p ∧ 0 < r.q ∧ 0 < r.p*r.U+r.L ∧ 0 < r.p*r.U+r.R ∧
          r.p*r.inv+1 = r.q*r.mul ∧ r.V ≤ r.U + r.q*(r.H : ℤ) ∧
          0 < lower r 1 (coeff s r.p r.q r.L) ∧
          0 < lower r (-1) (coeff s r.p r.q r.R)) && test s r

def cover (s : Params) (bound lo : ℤ) : List Row → Bool
  | [] => decide (bound < lo)
  | r :: rs => decide (lo = r.U) && verify s r && cover s bound r.V rs


private lemma horner (r : Row) (sg u : ℤ) (hu : 0 ≤ u) (lo : r.U ≤ u) (hi : u < r.V)
    (cs : List ℤ) (v w : ℤ) (vw : v ≤ w) :
    cs.foldl (fun x c => sg*c + min (x*r.U) (x*r.V)) v ≤
    cs.foldl (fun x c => sg*c + x*u) w := by
  induction cs generalizing v w with
  | nil => exact vw
  | cons c cs ih =>
    simp only [List.foldl_cons]
    apply ih
    apply add_le_add_right
    apply le_trans _ (mul_le_mul_of_nonneg_right vw hu)
    rcases le_total 0 v with hv|hv
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left lo hv)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hi.le hv)

private lemma lineSign (s : Params) (r : Row) (sg u w : ℤ)
    (hu : 0 ≤ u) (lo : r.U ≤ u) (hi : u < r.V)
    (bound : 0 < lower r sg (coeff s r.p r.q w)) :
    0 < sg * F s u (r.p*u+w) r.q := by
  have b := lt_of_lt_of_le bound (horner r sg u hu lo hi (coeff s r.p r.q w) 0 0 le_rfl)
  have he : (coeff s r.p r.q w).foldl (fun x c => sg*c + x*u) 0 =
      sg * F s u (r.p*u+w) r.q := by
    simp only [coeff,List.foldl_cons,List.foldl_nil,F,A,B,C]
    ring
  exact he ▸ b

private lemma locate (s : Params) (u x q z : ℤ) (hu : 0 ≤ u) (hx : 0 < x)
    (hq : 0 < q) (hz : 0 < z) (hb : 0 ≤ B s u) (hc : 0 ≤ C s u)
    (root : F s u x 1 = 0) :
    (0 < F s u z q → z < q*x) ∧ (F s u z q < 0 → q*x < z) := by
  let k := u*x^2*z^2 + B s u*q*x*z + C s u*q*(x*q+z)
  have hk : 0 ≤ k := by unfold k; positivity
  have id : x^2 * F s u z q - q*z^2 * F s u x 1 = (q*x-z)*k := by
    unfold F k
    ring
  rw [root,mul_zero,sub_zero] at id
  constructor
  · intro h
    have pos := mul_pos (pow_pos hx 2) h
    rw [id] at pos
    by_contra! hle
    exact (not_le_of_gt pos) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hk)
  · intro h
    have neg := mul_neg_of_pos_of_neg (pow_pos hx 2) h
    rw [id] at neg
    by_contra! hle
    exact (not_le_of_gt neg) (mul_nonneg (sub_nonneg.mpr hle) hk)


private lemma search (s : Params) (r : Row) (u x : ℤ)
    (lo : r.U ≤ u) (hi : u < r.V) (hq : 0 < r.q)
    (bez : r.p*r.inv+1 = r.q*r.mul) (hV : r.V ≤ r.U + r.q*(r.H : ℤ))
    (hL : r.p*u+r.L < r.q*x) (hR : r.q*x < r.p*u+r.R)
    (check : test s r = true) (root : F s u x 1 = 0) : False := by
  let w := r.q*x-r.p*u
  have wL : r.L < w := by unfold w; omega
  have wR : w < r.R := by unfold w; omega
  have hz : r.inv*w-r.U = u-r.U + r.q*(r.inv*x-r.mul*u) := by
    unfold w
    linear_combination -u * bez
  let k := (u-r.U)/r.q
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) hq.le
  have hk' : k < (r.H : ℤ) := by
    apply Int.ediv_lt_of_lt_mul hq
    rw [mul_comm]
    omega
  let j := (w-r.L-1).toNat
  have hj : j < (r.R-r.L-1).toNat := by unfold j; omega
  have jw : r.L+1+(j : ℤ) = w := by unfold j; omega
  have spec : r.U+(r.inv*w-r.U)%r.q+r.q*(k.toNat : ℤ) = u := by
    rw [Int.toNat_of_nonneg hk, hz, Int.add_mul_emod_self_left, add_assoc]
    exact (congrArg (r.U + ·) (Int.emod_add_mul_ediv (u-r.U) r.q)).trans (by omega)
  unfold test at check
  have out := List.all_eq_true.mp check j (List.mem_range.mpr hj)
  have no := of_decide_eq_true (List.all_eq_true.mp out k.toNat
    (List.mem_range.mpr ((Int.toNat_lt hk).mpr hk')))
  change F s (r.U+(r.inv*(r.L+1+(j : ℤ))-r.U)%r.q+r.q*(k.toNat : ℤ))
    (r.p*(r.U+(r.inv*(r.L+1+(j : ℤ))-r.U)%r.q+r.q*(k.toNat : ℤ))+(r.L+1+(j : ℤ)))
    r.q ≠ 0 at no
  rw [jw, spec, show r.p*u+w = r.q*x by unfold w; omega] at no
  apply no
  calc
    _ = r.q^3 * F s u x 1 := by unfold F; ring
    _ = 0 := by rw [root,mul_zero]


private lemma cert_row (s : Params) (r : Row) (u x : ℤ)
    (hu : 0 ≤ u) (hx : 0 < x) (hb : 0 ≤ B s u) (hc : 0 ≤ C s u)
    (lo : r.U ≤ u) (hi : u < r.V) (check : verify s r = true)
    (root : F s u x 1 = 0) : False := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨hp,hq,hl,hr,bez,hV,pos,neg⟩,ht⟩ := check
  have pm := mul_le_mul_of_nonneg_left lo hp.le
  have left := lineSign s r 1 u r.L hu lo hi pos
  have right := lineSign s r (-1) u r.R hu lo hi neg
  rw [one_mul] at left
  rw [neg_one_mul,neg_pos] at right
  exact search s r u x lo hi hq bez hV
    ((locate s u x r.q _ hu hx hq (by omega : 0 < r.p*u+r.L) hb hc root).1 left)
    ((locate s u x r.q _ hu hx hq (by omega : 0 < r.p*u+r.R) hb hc root).2 right)
    ht root

private lemma sound (s : Params) (bound lo : ℤ) (rs : List Row)
    (cert : cover s bound lo rs = true) (u x : ℤ) (hl : lo ≤ u) (hu : u ≤ bound)
    (h0 : 0 ≤ u) (hx : 0 < x) (hb : 0 ≤ B s u) (hc : 0 ≤ C s u) (root : F s u x 1 = 0) :
    False := by
  induction rs generalizing lo with
  | nil =>
    simp only [cover,decide_eq_true_eq] at cert
    omega
  | cons r rs ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at cert
    rcases cert with ⟨⟨rfl,hr⟩,tail⟩
    rcases lt_or_ge u r.V with hi|hi
    · exact cert_row s r u x h0 hx hb hc hl hi hr root
    · exact ih _ tail hi

-- Case 3 checks 64 intervals and 1319 integer candidates.
private def params3 : Params := ⟨5, 3, 62, 8, 58, 144, 40, 384, 192, 1040, 960⟩
private def rows3 : List Row := [
  ⟨1000, 1400, 2399, 453, -27567, -27546, 382, 2023, 1⟩,
  ⟨1400, 1960, 3151, 595, -36219, -36201, 524, 2775, 1⟩,
  ⟨1960, 2744, 2775, 524, -31913, -31899, 453, 2399, 2⟩,
  ⟨2744, 3841, 3151, 595, -36241, -36231, 524, 2775, 2⟩,
  ⟨3841, 5377, 3151, 595, -36247, -36240, 524, 2775, 3⟩,
  ⟨5377, 7527, 3151, 595, -36252, -36246, 524, 2775, 4⟩,
  ⟨7527, 10537, 19282, 3641, -221842, -221819, 595, 3151, 1⟩,
  ⟨10537, 14751, 3151, 595, -36258, -36255, 524, 2775, 8⟩,
  ⟨14751, 20651, 35037, 6616, -403158, -403138, 595, 3151, 1⟩,
  ⟨20651, 28911, 28735, 5426, -330647, -330633, 595, 3151, 2⟩,
  ⟨28911, 40475, 35037, 6616, -403180, -403169, 595, 3151, 2⟩,
  ⟨40475, 56665, 35037, 6616, -403186, -403177, 595, 3151, 3⟩,
  ⟨56665, 79331, 143299, 27059, -1649026, -1649006, 20443, 108262, 1⟩,
  ⟨79331, 111063, 35037, 6616, -403192, -403187, 595, 3151, 5⟩,
  ⟨111063, 155488, 251561, 47502, -2894906, -2894887, 20443, 108262, 1⟩,
  ⟨155488, 217683, 394860, 74561, -4543974, -4543953, 47502, 251561, 1⟩,
  ⟨217683, 304756, 251561, 47502, -2894929, -2894918, 20443, 108262, 2⟩,
  ⟨304756, 426658, 394860, 74561, -4543997, -4543986, 47502, 251561, 2⟩,
  ⟨426658, 597321, 251561, 47502, -2894943, -2894936, 20443, 108262, 4⟩,
  ⟨597321, 836249, 1436141, 271185, -16526971, -16526951, 196624, 1041281, 1⟩,
  ⟨836249, 1170748, 394860, 74561, -4544011, -4544006, 47502, 251561, 5⟩,
  ⟨1170748, 1639047, 394860, 74561, -4544013, -4544009, 47502, 251561, 7⟩,
  ⟨1639047, 2294665, 2225861, 420307, -25615032, -25615020, 345746, 1831001, 2⟩,
  ⟨2294665, 3212531, 2225861, 420307, -25615039, -25615031, 345746, 1831001, 3⟩,
  ⟨3212531, 4497543, 2225861, 420307, -25615044, -25615038, 345746, 1831001, 4⟩,
  ⟨4497543, 6296560, 2225861, 420307, -25615048, -25615043, 345746, 1831001, 5⟩,
  ⟨6296560, 8815184, 2225861, 420307, -25615051, -25615047, 345746, 1831001, 6⟩,
  ⟨8815184, 12341257, 2225861, 420307, -25615053, -25615050, 345746, 1831001, 9⟩,
  ⟨12341257, 17277759, 2225861, 420307, -25615055, -25615052, 345746, 1831001, 12⟩,
  ⟨17277759, 24188862, 2225861, 420307, -25615056, -25615054, 345746, 1831001, 17⟩,
  ⟨24188862, 33864406, 62718968, 11843157, -721765547, -721765519, 420307, 2225861, 1⟩,
  ⟨33864406, 47410168, 93881022, 17727455, -1080376359, -1080376337, 420307, 2225861, 1⟩,
  ⟨47410168, 66374235, 93881022, 17727455, -1080376374, -1080376358, 420307, 2225861, 2⟩,
  ⟨66374235, 92923929, 189987905, 35875217, -2186367829, -2186367806, 18147762, 96106883, 1⟩,
  ⟨92923929, 130093500, 283868927, 53602672, -3266744236, -3266744211, 35875217, 189987905, 1⟩,
  ⟨130093500, 182130900, 283868927, 53602672, -3266744252, -3266744234, 35875217, 189987905, 1⟩,
  ⟨182130900, 254983260, 473856832, 89477889, -5453112128, -5453112107, 35875217, 189987905, 1⟩,
  ⟨254983260, 356976564, 283868927, 53602672, -3266744271, -3266744261, 35875217, 189987905, 2⟩,
  ⟨356976564, 499767189, 189987905, 35875217, -2186367878, -2186367872, 18147762, 96106883, 4⟩,
  ⟨499767189, 699674064, 473856832, 89477889, -5453112160, -5453112152, 35875217, 189987905, 3⟩,
  ⟨699674064, 979543689, 473856832, 89477889, -5453112166, -5453112159, 35875217, 189987905, 4⟩,
  ⟨979543689, 1371361164, 473856832, 89477889, -5453112170, -5453112165, 35875217, 189987905, 5⟩,
  ⟨1371361164, 1919905629, 473856832, 89477889, -5453112173, -5453112169, 35875217, 189987905, 7⟩,
  ⟨1919905629, 2687867880, 473856832, 89477889, -5453112175, -5453112172, 35875217, 189987905, 9⟩,
  ⟨2687867880, 3763015032, 6917864575, 1306293118, -79610314728, -79610314707, 89477889, 473856832, 1⟩,
  ⟨3763015032, 5268221044, 6917864575, 1306293118, -79610314741, -79610314726, 89477889, 473856832, 2⟩,
  ⟨5268221044, 7375509461, 14309585982, 2702064125, -164673741680, -164673741658, 1395771007, 7391721407, 1⟩,
  ⟨7375509461, 10325713245, 21701307389, 4097835132, -249737168633, -249737168609, 1395771007, 7391721407, 1⟩,
  ⟨10325713245, 14455998543, 7391721407, 1395771007, -85063426946, -85063426938, 89477889, 473856832, 3⟩,
  ⟨14455998543, 20238397960, 36010893371, 6799899257, -414410910373, -414410910353, 4097835132, 21701307389, 1⟩,
  ⟨20238397960, 28333757144, 21701307389, 4097835132, -249737168672, -249737168662, 1395771007, 7391721407, 2⟩,
  ⟨28333757144, 39667260001, 36010893371, 6799899257, -414410910397, -414410910386, 4097835132, 21701307389, 2⟩,
  ⟨39667260001, 55534164001, 36010893371, 6799899257, -414410910405, -414410910396, 4097835132, 21701307389, 3⟩,
  ⟨55534164001, 77747829601, 122342266095, 23101761896, -1407906472948, -1407906472929, 6799899257, 36010893371, 1⟩,
  ⟨77747829601, 108846961441, 194364052837, 36701560410, -2236728293786, -2236728293765, 6799899257, 36010893371, 1⟩,
  ⟨108846961441, 152385746017, 36010893371, 6799899257, -414410910418, -414410910414, 4097835132, 21701307389, 7⟩,
  ⟨152385746017, 213340044423, 194364052837, 36701560410, -2236728293810, -2236728293799, 6799899257, 36010893371, 2⟩,
  ⟨213340044423, 298676062192, 194364052837, 36701560410, -2236728293817, -2236728293809, 6799899257, 36010893371, 3⟩,
  ⟨298676062192, 418146487068, 741445317977, 140006342383, -8532502264861, -8532502264840, 36701560410, 194364052837, 1⟩,
  ⟨418146487068, 585405081895, 935809370814, 176707902793, -10769230558699, -10769230558681, 36701560410, 194364052837, 1⟩,
  ⟨585405081895, 819567114653, 741445317977, 140006342383, -8532502264882, -8532502264870, 36701560410, 194364052837, 2⟩,
  ⟨819567114653, 1147393960514, 935809370814, 176707902793, -10769230558720, -10769230558710, 36701560410, 194364052837, 2⟩,
  ⟨1147393960514, 1606351544719, 935809370814, 176707902793, -10769230558726, -10769230558719, 36701560410, 194364052837, 3⟩,
  ⟨1606351544719, 2248892162606, 935809370814, 176707902793, -10769230558731, -10769230558725, 36701560410, 194364052837, 4⟩]





set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private lemma cert3 : cover params3 1983489735168 1000 rows3 = true := by decide +kernel


private lemma signs3 (u : ℤ) (hu : 1000 ≤ u) :
    0 ≤ B params3 u ∧ 0 ≤ C params3 u := by
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℤ, 0 ≤ y ∧ u = 1000 + y := ⟨u-1000,by omega,by omega⟩
  simp only [B,C,params3]
  constructor <;> ring_nf <;> positivity

theorem checkedThirdCase {u x : ℤ} (hu : 1000 ≤ u) (hmax : u ≤ 1983489735168)
    (hx : 0 < x) (he :
      -u*x^3 + 5*u^2*x^2 + u^3*x + 3*u^4 - 62*u*x^2 - 8*u^2*x - 58*u^3
        + 144*x^2 - 40*u*x + 384*u^2 + 192*x - 1040*u + 960 = 0) : False := by
  obtain ⟨hb,hc⟩ := signs3 u hu
  refine sound _ _ _ _ cert3 u x hu hmax (by omega) hx hb hc ?_
  simp only [F,A,B,C,params3]
  linear_combination he
end OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H1
#print axioms OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H1.checkedThirdCase
