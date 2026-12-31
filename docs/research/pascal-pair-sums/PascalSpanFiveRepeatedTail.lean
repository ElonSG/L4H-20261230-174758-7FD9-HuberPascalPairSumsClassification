/-
Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/para1lel/open-math-agents/blob/226d1fd10790d6627e50be45a21137a2f9e49819/proofs/oeis-a394957.R1.H2.R2.H1.lean
Adapted by extracting the indicated span-five cases, adapting imports and proof
tactics and adding a bridge to the folded coordinates.
Credit to @para1lel, @parton69, @PythonProgrammer77, @SubLebOw and @sunidhiashtekar.
-/
import Mathlib
import PascalSpanFiveRepeatedMap

namespace ShortPascal
def f511 (n t : ℤ) : ℤ :=
  -3*n^4*t - 23*n^4 + 8*n^3*t^2 + 44*n^3*t - 44*n^3 + 2*n^2*t^3 + 30*n^2*t^2 + 16*n^2*t - 532*n^2 + 8*n*t^4 + 156*n*t^3 + 1004*n*t^2 + 2200*n*t + 464*n + t^5 + 33*t^4 + 384*t^3 + 1932*t^2 + 3920*t + 1920
private theorem runge_gap {M R V : ℤ} (hid : M*R = V) (h : 0 < V ∧ V < M) : False := by
  have hm := h.1.trans h.2
  have hr : 0 < R := pos_of_mul_pos_right (hid.symm ▸ h.1 : 0 < M*R) hm.le
  have : M*1 ≤ M*R := mul_le_mul_of_nonneg_left (by omega) hm.le
  omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
theorem tail511 (n t : ℤ) (hn : 10^38 ≤ n) (h3 : 3*t ≤ n) (h19 : n ≤ 19*t)
    (hf : f511 n t = 0) : False := by
  let A := 63869756648528073429225*n^6 + 6704022626023876348725450*n^5 + 249914526476004538940754675*n^4
       + 3921781428391737209840467380*n^3 + 22986103777441394217920419095*n^2 + 21450874320316738808316693250*n
       - 44564119516245698371644703731
  let D := 1525804742558672211950531736010606991061*n^5 + 163906755947005814930777313084983568504405*n^4
       + 6259302216785631234409743165982860999676590*n^3 + 100234067006862492947918260034743629550925550*n^2
       + 586562675087998527674162287445150855101479837*n + 496856820190987185484408072680251190157417053
  let M := D*t - (-11697836359616486958287409976081320264801*n^5 - 1211409432851232071152239941473448632872705*n^4
       - 44211480669848891945099779105382768525219190*n^3 - 668526257996035369623923598965337379284136950*n^2
       - 3628271831499778868918125500013897590397499337*n - 2684127895939037084469797769958595459627485993)
  let R := 63869756648528073429225*t^4*n^6 + 6704022626023876348725450*t^4*n^5 + 249914526476004538940754675*t^4*n^4
       + 3921781428391737209840467380*t^4*n^3 + 22986103777441394217920419095*t^4*n^2 + 21450874320316738808316693250*t^4*n
       - 44564119516245698371644703731*t^4 + 510958053188224587433800*t^3*n^7 + 55250214843287055316677300*t^3*n^6
       + 2171043888901338307128688800*t^3*n^5 + 37858848915817473904239304140*t^3*n^4 + 287176587557408562983522139720*t^3*n^3
       + 787591897697714954365070709740*t^3*n^2 + 237138740167527633515596211152*t^3*n - 1190306007445376111203571999852*t^3
       + 127739513297056146858450*t^2*n^8 + 19454382214775076982084200*t^2*n^7 + 1161737086571811502531162650*t^2*n^6
       + 34035281480783552259512676060*t^2*n^5 + 498916755236642541386608212930*t^2*n^4
       + 3305290599758800473836206634720*t^2*n^3 + 7346321787349180717655074086678*t^2*n^2
       + 353008754595819666505652135132*t^2*n - 9615009904185748697842944191172*t^2 + 510958053188224587433800*t*n^9
       + 54568937439036089200098900*t*n^8 + 2119196737085326787051310600*t*n^7 + 37305281004807546580066960140*t*n^6
       + 327675771776641446710831800800*t*n^5 + 1952170503928722527479578061340*t*n^4 + 10061263573915689765916421941672*t*n^3
       + 21008414263838684679785361023412*t*n^2 - 821519881067494714727907294936*t*n - 25379004396873222580840462606640*t
       - 191609269945584220287675*n^10 - 21219143659979448985616250*n^9 - 856967023603619600691381525*n^8
       - 15513310654811236820553648840*n^7 - 129032580361539268234575773505*n^6 - 547342680390231464103628825290*n^5
       - 1634919151917509398107497239227*n^4 + 1049989588540649350662169860284*n^3 + 12748950373631989533390505979212*n^2
       + 4607629080351185389128149440976*n - 13643465277924990350148175921280
  let V := 3550955234226173176346107739085839441113167492621485232721828260425236480*t^4*n
       + 19658107410891971043897694473324430561317200373012426537529802512084500480*t^4
       + 29533032725444974290043069369269091514240271043652543755848541675860131840*t^3*n^2
       + 252443960138414602485565178722207524781492293492580326046887138412822528000*t^3*n
       + 530306093115400828938383846105122484152225888868134892131644899486682972160*t^3
       + 16461776829245601972611513567105117125623806888579448044156531248356392960*t^2*n^3
       + 447655657796299837404162421976272914885923374191762609627790403586401894400*t^2*n^2
       + 2908171907040089234461399007805456360969025353654376746614724199482372915200*t^2*n
       + 4360670610320494717657726303262873699520116952520528357347635100522473717760*t^2
       + 33625357439473224540191777200127015013011862337327891507306562515038371840*t*n^4
       + 351234506665195218909649238902682315648063890336595889653300901382460538880*t*n^3
       + 1943372021369014460927240167090949108589216732766865333984603019495405649920*t*n^2
       + 9399976955486093093451647771630591401165845842795831177339487608901846958080*t*n
       + 11897245485232723282169163405512596810051538577521586024594541833296802611200*t
       - 16594205963331841767456565458281021925762944140205710745647030072210882560*n^4
       + 55950085223962100938376925798019015204414363209116496632146609471233720320*n^3
       - 289112587566811223566759762435096426504625557600766099292959706013098967040*n^2
       + 2863887860128233235388719770396236876507137857036494414558785222094146764800*n
       + 5891808747755553266811037769280092629769170586595477773528388663009808875520
  have hid : M*R = V := by
    have h : M*R - D*A*f511 n t = V := by
      dsimp only [M, D, A, R, V, f511]
      ring
    rwa [hf, mul_zero, sub_zero] at h
  have bounds : 0 < V ∧ V < M := by
    have ht : 5000000000000000000000000000000000000 ≤ t := by omega
    dsimp only [V, M, D]
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le h3
    obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le ht
    constructor
    · ring_nf
      positivity
    · rw [← sub_pos]
      ring_nf
      positivity
  exact runge_gap hid bounds

private structure StripCoeffs where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  a : ℤ
  e : ℤ

private def stripEval (c : StripCoeffs) (b y : ℤ) : ℤ :=
  c.c0*b^6 + c.c1*b^5*y + c.c2*b^4*y^2 + c.c3*b^3*y^3 +
    c.c4*b^2*y^4 + c.c5*b*y^5 + c.c6*y^6

-- a and e absorb any negative cubic and quintic terms on 0 ≤ t ≤ n.
private def stripGood (c : StripCoeffs) (n : ℤ) : Prop :=
  0 < -c.c0 ∧ 0 ≤ c.a ∧ 0 ≤ c.e ∧ 0 ≤ c.c2-2*n*c.a ∧ 0 ≤ c.c3+c.a ∧
    0 ≤ c.c4-2*n*c.e ∧ 0 ≤ c.c5+c.e ∧ 0 ≤ c.c6

-- The difference of the two values divided by their arguments has this sign.
set_option maxHeartbeats 1200000 in
private theorem strip_order {c : StripCoeffs} {n b u v : ℤ} (hg : stripGood c n)
    (hb : 0 < b) (hu : 0 ≤ u) (hv : v ≤ b*n)
    (hfu : 0 ≤ stripEval c b u) (hfv : stripEval c b v ≤ 0) : v ≤ u := by
  by_contra! huv
  have hv' : 0 < v := hu.trans_lt huv
  have hsum : 0 ≤ 2*(b*n)-u-v := by omega
  obtain ⟨h0, ha, he, h2, h3, h4, h5, h6⟩ := hg
  have h : 0 < stripEval c b v * u - stripEval c b u * v := by
    rw [show stripEval c b v * u - stripEval c b u * v =
      (v-u) * (-c.c0*b^6 + u*v * (
        (c.c2-2*n*c.a)*b^4 + (c.a*(2*(b*n)-u-v)+(c.c3+c.a)*(v+u))*b^3 +
        (c.c4-2*n*c.e)*b^2*(v^2+u*v+u^2) + b*(
          c.e*((2*(b*n)-u-v)*(v^2+u*v+u^2)+u*v*(u+v)) +
          (c.c5+c.e)*(v^3+v^2*u+v*u^2+u^3)) +
        c.c6*(v^4+v^3*u+v^2*u^2+v*u^3+u^4))) by unfold stripEval; ring]
    exact mul_pos (sub_pos.mpr huv) (by positivity)
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hfv hu))
    (lt_of_le_of_lt (mul_nonneg hfu hv'.le) (sub_pos.mp h))

private theorem strip_cover {c : StripCoeffs} {n t : ℤ} (d p q l u : ℤ)
    (hc : stripGood c n ∧ stripEval c 1 t = 0)
    (hd : 0 < d) (hn : 0 < n) (ht : 0 ≤ t) (htn : t ≤ n)
    (hL : n*(p*n+q)+l*d ≤ d*n*n) (hU : 0 ≤ n*(p*n+q)+u*d)
    (hfL : stripEval c (d*n) (n*(p*n+q)+l*d) ≤ 0)
    (hfU : 0 ≤ stripEval c (d*n) (n*(p*n+q)+u*d)) :
    l*d ≤ n*(d*t-p*n-q) ∧ n*(d*t-p*n-q) ≤ u*d := by
  have hb := mul_pos hd hn
  have hf : stripEval c (d*n) (d*n*t) = 0 := by
    calc
      _ = (d*n)^6 * stripEval c 1 t := by unfold stripEval; ring
      _ = 0 := by rw [hc.2, mul_zero]
  have h₁ := strip_order hc.1 hb (mul_nonneg hb.le ht) hL hf.ge hfL
  have h₂ := strip_order hc.1 hb hU (mul_le_mul_of_nonneg_left htn hb.le) hfU hf.le
  rw [show n*(d*t-p*n-q) = d*n*t - n*(p*n+q) by ring]
  constructor <;> omega

private def stripCoeffs511 (n : ℤ) : StripCoeffs :=
  ⟨-23*n^4 - 44*n^3 - 532*n^2 + 464*n + 1920,
   -3*n^4 + 44*n^3 + 16*n^2 + 2200*n + 3920,
   8*n^3 + 30*n^2 + 1004*n + 1932,
   2*n^2 + 156*n + 384,
   8*n + 33,
   1,
   0,
   0,
   0⟩

set_option maxHeartbeats 800000 in
private theorem strip_good511 (n t : ℤ) (hn : 3000 ≤ n) (hf : f511 n t = 0) :
    stripGood (stripCoeffs511 n) n ∧ stripEval (stripCoeffs511 n) 1 t = 0 := by
  constructor
  · obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
    simp only [stripGood, stripCoeffs511]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide | positivity | (ring_nf; positivity)
  · rw [show stripEval (stripCoeffs511 n) 1 t = f511 n t by
      simp only [stripEval, stripCoeffs511, f511]
      ring]
    exact hf

set_option maxHeartbeats 3000000 in
theorem strip511 (n t : ℤ) (hn : 3000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 100000000000000000000000000000000000000) (hf : f511 n t = 0) :
    -27 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤
        n * (10000000000000000000000000000000000000000000000000000000000000000000000000000000000 * t - 3168376906281945973538768163716585394856486840061373951752256733232313889540193238 * n - 2014095266635483953442895204916996213323029514996796098729813577914189495256613131) ∧
      n * (10000000000000000000000000000000000000000000000000000000000000000000000000000000000 * t - 3168376906281945973538768163716585394856486840061373951752256733232313889540193238 * n - 2014095266635483953442895204916996213323029514996796098729813577914189495256613131) ≤
        -25 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  let d : ℤ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let p : ℤ := 3168376906281945973538768163716585394856486840061373951752256733232313889540193238
  let q : ℤ := 2014095266635483953442895204916996213323029514996796098729813577914189495256613131
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 100000000000000000000000000000000000000-z := by omega
  refine strip_cover d p q (-27) (-25) (strip_good511 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · apply le_trans _ (neg_nonpos.mpr (show 0 ≤ 32*d^5*z^9*(100000000000000000000000000000000000000-z)*(100000000000000000000000000000000000000+60000+z) by
      unfold d
      positivity))
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs511, d, p, q]
    ring_nf
    positivity
  · simp only [stripEval, stripCoeffs511, d, p, q]
    ring_nf
    positivity

private structure Band where
  D : ℤ
  P : ℤ
  Q : ℤ
  L : ℤ
  U : ℤ
  k : ℤ

private def Band.contains (w : Band) (n t : ℤ) : Prop :=
  w.L * w.D ≤ n * (w.D*t - w.P*n - w.Q) ∧ n * (w.D*t - w.P*n - w.Q) ≤ w.U * w.D

-- For negative L and U, the secant to L*D/n is a lower bound and the
-- tangent to U*D/n at the midpoint is an upper bound.
private theorem linearBand {a b n R D L U : ℤ}
    (ha : 0 < a) (hl : a ≤ n) (hh : n < b)
    (hw : 0 < D ∧ L ≤ 0 ∧ U ≤ 0) (hb : L * D ≤ n * R ∧ n * R ≤ U * D) :
    L * D * (a + b - n) ≤ a*b*R ∧
    (a+b)*(a+b)*R ≤ 4*U*D*(a+b-n) := by
  have hn := ha.trans_le hl
  have hpos := hn.trans hh
  obtain ⟨hd, hL, hU⟩ := hw
  have hdl := mul_nonneg (neg_nonneg.mpr hL) hd.le
  have hdu := mul_nonneg (neg_nonneg.mpr hU) hd.le
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linear_combination a * b * hb.1 + (-L) * D *
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh.le)
  · apply le_of_mul_le_mul_left _ hn
    linear_combination (a+b) * (a+b) * hb.2 + (-U) * D * sq_nonneg (2*n - (a+b))

private theorem endpoints {a b n : ℤ} (hl : a ≤ n) (hh : n < b) (e : ℤ) :
    min (e*a) (e*b) ≤ e*n ∧ e*n ≤ max (e*a) (e*b) := by
  rcases le_total 0 e with h | h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hl h),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hh.le h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hh.le h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hl h)⟩

private def testRange (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi - lo + 1).toNat).all fun i => f (lo + i)

private theorem testRange_sound {lo hi u : ℤ} {f : ℤ → Bool}
    (h : testRange lo hi f = true) (hl : lo ≤ u) (hr : u ≤ hi) : f u = true := by
  unfold testRange at h
  have h' := List.all_eq_true.mp h (u - lo).toNat (List.mem_range.mpr (by omega))
  rwa [show lo + ↑(u - lo).toNat = u by omega] at h'

-- In coordinates (n,y) with t = n - 2*y, project onto p*n - q*y.
private def projection (w : Band) (a b p q : ℤ) (f : ℤ → Bool) : Bool :=
  let e := 2*w.D*p - (w.D-w.P)*q
  let z := a+b
  let d := a*b
  let v := z*z
  let i := d*e - q*w.L*w.D
  let j := v*e - 4*q*w.U*w.D
  let lo := -((-(min (i*a) (i*b) + q*(d*w.Q + w.L*w.D*z))) / (2*w.D*d))
  let hi := (max (j*a) (j*b) + q*(v*w.Q + 4*w.U*w.D*z)) / (2*w.D*v)
  decide (0 ≤ q) && testRange lo hi f

private theorem projection_sound {w : Band} {a b p q n y : ℤ} {f : ℤ → Bool}
    (hw : 0 < w.D ∧ w.L ≤ 0 ∧ w.U ≤ 0) (ha : 0 < a) (hl : a ≤ n) (hh : n < b)
    (hb : w.contains n (n-2*y)) (h : projection w a b p q f = true) :
    f (p*n-q*y) = true := by
  rw [projection, Bool.and_eq_true] at h
  have hq := of_decide_eq_true h.1
  have hd := hw.1
  have hpos := (ha.trans_le hl).trans hh
  have hs := linearBand ha hl hh hw hb
  let e := 2*w.D*p - (w.D-w.P)*q
  apply testRange_sound h.2
  · rw [neg_le, Int.le_ediv_iff_mul_le (by positivity)]
    linear_combination q * hs.1 + (endpoints hl hh (a*b*e - q*w.L*w.D)).1
  · rw [Int.le_ediv_iff_mul_le (by positivity)]
    linear_combination q * hs.2 + (endpoints hl hh ((a+b)*(a+b)*e - 4*q*w.U*w.D)).2

private structure Basis where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ

-- Two projections with determinant one recover n,y. Only evaluate the
-- polynomial at points remaining in the original block and strip.
private def rectangle (w : Band) (F : ℤ → ℤ → ℤ) (a b : ℤ) (M : Basis) : Bool :=
  decide (0 < a ∧ M.q*M.r - M.p*M.s = 1) &&
    projection w a b M.p M.q fun u =>
      projection w a b M.r M.s fun v =>
        let n := M.q*v - M.s*u
        let t := n - 2*(M.p*v - M.r*u)
        let z := n * (w.D*t - w.P*n - w.Q)
        decide (a ≤ n ∧ n < b ∧ w.L*w.D ≤ z ∧ z ≤ w.U*w.D → F n t ≠ 0)

private theorem rectangle_sound {w : Band} {F : ℤ → ℤ → ℤ} {a b n y : ℤ} {M : Basis}
    (hw : 0 < w.D ∧ w.L ≤ 0 ∧ w.U ≤ 0) (hl : a ≤ n) (hh : n < b)
    (hb : w.contains n (n-2*y)) (hf : F n (n-2*y) = 0)
    (h : rectangle w F a b M = true) : False := by
  rw [rectangle, Bool.and_eq_true] at h
  obtain ⟨ha, hd⟩ := of_decide_eq_true h.1
  have hr := projection_sound hw ha hl hh hb h.2
  have hne := of_decide_eq_true (projection_sound hw ha hl hh hb hr)
  have en : M.q*(M.r*n-M.s*y) - M.s*(M.p*n-M.q*y) = n := by linear_combination n * hd
  have ey : M.p*(M.r*n-M.s*y) - M.r*(M.p*n-M.q*y) = y := by linear_combination y * hd
  simp only [en, ey] at hne
  exact hne ⟨hl, hh, hb⟩ hf

-- Each certificate encodes successive changes of basis. The low nine bits
-- give the bit width of the four signed entries, with sign in the low bit.
private def signedEntry (z : ℕ) : ℤ := if z % 2 = 0 then ↑(z/2) else -↑(z/2)-1

private def move (M : Basis) (code m : ℕ) : Basis :=
  let i := signedEntry (code % m)
  let j := signedEntry (code / m % m)
  let k := signedEntry (code / (m*m) % m)
  let l := signedEntry (code / (m*m*m) % m)
  ⟨i*M.p+j*M.r, i*M.q+j*M.s, k*M.p+l*M.r, k*M.q+l*M.s⟩

private def sweep (w : Band) (F : ℤ → ℤ → ℤ) (top a : ℤ) (M : Basis) (code : ℕ) : ℕ → Bool
  | 0 => decide (top ≤ a)
  | steps + 1 =>
    let m := 2 ^ (code % 512)
    let N := move M (code / 512) m
    let b := a + a/w.k
    rectangle w F a b N && sweep w F top b N (code / (512*m*m*m*m)) steps

private def NoPoint (w : Band) (F : ℤ → ℤ → ℤ) (a top : ℤ) : Prop :=
  ∀ n t : ℤ, a ≤ n → n < top → n % 2 = t % 2 → w.contains n t → F n t = 0 → False

private theorem checked {w : Band} {F : ℤ → ℤ → ℤ} {a top : ℤ} (steps code : ℕ)
    (hw : 0 < w.D ∧ w.L ≤ 0 ∧ w.U ≤ 0)
    (hc : sweep w F top a ⟨0,1,1,0⟩ code steps = true) : NoPoint w F a top := by
  intro n t hn ht hpar hb hf
  obtain ⟨y, rfl⟩ : ∃ y : ℤ, t = n - 2*y := ⟨(n-t)/2, by omega⟩
  generalize hm : (⟨0,1,1,0⟩ : Basis) = M at hc
  clear hm
  induction steps generalizing a code M with
  | zero => exact (not_lt_of_ge ((of_decide_eq_true hc).trans hn)) ht
  | succ steps ih =>
    rw [sweep, Bool.and_eq_true] at hc
    rcases lt_or_ge n (a+a/w.k) with hh | hh
    · exact rectangle_sound hw hn hh hb hf hc.1
    · exact ih _ hh _ hc.2

private theorem joinBlocks {w : Band} {F : ℤ → ℤ → ℤ} {a b c : ℤ}
    (h₁ : NoPoint w F a b) (h₂ : NoPoint w F b c) : NoPoint w F a c := by
  intro n t hn ht
  rcases lt_or_ge n b with h | h
  · exact h₁ n t hn h
  · exact h₂ n t h ht

private def band511 : Band := ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3168376906281945973538768163716585394856486840061373951752256733232313889540193238, 2014095266635483953442895204916996213323029514996796098729813577914189495256613131, -27, -25, 2⟩

set_option maxHeartbeats 3000000 in
private theorem run511_0 : NoPoint band511 f511 3000 542046101312197020921 :=
  checked 98 2290628739076800685267355594618988815587219650352073127870140711212675836916288806210994590129831892330422330753294315017394840752106500632326965007726191315488164955971040703125059079741461040238829280014874090268995885216236458530618337085077137034375816676556367371886568664393258012149441947363213800953632051300249279952392852970120781281531776236782138844266774942048477150290710222069596112248966130159183051583694950903764238538616677953141250744776958475986186327353745496539339087868581520306723533157486212779347821603700327563258841102177052938364026271776085717188960418476039696960974483577664537758311865924034341983183040302161450687203598418835550244148236 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run511_1 : NoPoint band511 f511 542046101312197020921 19636458875436302772607935367632562 :=
  checked 77 35155042012206900555810379300137055220475832707547416844654992611512211701305066036781328763331429199222146883263370315847519507418201484319900953415214926488955656518254406797825564530141854143762870684039935187254755026210251011001401716789768384427285354105278067591651015453759462340016059636743331679410734113228097880290531298861534840457569451593285481933935148984091011542263695443006915174548899438456671450560266863465605180562381332052510081054241710475265074512691872568213619611823685675506178960033344826760694841322483408962914293334929028122824134797946720648539508004285495084973094789639113797 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run511_2 : NoPoint band511 f511 19636458875436302772607935367632562 (10^38+1) :=
  checked 22 153639980178313030944607373345574811374730585537757818070446387603170286583466585354584182723051621503806968419389241406069355526864730629365819996382453904056532338552670940000911029489527899096193084206862460905294521866021277674297326388786750435591785964608449096493369147927946354 (by decide) (by decide +kernel)

theorem count511 (n t : ℤ) (hn : 3000 ≤ n) (hu : n ≤ 10^38)
    (hpar : n % 2 = t % 2)
    (hb : -27 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ n * (10000000000000000000000000000000000000000000000000000000000000000000000000000000000*t - 3168376906281945973538768163716585394856486840061373951752256733232313889540193238*n - 2014095266635483953442895204916996213323029514996796098729813577914189495256613131) ∧
      n * (10000000000000000000000000000000000000000000000000000000000000000000000000000000000*t - 3168376906281945973538768163716585394856486840061373951752256733232313889540193238*n - 2014095266635483953442895204916996213323029514996796098729813577914189495256613131) ≤ -25 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hf : f511 n t = 0) : False :=
  (joinBlocks run511_0 (joinBlocks run511_1 run511_2)) n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf

private def band512a : Band := ⟨10000000000000000, 1888289520324991, 15079319513270105, -142, -139, 3⟩
private theorem exclude511 (n t : ℤ) (hn : 3000 ≤ n) (ht : 1000 ≤ t) (h3 : 3*t ≤ n)
    (h19 : n ≤ 19*t) (hp : n % 2 = t % 2)
    (h : -3*n^4*t - 23*n^4 + 8*n^3*t^2 + 44*n^3*t - 44*n^3 + 2*n^2*t^3 + 30*n^2*t^2 + 16*n^2*t - 532*n^2 + 8*n*t^4 + 156*n*t^3 + 1004*n*t^2 + 2200*n*t + 464*n + t^5 + 33*t^4 + 384*t^3 + 1932*t^2 + 3920*t + 1920 = 0) : False := by
  have hf : f511 n t = 0 := by unfold f511; linear_combination h
  by_cases b0 : n ≤ 100000000000000000000000000000000000000
  · have hL : 3000 ≤ n := by omega
    exact count511 n t hL b0 hp (strip511 n t hL ht h3 h19 b0 hf) hf
  exact tail511 n t (by omega) h3 h19 hf

end ShortPascal

namespace PascalSpanFiveRepeatedMap

theorem excludeLargeOffset {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 ≤ t) :
    cleared i t ≠ 0 := by
  intro hz
  let n := 2*i+t+10
  have h3 : 3*t ≤ n := lower_region hi (by omega) hz
  have hbound : n < 18*(t+6) := by
    apply head_region (show 0 ≤ t by omega)
    dsimp [n]
    rw [source_polynomial_identity,hz,mul_zero]
  have hzero : ShortPascal.f511 n t = 0 := by
    change residual511 (2*i+t+10) t = 0
    rw [source_polynomial_identity,hz,mul_zero]
  have hp : n % 2 = t % 2 := by dsimp [n]; omega
  exact ShortPascal.exclude511 n t (by omega) ht h3 (by omega) hp hzero

end PascalSpanFiveRepeatedMap

#print axioms PascalSpanFiveRepeatedMap.excludeLargeOffset
