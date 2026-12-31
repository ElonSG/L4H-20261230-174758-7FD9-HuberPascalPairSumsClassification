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

import PascalSpanFiveOther

namespace PascalSpanFiveOther

/- Let T(n) be the formal Laurent series solving F(n,T)=0 with bounded T.
   Take the polynomial part R of A(n) F(n,t)/(t−T), annihilating every t^j/n^i
   with 1 ≤ i ≤ j. Then use the Padé approximant B/D to T to form M=D*t−B.
   After clearing denominators the exact identity is M*R − D*A*F = V.
   With z=n−3t and u=t−floor(cutoff/20), V and M−V have positive constant
   coefficients and nonnegative remaining coefficients. -/
private theorem runge_gap {M R V : ℤ} (hid : M*R = V) (h : 0 < V ∧ V < M) : False := by
  have hm := h.1.trans h.2
  have hr : 0 < R := pos_of_mul_pos_right (hid.symm ▸ h.1 : 0 < M*R) hm.le
  have : M*1 ≤ M*R := mul_le_mul_of_nonneg_left (by omega) hm.le
  omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
theorem tail513 (n t : ℤ) (hn : 10^42 ≤ n) (h3 : 3*t ≤ n) (h19 : n ≤ 19*t)
    (hf : f513 n t = 0) : False := by
  let A := 114173726090873752*n^6 + 103821194739640969251*n^5 + 32377528138474734836611*n^4 + 3980541767426438910821302*n^3
       + 156984055997717329438986502*n^2 + 396747671376082278789139783*n + 294037019025566610638534591
  let D := 154737473022059354468553790811996*n^5 + 161586370551953387718905266028608181*n^4
       + 61282176822085372217929743018611504526*n^3 + 10201983161572722228079799302760043062328*n^2
       + 705011074445443399228167344433909977337830*n + 14575764273429190257841960312908658230322691
  let M := D*t - (-2321062095330890317028306862179940*n^5 - 2267820185473064986479276769290630747*n^4
       - 788744476567673209000483065045429020130*n^3 - 116775708433777600352004803923588629913176*n^2
       - 6827193729682774387444491632122347420320874*n - 109669471219503284792338403662640737660222173)
  let R := 114173726090873752*t^4*n^6 + 103821194739640969251*t^4*n^5 + 32377528138474734836611*t^4*n^4
       + 3980541767426438910821302*t^4*n^3 + 156984055997717329438986502*t^4*n^2 + 396747671376082278789139783*t^4*n
       + 294037019025566610638534591*t^4 + 685042356545242512*t^3*n^7 + 624753948055299795538*t^3*n^6
       + 196041395062582265269698*t^3*n^5 + 24482043061336636898559940*t^3*n^4 + 1022625603759251405425568452*t^3*n^3
       + 5943024785108018372286833194*t^3*n^2 + 12755818068575034594903729706*t^3*n + 6057603974718246785180620160*t^3
       + 2283474521817475040*t^2*n^7 + 2778363962799511212316*t^2*n^6 + 1142559808733804451877448*t^2*n^5
       + 185240944946511894235337268*t^2*n^4 + 9916838128337274770781229200*t^2*n^3 + 58988920479454514006942347908*t^2*n^2
       + 115660183810910978887220996168*t^2*n + 33925270076618553329223331628*t^2 + 1141737260908737520*t*n^9
       + 1040952116822590662558*t*n^8 + 326311746159126354138918*t*n^7 + 40615134774049689584137212*t*n^6
       + 1673132031361060312363131396*t*n^5 + 8456411001635700446231703446*t*n^4 + 40374221136416893604814281166*t*n^3
       + 234277209935269451631707243200*t*n^2 + 407978485176877552868512596696*t*n + 88423716543231161428213094992*t
       - 114173726090873752*n^10 - 110671618305093394371*n^9 - 37471912985509907896791*n^8 - 5127921229293343591249518*n^7
       - 228351158156670479124186002*n^6 + 506855936318194976104685401*n^5 + 25098792114760372144095634261*n^4
       + 83389191385844049563195136744*n^3 + 272238900261757299001234705228*n^2 + 456960826021581636791077707216*n
       + 206047227968406332250507777920
  let V := 24303947976869027231587341549473198738322126090961615137628517726945280*t^4*n
       - 12319150593558861393966243264583399923329200255651673620070763661099008*t^4
       + 148239523523681254378444070852929999031053709484833715786894844848242688*t^3*n^2
       + 641925991950484214335682613892698873088001086828209501250029588258226176*t^3*n
       - 298355889858956239242185939582462984354003099898063714736000656470310912*t^3
       + 14735150350272636908833489056237341609632280736024493072576353132085248*t^2*n^3
       + 2532720174042874998606933355474796233031008190638001302671188086376693760*t^2*n^2
       + 6207114620308806987252807430451746492995318018195889369653542799022227456*t^2*n
       - 1967895964124701030611892264624194588957748240575908682079753943672881152*t^2
       + 244504167799406356484862389370402035689964431259050331093468017108451328*t*n^4
       + 794929310557207850900266978912988407241948869415375040128651825601970176*t*n^3
       + 13102596997112080236066630205713727157441179645456283566421882497526267904*t*n^2
       + 25132833249876380327757637979181661816626824769725340249297554420743667712*t*n
       - 1356792767868967922478151420849864229539480065153165473484898936271929344*t
       + 1923378960199609112845917748042242364237840392269380320440290760754462720*n^4
       + 5915057335542503897569415295156083946395733483798765031342972300404719616*n^3
       + 20370833952485332462900002431077915099410476637543745079555532919979311104*n^2
       + 35288653752492705716774893317226799794608432998484298492833458650980286464*n
       + 14368327125740902562584361766820357662785868843114520655192997403991408640
  have hid : M*R = V := by
    have h : M*R - D*A*f513 n t = V := by
      dsimp only [M, D, A, R, V, f513]
      ring
    rwa [hf, mul_zero, sub_zero] at h
  have bounds : 0 < V ∧ V < M := by
    have ht : 50000000000000000000000000000000000000000 ≤ t := by omega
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

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
theorem tail522 (n t : ℤ) (hn : 10^45 ≤ n) (h3 : 3*t ≤ n) (h19 : n ≤ 19*t)
    (hf : f522 n t = 0) : False := by
  let A := -7355279580248838775*n^6 - 11413804954185924978300*n^5 - 6434161024588645592017875*n^4
       - 1589318507581180097901016880*n^3 - 161785395307506178164769891245*n^2 - 4824786649756567026706014048660*n
       - 4068219338230809113866913917641
  let D := 547782454798458808696160063040119991681*n^5 + 825877313291414967412225590835691783920305*n^4
       + 449923370130623348509287889579499163637270466*n^3 + 106636737125510730502181022876440530221907695978*n^2
       + 10305117136901351875904708123375496940275050696797*n + 284884125095400450514164726489835773088492096374981
  let M := D*t - (-9312301731573799747834721071682039858577*n^5 - 13053905907316828590354746930734544341619385*n^4
       - 6459564001251613116437902973578025726259831922*n^3 - 1340035978393902081247050938662538760585530282826*n^2
       - 106286260586860536288520015653174549558282916500509*n - 2127892674811851118304117011939781763897485582214237)
  let R := 7355279580248838775*t^4*n^6 + 11413804954185924978300*t^4*n^5 + 6434161024588645592017875*t^4*n^4
       + 1589318507581180097901016880*t^4*n^3 + 161785395307506178164769891245*t^4*n^2 + 4824786649756567026706014048660*t^4*n
       + 4068219338230809113866913917641*t^4 - 29421118320995355100*t^3*n^7 - 45625798698422704558100*t^3*n^6
       - 25677749375293390758363300*t^3*n^5 - 6314986454120906263729881020*t^3*n^4 - 633905001224909292321133347460*t^3*n^3
       - 17590770496895358483629470359660*t^3*n^2 + 48370937761258654487638559363076*t^3*n
       + 53908413108710264454405385269564*t^3 - 14710559160497677550*t^2*n^8 - 23033557736618817442300*t^2*n^7
       - 13240366441860831801571450*t^2*n^6 - 3424393227077973634331804860*t^2*n^5 - 395342740788307138809828134630*t^2*n^4
       - 18383257143355513569920466934340*t^2*n^3 - 321316264202532972089724285459102*t^2*n^2
       - 113572467020606677888965286888068*t^2*n + 111710055300862125919505152212588*t^2 - 88263354962986065300*t*n^9
       - 137289291751762048645700*t*n^8 - 77741443146895639176939300*t*n^7 - 19391887716519190399511861260*t*n^6
       - 2027024962534327685694229546660*t*n^5 - 67566368685264070032172329460620*t*n^4
       - 396061241030758687610980485798812*t*n^3 - 1952273797484140219442092015114644*t*n^2
       - 1912772384098447779373318791003144*t*n - 532841397760814615264213701530000*t + 7355279580248838775*n^10
       + 12149332912210808855800*n^9 + 7418226800344875926128175*n^8 + 2036435528973999326115868180*n^7
       + 239340917226509679924722302145*n^6 + 8498186839645395826735471687720*n^5 - 45751404919548682675480763498579*n^4
       - 337001147988480291933312538210020*n^3 - 1808589136002671619397735599299028*n^2 - 1832351479376082840989947243114512*n
       - 567130877123584949140672763936640
  let V := -74447392808840837992298948431597602937975097638670346839181243301378970813399040*t^4*n
       - 324008011123938543751307331027589795488224742118098583913451004645538850079703040*t^4
       + 291682534331369309267693047378906178719461900569498976400295515261882483609436160*t^3*n^2
       - 3918983299797208587630890473126182181206776930034039555521559127700271491579904000*t^3*n
       - 11084331800557285293776284836977589896345877177305881016853066374446937870503772160*t^3
       + 172821963349233502092337818160163156833622931315680405843408584766450109163438080*t^2*n^3
       + 21926294661055443168014638971279354147756836828071478714953072195673523884217139200*t^2*n^2
       - 4453966496764835740054182273341156970700438770591893321580616080648499040369049600*t^2*n
       - 94890539709588020781906480435832907754771349383590773365541329893118293965399326720*t^2
       + 907545571712667848577514026335854149740788060905078897869880041027942797209108480*t*n^4
       + 18929261161002879732448624377981397709463485645137594554640603549438074218157834240*t*n^3
       + 304790579548369418836362922529306406210489425663094492141739749470077724867079045120*t*n^2
       + 480774179472941600257090772689121428360421444715877824495470966411235103916982927360*t*n
       - 90065939732888882513084838792342916774768898330445589130972372076395967907430400000*t
       + 52581743290230004240059422582653965985304459686766676986412890973471153501196124160*n^4
       + 375200373161397955080383408395973927351257525333511041300684168992044895713180712960*n^3
       + 1568074977986158511136746564971727355360479113340756614976421568125328703275679416320*n^2
       + 2635816783118330657925834796202949077644079425459641157145524986427072213260272271360*n
       + 1018430886095803832688344853259900474806452267119602888307180000713026937058950512640
  have hid : M*R = V := by
    have h : M*R - D*A*f522 n t = V := by
      dsimp only [M, D, A, R, V, f522]
      ring
    rwa [hf, mul_zero, sub_zero] at h
  have bounds : 0 < V ∧ V < M := by
    have ht : 50000000000000000000000000000000000000000000 ≤ t := by omega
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
-- Homogenize in t so the two rational endpoints can be compared entirely in ℤ.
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

private def stripCoeffs513 (n : ℤ) : StripCoeffs :=
  ⟨-15*n^4 + 108*n^3 + 252*n^2 + 1104*n + 1920,
   -n^4 + 90*n^3 + 220*n^2 + 1720*n + 3280,
   10*n^3 + 24*n^2 + 692*n + 1628,
   110*n + 340,
   6*n + 31,
   1,
   0,
   0,
   0⟩

set_option maxHeartbeats 800000 in
private theorem strip_good513 (n t : ℤ) (hn : 3000 ≤ n) (hf : f513 n t = 0) :
    stripGood (stripCoeffs513 n) n ∧ stripEval (stripCoeffs513 n) 1 t = 0 := by
  constructor
  · obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
    simp only [stripGood, stripCoeffs513]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide | positivity | (ring_nf; positivity)
  · rw [show stripEval (stripCoeffs513 n) 1 t = f513 n t by
      simp only [stripEval, stripCoeffs513, f513]
      ring]
    exact hf

set_option maxHeartbeats 3000000 in
theorem strip513a (n t : ℤ) (hn : 3000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 30000) (hf : f513 n t = 0) :
    -1008 * 10000000000000000 ≤
        n * (10000000000000000 * t - 994009558039405 * n - 56376253121373715) ∧
      n * (10000000000000000 * t - 994009558039405 * n - 56376253121373715) ≤
        -943 * 10000000000000000 := by
  let d : ℤ := 10000000000000000
  let p : ℤ := 994009558039405
  let q : ℤ := 56376253121373715
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 30000-z := by omega
  refine strip_cover d p q (-1008) (-943) (strip_good513 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs513, d, p, q]
    ring_nf
    positivity
  · apply le_trans (show 0 ≤ 32*d^5*z^9*(30000-z)*(30000+60000+z) by
      unfold d
      positivity)
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs513, d, p, q]
    ring_nf
    positivity

set_option maxHeartbeats 3000000 in
theorem strip513b (n t : ℤ) (hn : 30000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 1000000) (hf : f513 n t = 0) :
    -1008 * 1000000000000000000 ≤
        n * (1000000000000000000 * t - 99400955803940534 * n - 5637625312137371467) ∧
      n * (1000000000000000000 * t - 99400955803940534 * n - 5637625312137371467) ≤
        -1000 * 1000000000000000000 := by
  let d : ℤ := 1000000000000000000
  let p : ℤ := 99400955803940534
  let q : ℤ := 5637625312137371467
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 1000000-z := by omega
  refine strip_cover d p q (-1008) (-1000) (strip_good513 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · apply le_trans _ (neg_nonpos.mpr (show 0 ≤ 32*d^5*z^9*(1000000-z)*(1000000+600000+z) by
      unfold d
      positivity))
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs513, d, p, q]
    ring_nf
    positivity
  · simp only [stripEval, stripCoeffs513, d, p, q]
    ring_nf
    positivity

set_option maxHeartbeats 3000000 in
theorem strip513c (n t : ℤ) (hn : 1000000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 1000000000000000000000000000000000000000000) (hf : f513 n t = 0) :
    -1008 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤
        n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * t - 99400955803940533889739390145264423759489222954914311090150138122046232674107874923808926 * n - 5637625312137371467411943358523606833084713675989444500460766155529847684225542693157148628) ∧
      n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * t - 99400955803940533889739390145264423759489222954914311090150138122046232674107874923808926 * n - 5637625312137371467411943358523606833084713675989444500460766155529847684225542693157148628) ≤
        -1007 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  let d : ℤ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let p : ℤ := 99400955803940533889739390145264423759489222954914311090150138122046232674107874923808926
  let q : ℤ := 5637625312137371467411943358523606833084713675989444500460766155529847684225542693157148628
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 1000000000000000000000000000000000000000000-z := by omega
  refine strip_cover d p q (-1008) (-1007) (strip_good513 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs513, d, p, q]
    ring_nf
    positivity
  · apply le_trans (show 0 ≤ 32*d^5*z^9*(1000000000000000000000000000000000000000000-z)*(1000000000000000000000000000000000000000000+20000000+z) by
      unfold d
      positivity)
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs513, d, p, q]
    ring_nf
    positivity

private def stripCoeffs522 (n : ℤ) : StripCoeffs :=
  ⟨-17*n^4 + 100*n^3 + 596*n^2 + 3344*n + 1920,
   -n^4 + 104*n^3 + 536*n^2 + 3160*n + 1040,
   12*n^3 + 78*n^2 + 860*n - 156,
   2*n^2 + 96*n - 136,
   4*n - 21,
   -1,
   0,
   0,
   1⟩

set_option maxHeartbeats 800000 in
private theorem strip_good522 (n t : ℤ) (hn : 3000 ≤ n) (hf : f522 n t = 0) :
    stripGood (stripCoeffs522 n) n ∧ stripEval (stripCoeffs522 n) 1 t = 0 := by
  constructor
  · obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
    simp only [stripGood, stripCoeffs522]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide | ring_nf
    all_goals positivity
  · rw [show stripEval (stripCoeffs522 n) 1 t = f522 n t by
      simp only [stripEval, stripCoeffs522, f522]
      ring]
    exact hf

set_option maxHeartbeats 3000000 in
theorem strip522a (n t : ℤ) (hn : 3000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 30000) (hf : f522 n t = 0) :
    -1799 * 10000000000000000 ≤
        n * (10000000000000000 * t - 820315752059614 * n - 77542494358683279) ∧
      n * (10000000000000000 * t - 820315752059614 * n - 77542494358683279) ≤
        -1637 * 10000000000000000 := by
  let d : ℤ := 10000000000000000
  let p : ℤ := 820315752059614
  let q : ℤ := 77542494358683279
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 30000-z := by omega
  refine strip_cover d p q (-1799) (-1637) (strip_good522 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs522, d, p, q]
    ring_nf
    positivity
  · apply le_trans (show 0 ≤ 32*d^5*z^9*(30000-z)*(30000+60000+z) by
      unfold d
      positivity)
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs522, d, p, q]
    ring_nf
    positivity

set_option maxHeartbeats 3000000 in
theorem strip522b (n t : ℤ) (hn : 30000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 1000000) (hf : f522 n t = 0) :
    -1799 * 1000000000000000000 ≤
        n * (1000000000000000000 * t - 82031575205961401 * n - 7754249435868327926) ∧
      n * (1000000000000000000 * t - 82031575205961401 * n - 7754249435868327926) ≤
        -1780 * 1000000000000000000 := by
  let d : ℤ := 1000000000000000000
  let p : ℤ := 82031575205961401
  let q : ℤ := 7754249435868327926
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 1000000-z := by omega
  refine strip_cover d p q (-1799) (-1780) (strip_good522 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · apply le_trans _ (neg_nonpos.mpr (show 0 ≤ 32*d^5*z^9*(1000000-z)*(1000000+600000+z) by
      unfold d
      positivity))
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs522, d, p, q]
    ring_nf
    positivity
  · simp only [stripEval, stripCoeffs522, d, p, q]
    ring_nf
    positivity

set_option maxHeartbeats 3000000 in
theorem strip522c (n t : ℤ) (hn : 1000000 ≤ n) (ht : 1000 ≤ t)
    (h3 : 3*t ≤ n) (h19 : n ≤ 19*t) (hu : n ≤ 1000000000000000000000000000000000000000000000) (hf : f522 n t = 0) :
    -1799 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤
        n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * t - 82031575205961400767745460023877142001199522650499237654215352630445313741700970978445522510775 * n - 7754249435868327926200408491548339214814762100478982670293923993537999552254900445291676276418948) ∧
      n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * t - 82031575205961400767745460023877142001199522650499237654215352630445313741700970978445522510775 * n - 7754249435868327926200408491548339214814762100478982670293923993537999552254900445291676276418948) ≤
        -1798 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  let d : ℤ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let p : ℤ := 82031575205961400767745460023877142001199522650499237654215352630445313741700970978445522510775
  let q : ℤ := 7754249435868327926200408491548339214814762100478982670293923993537999552254900445291676276418948
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hn
  have hhi : 0 ≤ 1000000000000000000000000000000000000000000000-z := by omega
  refine strip_cover d p q (-1799) (-1798) (strip_good522 _ _ (by omega) hf)
    (by unfold d; positivity) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← sub_nonneg]
    unfold d p q
    ring_nf
    positivity
  · unfold d p q
    ring_nf
    positivity
  · apply le_trans _ (neg_nonpos.mpr (show 0 ≤ 32*d^5*z^9*(1000000000000000000000000000000000000000000000-z)*(1000000000000000000000000000000000000000000000+20000000+z) by
      unfold d
      positivity))
    rw [← sub_nonneg]
    simp only [stripEval, stripCoeffs522, d, p, q]
    ring_nf
    positivity
  · simp only [stripEval, stripCoeffs522, d, p, q]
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

private def band513a : Band := ⟨10000000000000000, 994009558039405, 56376253121373715, -1008, -943, 5⟩

set_option maxHeartbeats 3000000 in
private theorem run513a_0 : NoPoint band513a f513 3000 12896 :=
  checked 8 778249634010425835237053547209665647589890372745580553 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run513a_1 : NoPoint band513a f513 12896 (30000+1) :=
  checked 5 25256186322839817917737801134461070348 (by decide) (by decide +kernel)

theorem count513a (n t : ℤ) (hn : 3000 ≤ n) (hu : n ≤ 30000)
    (hpar : n % 2 = t % 2)
    (hb : -1008 * 10000000000000000 ≤ n * (10000000000000000*t - 994009558039405*n - 56376253121373715) ∧
      n * (10000000000000000*t - 994009558039405*n - 56376253121373715) ≤ -943 * 10000000000000000)
    (hf : f513 n t = 0) : False :=
  (joinBlocks run513a_0 run513a_1) n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf

private def band513b : Band := ⟨1000000000000000000, 99400955803940534, 5637625312137371467, -1008, -1000, 5⟩

set_option maxHeartbeats 3000000 in
private theorem run513b_0 : NoPoint band513b f513 30000 (10^6+1) :=
  checked 20 111452763442850243693029423183833896468553572821482377870482250993600119188887084013659295507110951276371637023112052369662870347371235775492819527031774221 (by decide) (by decide +kernel)

theorem count513b (n t : ℤ) (hn : 30000 ≤ n) (hu : n ≤ 10^6)
    (hpar : n % 2 = t % 2)
    (hb : -1008 * 1000000000000000000 ≤ n * (1000000000000000000*t - 99400955803940534*n - 5637625312137371467) ∧
      n * (1000000000000000000*t - 99400955803940534*n - 5637625312137371467) ≤ -1000 * 1000000000000000000)
    (hf : f513 n t = 0) : False :=
  run513b_0 n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf

private def band513c : Band := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 99400955803940533889739390145264423759489222954914311090150138122046232674107874923808926, 5637625312137371467411943358523606833084713675989444500460766155529847684225542693157148628, -1008, -1007, 5⟩

set_option maxHeartbeats 3000000 in
private theorem run513c_0 : NoPoint band513c f513 1000000 13652092024414752 :=
  checked 128 36602644683184148320720756105689405063104866406341609539838435068845270280068781301182064232041900192995258129358421042870085053738357565760436691161778969978384673019435179180201281103437620894727014888471241418225301824760631363036580509983140171328458923079299458305240975521790670080220723658416723049592659851231055754539837474915915614684661825885654309222552462063418378860090701847690143122271593422844004533180252164068435093626858961308256868468628922127512534444047643626583839669561534932741098869476949680128439445018965780106613101043371457681967878323374134492764592102960842571259003814655787430439543052987482998819796999756583866140416369949044655911897637238603164469798805552129059452365134622765537299274488072900359782447870859988389194356091230522720779643445443144227920894081165411665358227537470733244863203088814568772065872443347306052024268549884837576977651542786153181945671315150743261732022458732928960357498429089963641136524560824482024836403357517064143385060191980145124191746273670510198912364996924740979484444944636297770045460 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run513c_1 : NoPoint band513c f513 13652092024414752 3376068797600482759532389 :=
  checked 106 23947670006978472210296033554011612847713763599070419195573107137662967801144032801163984636762728708798840719140890732448743716298398801181259186469023276016440689191472195454140572337570553263292902280209731865752057155301336756083319134056643177734701521035890297075357189315360768856325995674326631129514323751567074540595835498262500440328095996014033613741249237844863998930234679373759921220883063906122541052680073930453410453728971375876968355147347917038816550404689415007424611508942016995388728648012385874592481832400725163604290156364878924642887261690202505833535999048813149584587227668777436040302610372772527304614918680978062491554212230157582307943806578567050200573059082604877625670837114075765916801514998549737422888080196326099972581572583678037077448314877629713384942509517155774344533002964736265090187781916941717574365627273393610330765557513881815724125278335839267814811547888098814832652699813145316787709914417103651207864835604533 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run513c_2 : NoPoint band513c f513 3376068797600482759532389 46090432368151428092532252477104955 :=
  checked 128 30424208185470473975518607188808559442171257578951284331669209147495947626456301543998817118622707299609808283888880286664880136393332187386442760834057641089442097926442535549167447904577859797271846291505343483230498493361628862614460490073857150540095291706540397756209182592579120164342122417847606393236606818546691989624540613832913381710178044191074511789776411431127865215763163592323241085923283950379101734002151713716559420837806900405556089942098058497562004546285587515297227504090175275416620436219543146748262011938584375887550181746244543767366716018266459441779313702491442998133531390007842629489244310288914298057948548609290589294676600692559719079912449961443924295047995519375352810319852674022028719853860359372556316149351396859865647591257335834049193209300156327973070692082899138996476052747830111325579615986865485187237615547824535154887157345448264592926883995895014776003901926516685702298907911161222326624115724344592822374301999321008686072424565301731192963416418546766915927414271130131263120030942563085715863288369951484633240712332427663901354886979644813750744231365018273735146966108344130485430733650865289429072 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run513c_3 : NoPoint band513c f513 46090432368151428092532252477104955 (10^42+1) :=
  checked 93 1261987359327067441131564758371837515113581690179706408597774236803210700522959638429262779891355229613940158248847239727490999643000108789623796820804490969485279049028267950031177032378331807458349141697029691122971396729103981119004515865839714893804474558954646713844101619824185733236999576323515499646505746677528756293262411767790212388515741845155658650089144415736469438239313017718359719747545379688748883104129233664820377955018839912105212677871013571376800695639154111405143741316611680952913918646666787763466074158218972897634927256876091106408305234108148851489384573740436785543532911342300904065336747892025694660246467637203212194109027297981503765481624244460559694045270439597288443035649810911601074447803131833394818626262576160176899635049850049112394659034223285970748046514648055691272382459104768613708145085359574130402425635763721886566510780885114128295370665970458014196217971 (by decide) (by decide +kernel)

theorem count513c (n t : ℤ) (hn : 10^6 ≤ n) (hu : n ≤ 10^42)
    (hpar : n % 2 = t % 2)
    (hb : -1008 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*t - 99400955803940533889739390145264423759489222954914311090150138122046232674107874923808926*n - 5637625312137371467411943358523606833084713675989444500460766155529847684225542693157148628) ∧
      n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*t - 99400955803940533889739390145264423759489222954914311090150138122046232674107874923808926*n - 5637625312137371467411943358523606833084713675989444500460766155529847684225542693157148628) ≤ -1007 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hf : f513 n t = 0) : False :=
  (joinBlocks run513c_0 (joinBlocks run513c_1 (joinBlocks run513c_2 run513c_3))) n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf

private def band522a : Band := ⟨10000000000000000, 820315752059614, 77542494358683279, -1799, -1637, 6⟩

set_option maxHeartbeats 3000000 in
private theorem run522a_0 : NoPoint band522a f522 3000 5556 :=
  checked 4 40234586057447109645448136713 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522a_1 : NoPoint band522a f522 5556 10292 :=
  checked 4 683367155947136831492606668810 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522a_2 : NoPoint band522a f522 10292 19065 :=
  checked 4 802210230852728677162666039306 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522a_3 : NoPoint band522a f522 19065 (30000+1) :=
  checked 3 78583240456373540254845963 (by decide) (by decide +kernel)

theorem count522a (n t : ℤ) (hn : 3000 ≤ n) (hu : n ≤ 30000)
    (hpar : n % 2 = t % 2)
    (hb : -1799 * 10000000000000000 ≤ n * (10000000000000000*t - 820315752059614*n - 77542494358683279) ∧
      n * (10000000000000000*t - 820315752059614*n - 77542494358683279) ≤ -1637 * 10000000000000000)
    (hf : f522 n t = 0) : False :=
  (joinBlocks run522a_0 (joinBlocks run522a_1 (joinBlocks run522a_2 run522a_3))) n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf

private def band522b : Band := ⟨1000000000000000000, 82031575205961401, 7754249435868327926, -1799, -1780, 6⟩

set_option maxHeartbeats 3000000 in
private theorem run522b_0 : NoPoint band522b f522 30000 (10^6+1) :=
  checked 23 7515125701348023036952263074781985297596099153238951485741393382456287566463809567801945620659649382943093522953181730852626070230742739642538905930363767820 (by decide) (by decide +kernel)

theorem count522b (n t : ℤ) (hn : 30000 ≤ n) (hu : n ≤ 10^6)
    (hpar : n % 2 = t % 2)
    (hb : -1799 * 1000000000000000000 ≤ n * (1000000000000000000*t - 82031575205961401*n - 7754249435868327926) ∧
      n * (1000000000000000000*t - 82031575205961401*n - 7754249435868327926) ≤ -1780 * 1000000000000000000)
    (hf : f522 n t = 0) : False :=
  run522b_0 n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf

private def band522c : Band := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 82031575205961400767745460023877142001199522650499237654215352630445313741700970978445522510775, 7754249435868327926200408491548339214814762100478982670293923993537999552254900445291676276418948, -1799, -1798, 6⟩

set_option maxHeartbeats 3000000 in
private theorem run522c_0 : NoPoint band522c f522 1000000 233532607801239 :=
  checked 125 21673876420511239304375557659625680851813068202140111821557718895921651939920886146576569993923540267167681155895654981942559510494084541457593183320845707633828749457123572798573761436787305691640276422792289107902700891704641856298144115941140715736397008529621465563696030678675652449559692233107364741494154787015286995872243662454342789760510725046704062745799713437119883654242474733759875334029284766363676541059870250020572930623087426645053966241402160135621321028897551211692423918428346047475071365688573130406645257355884887686894304688069315647601959536028018782909886793595117648045558896795002675723237094241537005710783285891597903382264638618907853989843323373187507846480223699847321506672770455241838031431739940218551582764202253183791901209243970105088362221576512387420314313223861183710732882959915782495955417839352206702590004765804453453239762456185665306872449034918445053844473373215167947083202973042594042471587576059854117497167588222060874514753238231569606546740983064507562015925892129740925833667110178970517567460114067162829654349852183225172935624995859 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522c_1 : NoPoint band522c f522 233532607801239 4629644019730181441239 :=
  checked 109 3974613983189427393707209280894932680680735695807921122461085119102887653139198180221636331392263549266595600595786578909469366685916522104186788410293439246012429854123346546523170157203620785554184017185944530452318351652125660903895309894633308486862295105757179323227118508684642359117802018706044718695761143077607180065431950333592970279672495265962692736947894542794353240024436281374780508816426172437828203980742650696021022632870065215974444090046412486549784664651352572925558804950516112485929758198891607651615966297016303846190201983311298774811673431457927623726422733115481932543840831153901220873798431430270215430720051470989914233510761323370397148687284855959693117708561244202236464460776816439249648778576245232309109327907120003149320091177507535514609897801445025201395596087425759749732723988802650394539716868097802984129759482132574472245929460557465890224474077212097496775973228990471324654431805828418082140474714704517845348400 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522c_2 : NoPoint band522c f522 4629644019730181441239 1716867072571374014354446055124 :=
  checked 128 167328542927454980740487637734503189682681687134269429381138125049946314908128187024955558343483939364306187452239313436007185629616761834949587485789642583415640935672351407829460892588544468210322332123190286487685382754187738887946687090720366973545833253033436010884441295644460415301997989310605309438592436032650035514084927395188049131669966537707283334081975407147215627967104617603668801364132817909738029035317920685537687381452257195328211823179276724405737193410714060284955032646046754744300951638902088533125953783624668327582385435237033861340920719240922392644064623056440135295298145196922076150072364385773843563629021223102922535589015900509900019665006170011660870747638288583274542702834156597622692770718349251818956628826757128237938312908232776142219550370713568378970752394651223159418927521174067982383206834734910912614768656132983625755762435463489610007990182632069898027122300241869942120249809404751921151780693448815931593348306302405188893103863795342772712120701260077937472659995501496228459205754990769359871445773503587129404131369185253021148010576555016491114932930954930561348779503950671204234002263094406626632724463561085138561768151908073737430528456716824169665194414503013721158728 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522c_3 : NoPoint band522c f522 1716867072571374014354446055124 400945529307123424800818250023392079448 :=
  checked 125 41937170860396500646179534252569899717660447541348594875129859840160112744951283758903152689441533091471835646039349047130354235088169055689771297395546971109909051129277889853348713267901894725813636867173537471621998607107126771620055862090447377397731144018705519303788313618326527358000037100541758588795102044562227279258131752697569154072376909397286242336032830821124879457564584443001316858374499858384669161158172032568432419521462161708291622190165027410578044917168252379593844458222512334841889374298317671351947020472238185239680630896297462140749263957373578955147655480616055447510084346943966333540076177176762235563727530347127128343030931077498672688364239986818558088995685714579714110881260495129914480887196699897753702478641980765292565168594477579356102701859993552263838895125654802507740409758759224306964653396738744451507588748473248451029393445983954124692913137645973424412208996455881094755584089986535557799914363005051157343987593263601406878772780240190701249084296921470381145496491566632543447417906738449946469667006900522030947716595237610405745809529395672198374044029696763428978704440004468213834212451 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem run522c_4 : NoPoint band522c f522 400945529307123424800818250023392079448 (10^45+1) :=
  checked 96 684807477029339250099381569557380494375227069695001237611218109343840324465992972982521686029491500185108991298564388033404397391416255254017239203663990936424569250724832306534224684243887758372828564557694475753189648350146922807220668784694812647593237892774656985263714543941554612470204969929172708823470571898802345400743061970991574443021020052385399801001969743329148475000341582902210735407775077957476776301164051093333222458489777316073108021767654903097009276002504152960554918571732461958625592399810968086628579658104068139252447483253903752163158736168125149016637045509547735858192199026800640783877885489301508896065327349020286683550029084717664234886740452580631785418003343666482316344241724147040910067737493356134059201577138816466013303569322555497280637811227126696914613256685808271105494297308543964145711958175932068728448480898393024667663379285087882345475835123994280250775200531869774573703686022464267032578469324047487 (by decide) (by decide +kernel)

theorem count522c (n t : ℤ) (hn : 10^6 ≤ n) (hu : n ≤ 10^45)
    (hpar : n % 2 = t % 2)
    (hb : -1799 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*t - 82031575205961400767745460023877142001199522650499237654215352630445313741700970978445522510775*n - 7754249435868327926200408491548339214814762100478982670293923993537999552254900445291676276418948) ∧
      n * (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*t - 82031575205961400767745460023877142001199522650499237654215352630445313741700970978445522510775*n - 7754249435868327926200408491548339214814762100478982670293923993537999552254900445291676276418948) ≤ -1798 * 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hf : f522 n t = 0) : False :=
  (joinBlocks run522c_0 (joinBlocks run522c_1 (joinBlocks run522c_2 (joinBlocks run522c_3 run522c_4)))) n t hn (Int.lt_add_one_iff.mpr hu) hpar hb hf
private theorem exclude513 (n t : ℤ) (hn : 3000 ≤ n) (ht : 1000 ≤ t) (h3 : 3*t ≤ n)
    (h19 : n ≤ 19*t) (hp : n % 2 = t % 2)
    (h : -n^4*t - 15*n^4 + 10*n^3*t^2 + 90*n^3*t + 108*n^3 + 24*n^2*t^2 + 220*n^2*t + 252*n^2 + 6*n*t^4 + 110*n*t^3 + 692*n*t^2 + 1720*n*t + 1104*n + t^5 + 31*t^4 + 340*t^3 + 1628*t^2 + 3280*t + 1920 = 0) : False := by
  have hf : f513 n t = 0 := by unfold f513; linear_combination h
  by_cases b0 : n ≤ 30000
  · have hL : 3000 ≤ n := by omega
    exact count513a n t hL b0 hp (strip513a n t hL ht h3 h19 b0 hf) hf
  by_cases b1 : n ≤ 1000000
  · have hL : 30000 ≤ n := by omega
    exact count513b n t hL b1 hp (strip513b n t hL ht h3 h19 b1 hf) hf
  by_cases b2 : n ≤ 1000000000000000000000000000000000000000000
  · have hL : 1000000 ≤ n := by omega
    exact count513c n t hL b2 hp (strip513c n t hL ht h3 h19 b2 hf) hf
  exact tail513 n t (by omega) h3 h19 hf

private theorem exclude522 (n t : ℤ) (hn : 3000 ≤ n) (ht : 1000 ≤ t) (h3 : 3*t ≤ n)
    (h19 : n ≤ 19*t) (hp : n % 2 = t % 2)
    (h : -n^4*t - 17*n^4 + 12*n^3*t^2 + 104*n^3*t + 100*n^3 + 2*n^2*t^3 + 78*n^2*t^2 + 536*n^2*t + 596*n^2 + 4*n*t^4 + 96*n*t^3 + 860*n*t^2 + 3160*n*t + 3344*n - t^5 - 21*t^4 - 136*t^3 - 156*t^2 + 1040*t + 1920 = 0) : False := by
  have hf : f522 n t = 0 := by unfold f522; linear_combination h
  by_cases b0 : n ≤ 30000
  · have hL : 3000 ≤ n := by omega
    exact count522a n t hL b0 hp (strip522a n t hL ht h3 h19 b0 hf) hf
  by_cases b1 : n ≤ 1000000
  · have hL : 30000 ≤ n := by omega
    exact count522b n t hL b1 hp (strip522b n t hL ht h3 h19 b1 hf) hf
  by_cases b2 : n ≤ 1000000000000000000000000000000000000000000000
  · have hL : 1000000 ≤ n := by omega
    exact count522c n t hL b2 hp (strip522c n t hL ht h3 h19 b2 hf) hf
  exact tail522 n t (by omega) h3 h19 hf

theorem excludeLarge513 {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 ≤ t) :
    f513 (2*i+t+10) t ≠ 0 := by
  intro hz
  have h3 := lower513 hi hz
  have hhead := head513 (show 0 ≤ t by omega) hz
  exact exclude513 (2*i+t+10) t (by omega) ht h3 (by omega) (by omega) hz

theorem excludeLarge522 {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 ≤ t) :
    f522 (2*i+t+10) t ≠ 0 := by
  intro hz
  have h3 := lower522 hi hz
  have hhead := head522 (show 0 ≤ t by omega) hz
  exact exclude522 (2*i+t+10) t (by omega) ht h3 (by omega) (by omega) hz

end PascalSpanFiveOther

#print axioms PascalSpanFiveOther.excludeLarge513
#print axioms PascalSpanFiveOther.excludeLarge522
