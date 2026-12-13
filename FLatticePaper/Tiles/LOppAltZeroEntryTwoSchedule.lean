import FLatticePaper.Tiles.LOppAltZeroEntryTwoRotation
import FLatticePaper.Tiles.LOppAltZeroOddBandProjection

/-! # Scheduled register reads at the direct anchor

The direct anchor uses different alternate decomposition entries according
to the final digit. Its plain-copy support follows from the parent bands. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoSchedule

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights CorrectedCellsBands
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoDirect

/-- The horizontal gap from the odd transverse vector to the even
transverse vector dominates the parity allowance. -/
theorem plain_horizontal_gap (n d k l : ℤ)
    (hn : 0 ≤ n) (hnd : n ≤ k) (hdl : d + 1 ≤ l) (hkl : k ≤ l) :
    l + k ≤ CorrectedCellsBands.cross ((l, k) : Site)
      (((k - l, k + l) : Site) - (n - d, n + d)) := by
  have h1 : 0 ≤ (l + k) * (l - d - 1) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (l - k) * (k - n) := mul_nonneg (by omega) (by omega)
  simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
  nlinarith only [h1, h2]

/-- The odd transverse period and its translate by the even first period
satisfy all four tests for the even register band. -/
theorem plain_even_register_band (n d k l : ℤ)
    (hn : 0 < n) (hnd : n < d) (hk : 0 < k) (hkl : k < l)
    (hnk : n ≤ k) (hdl : d + 1 ≤ l)
    (hdet : n * l - k * d = 1) (hpar : (k + l) % 2 = 0) :
    let U : Site := (l, k)
    let V : Site := (k - l, k + l)
    let Y : Site := (n - d, n + d)
    Band U V 0 0 Y ∧ Band U V 0 0 (U + Y) := by
  let U : Site := (l, k)
  let V : Site := (k - l, k + l)
  let Y : Site := (n - d, n + d)
  have hoY : oddSite Y = false := by
    unfold oddSite
    simp only [decide_eq_false_iff_not, Y]
    omega
  have hU : EvenSite U := by
    change (l + k) % 2 = 0
    omega
  have hgap := plain_horizontal_gap n d k l (by omega) hnk hdl (by omega)
  change l + k ≤ cross U (V - Y) at hgap
  have hdiff : cross U (V - Y) = cross U V - cross U Y := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hdiff] at hgap
  have h1 : 0 ≤ (l - k) * n := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (l + k) * d := mul_nonneg (by omega) (by omega)
  have hUY : 0 ≤ cross U Y := by
    dsimp [U, Y, cross]
    nlinarith only [h1, h2]
  have hUV : 0 ≤ cross U V := by linarith only [hgap, hUY, hk, hkl]
  have hYV : cross Y V = 2 := by
    dsimp [Y, V, cross]
    nlinarith only [hdet]
  have htransLo : (0 : ℤ) ≤ 2 := by decide
  have htransHi : 2 ≤ cross U V + 2 * k := by omega
  have hY : Band U V 0 0 Y := by
    simp only [Band, Nat.cast_zero, zero_mul, add_zero, hoY, hYV]
    by_cases hp : 3 * k ≤ l
    · have ha : allowances U V false =
          (k - l, cross U V - 2 * k, 0, cross U V + 2 * k) := by
        simp [allowances, probe, U, V, cross, mulI, hp]; (repeat' constructor) <;> ring
      rw [ha]
      exact ⟨by linarith only [hkl, hUY], by linarith only [hgap, hkl],
        htransLo, htransHi⟩
    · have ha : allowances U V false =
          (-2 * k, cross U V - l + k, 0, cross U V + 2 * k) := by
        simp [allowances, probe, U, V, cross, mulI, hp]; (repeat' constructor) <;> ring
      rw [ha]
      exact ⟨by linarith only [hk, hUY], by linarith only [hgap, hk],
        htransLo, htransHi⟩
  have hcost : (allowances U V false).2.2.2 - cross U V = 2 * k := by
    simpa [V, LOppAltZeroOddBandProjection.transverseCost] using
      LOppAltZeroOddBandProjection.transverse_upper_first_cost U k l false
  change Band U V 0 0 Y ∧ Band U V 0 0 (U + Y)
  refine ⟨hY, ?_⟩
  have htranslate := (LOppAltZeroFirstPeriodBands.band_add_first_iff U V Y hU hUV hY).2
    (by rw [hoY, hcost, hYV]; omega)
  simpa only [add_comm] using htranslate

/-- After a final one or three, the even parent dominates the odd
parent in numerator and strictly in denominator. -/
theorem plain_parent_order (v : Word)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three) :
    (parentsAt v).odd.num ≤ (parentsAt v).even.num ∧
      (parentsAt v).odd.den + 1 ≤ (parentsAt v).even.den := by
  have hb := SiteScope.parents_bounds v.dropLast
  rcases hlast with h | h
  · have hv := JointRot.eq_dropLast_append h
    rw [hv]
    simp only [parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
    omega
  · have hv := JointRot.eq_dropLast_append h
    rw [hv]
    simp only [parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
    omega

/-- For a final one or three, the actual even register contains the odd
transverse vector and its even first-period translate. -/
theorem plain_even_register_support (v q : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    vP2 v ∈ evenTile q ∧ vQ1 v + vP2 v ∈ evenTile q := by
  let p := (parentsAt v).odd
  let e := (parentsAt v).even
  have hproper := SiteScope.proper_of_not_base v hv
  have horder := plain_parent_order v hlast
  have hdet : p.num * e.den - e.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, e]
    nlinarith only [h]
  have hpar : (e.num + e.den) % 2 = 0 := (parentsAt_valid v).even_parity
  have hb := plain_even_register_band p.num p.den e.num e.den
    hproper.1 hproper.2.1 hproper.2.2.1 hproper.2.2.2 horder.1 horder.2 hdet hpar
  have heq : fracEven q = e := (JointRot.parents_of_regs v).2 q hq
  have haxis : texV1Even (fracEven q) = vQ1 v := by rw [heq]; rfl
  have htrans : texV2 (fracEven q) = vQ2 v := by rw [heq]; rfl
  constructor
  · apply (CorrectedCellsBands.even_band q _).2
    change Band (texV1Even (fracEven q)) (texV2 (fracEven q)) 0 0 (vP2 v)
    rw [haxis, htrans]
    simpa [p, e, vP2, vQ1, vQ2, texV1Even, texV2] using hb.1
  · apply (CorrectedCellsBands.even_band q _).2
    change Band (texV1Even (fracEven q)) (texV2 (fracEven q)) 0 0 (vQ1 v + vP2 v)
    rw [haxis, htrans]
    simpa [p, e, vP2, vQ1, vQ2, texV1Even, texV2] using hb.2

/-- The two supported even-register points have the same ordinary value. -/
theorem plain_even_register_values (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    vP2 v ∈ (f q).tEven.dom ∧ vQ1 v + vP2 v ∈ (f q).tEven.dom ∧
      (f q).tEven.val (vQ1 v + vP2 v) = (f q).tEven.val (vP2 v) := by
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hgood : GoodBelow D f (((q ++ [Digit.one]) ++ [Digit.three]).length) := by
    intro x hx
    apply hg x
    simp only [List.length_append, List.length_cons, List.length_nil] at hx ⊢
    omega
  have hqlevel : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlevel).1
  have hsites := plain_even_register_support v q hv hp hlast hq
  have hY : vP2 v ∈ (f q).tEven.dom := by rw [hdom]; exact hsites.1
  have hUY : vQ1 v + vP2 v ∈ (f q).tEven.dom := by rw [hdom]; exact hsites.2
  have heq : fracEven q = (parentsAt v).even := (JointRot.parents_of_regs v).2 q hq
  have haxis : vQ1 (q ++ [Digit.one]) = vQ1 v := by
    rw [(LOppAltZeroUnshiftedHead.exit_even_axes q).1, heq]
    rfl
  have hx : vP2 v + vQ1 (q ++ [Digit.one]) ∈ (f q).tEven.dom := by
    rw [haxis, add_comm]
    exact hUY
  have hval := LOppAltZeroRowOddContact.even_register_first_period D hS hA f q hgood
    (vP2 v) hY hx
  rw [haxis, add_comm] at hval
  exact ⟨hY, hUY, hval⟩

/-- At a final one or three, the two direct anchor sites are in the
actual plain even-register entry of the alternate odd decomposition. -/
theorem plain_alternate_entry (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    let E := stdPiece (f q).tEven (vP1 v) 0
    (aOP D f v)[4]? = some E ∧
      vP2 v + vP1 v ∈ E.placed ∧
      vP2 v + vQ1 v + vP1 v ∈ E.placed ∧
      ∃ b : ℤ, ∀ x ∈ E.placed, (f v).aOdd.val x = pieceVal E x + b := by
  let E := stdPiece (f q).tEven (vP1 v) 0
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hb : below f v q = f q := JointRot.below_of_lt f v q hqlt
  have he : (aOP D f v)[4]? = some E := by
    simp [aOP, tileAltOddPieces, E, hq, regOdo, hb, hp,
      altOff, altAff, altP0Coeff, coeffOff, coeffAffine]
    rfl
  have hs := plain_even_register_values D hS hA f v q hv hg hp hlast hq
  have hzero : vP2 v + vP1 v ∈ E.placed := by
    rw [JointRot.mem_placed]
    change vP2 v + vP1 v - vP1 v ∈ (f q).tEven.dom
    simpa only [add_sub_cancel_right] using hs.1
  have hone : vP2 v + vQ1 v + vP1 v ∈ E.placed := by
    rw [JointRot.mem_placed]
    change vP2 v + vQ1 v + vP1 v - vP1 v ∈ (f q).tEven.dom
    rw [add_sub_cancel_right]
    simpa only [add_comm] using hs.2.1
  have hR : RespectsPieces (f v).aOdd (aOP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.2.1
  obtain ⟨b, hb'⟩ := hR.2 E (List.mem_of_getElem? he)
  refine ⟨he, hzero, hone, b, ?_⟩
  intro x hx
  have h := hb' x hx (by simp [E, stdPiece])
  simpa only [pieceVal] using h

/-- In the plain-copy case the alternate readings at the two supported
points are equal, using the actual even-register first period. -/
theorem plain_alternate_anchor_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    (f v).aOdd.val (vP2 v + vQ1 v + vP1 v) =
      (f v).aOdd.val (vP2 v + vP1 v) := by
  obtain ⟨_, hzero, hone, _, hb⟩ :=
    plain_alternate_entry D hS hA f v q hv hg hp hlast hq
  have hzeroVal := hb (vP2 v + vP1 v) hzero
  have honeVal := hb (vP2 v + vQ1 v + vP1 v) hone
  have hperiod := (plain_even_register_values D hS hA f v q hv hg hp hlast hq).2.2
  simp only [pieceVal, stdPiece, add_sub_cancel_right, dotS, Prod.fst_zero,
    Prod.snd_zero, zero_mul, add_zero] at hzeroVal honeVal
  have hadd : (f q).tEven.val (vP2 v + vQ1 v) = (f q).tEven.val (vP2 v) := by
    rw [add_comm, hperiod]
  rw [hadd] at honeVal
  exact honeVal.trans hzeroVal.symm

/-- The actual head anchor and the plain-copy site have the same
alternate value, with the physical affine change displayed. -/
theorem plain_head_anchor_transfer (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let R := physicalEntryTwo f v
    let z := H.off + (vP2 v + vP1 v)
    R.off ∈ H.placed ∧ z ∈ H.placed ∧
      pieceVal H R.off - pieceVal H z = dotS H.aff (R.off - z) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let R := physicalEntryTwo f v
  let z := H.off + (vP2 v + vP1 v)
  let E := stdPiece (f q).tEven (vP1 v) 0
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  obtain ⟨he, hzero, hone, _, _⟩ :=
    plain_alternate_entry D hS hA f v q hv hg hp hlast hq
  have hR : RespectsPieces (f v).aOdd (aOP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.2.1
  have hzeroDom : vP2 v + vP1 v ∈ (f v).aOdd.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨E, List.mem_of_getElem? he, hzero⟩
  have honeDom : vP2 v + vQ1 v + vP1 v ∈ (f v).aOdd.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨E, List.mem_of_getElem? he, hone⟩
  have haxes := AltParentSharedSites.axes_at v true
  have hW : vQ1 u = vP1 v + vQ1 v := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1
  have hframe := LOppAltZeroEntryTwoUnshifted.unshifted_frame v
  simp only [hp, if_true] at hframe
  have hanchor : R.off - H.off = vP2 v + vQ1 v + vP1 v := by
    rw [head_entry_two_offset D f v, hframe, hW]
    abel
  have hsite : z - H.off = vP2 v + vP1 v := by dsimp [z]; abel
  have hzR : R.off ∈ H.placed := by
    rw [JointRot.mem_placed, LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1,
      hanchor]
    exact honeDom
  have hz : z ∈ H.placed := by
    rw [JointRot.mem_placed, LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1,
      hsite]
    exact hzeroDom
  have hval := plain_alternate_anchor_increment D hS hA f v q hv hg hp hlast hq
  refine ⟨hzR, hz, ?_⟩
  change H.odo.val (R.off - H.off) + dotS H.aff R.off -
    (H.odo.val (z - H.off) + dotS H.aff z) = dotS H.aff (R.off - z)
  have hodo : H.odo = (f v).aOdd :=
    LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  rw [hanchor, hsite, hodo, hval]
  simp only [dotS, Prod.fst_sub, Prod.snd_sub]
  ring

/-- In the plain-copy case the same row constant reduces the entry-two
comparison to the supported head site and the actual standard contact. -/
theorem plain_head_same_constant (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    let z := (H 1).off + (vP2 v + vP1 v)
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      R.off ∈ (H 1).placed ∧ z ∈ (H 1).placed ∧
      ∃ (q : Word) (C K bQ bH bE : ℤ),
        (regsAt v).2 = some q ∧
        (aOP D f v)[4]? = some (stdPiece (f q).tEven (vP1 v) 0) ∧
        (∀ x ∈ (stdPiece (f q).tEven (vP1 v) 0).placed,
          (f v).aOdd.val x = pieceVal (stdPiece (f q).tEven (vP1 v) 0) x + bE) ∧
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ x ∈ Q.placed, pieceVal P x = pieceVal Q x + bQ) ∧
        (∀ x ∈ (H 1).placed, pieceVal L x = pieceVal (H 1) x + bH) ∧
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ((∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C) ↔
          pieceVal (H 1) z - pieceVal Q contact =
            C + bQ - bH - R.aff.1 - dotS (H 1).aff (R.off - z)) := by
  obtain ⟨_, ⟨q, hq⟩⟩ := JointRot.regs_some v hv
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, _, _, _, _, C, K, bQ, bH, _,
    hK, hQ, hH, hC, _, hreduce⟩ :=
      direct_contact_scalar D hS hA hB hAnc hlS f v hv hg hp
  obtain ⟨hzR, hz, htransfer⟩ := plain_head_anchor_transfer D hS hA f v q hv hg hp hlast hq
  obtain ⟨he, _, _, bE, hE⟩ := plain_alternate_entry D hS hA f v q hv hg hp hlast hq
  refine ⟨he2, he4, heL, heP, hcR, hcQ, hzR, hz,
    q, C, K, bQ, bH, bE, hq, he, hE, hK, hQ, hH, hC, ?_⟩
  constructor
  · intro hall
    have h := hreduce.1 hall
    linarith only [h, htransfer]
  · intro h
    apply hreduce.2
    linarith only [h, htransfer]

/-- After a final two, the actual alternate entries are the positive
odd and even L-corrections, with their physical offsets and factors. -/
theorem final_two_entries (D : JointData) (f : Word → JSlice) (v : Word)
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    (aOP D f v)[2]? = some
        (stdPiece ((f v.dropLast).lOdd true true) (vQ1 v + vQ2 v) (aQ2 v)) ∧
      (aEP D f (swapW v))[0]? = some
        (stdPiece ((f (swapW v.dropLast)).lEven true true) (vP1 (swapW v)) 0) := by
  have hlt : v.dropLast.length < v.length := JointRot.dropLast_length_lt hlast
  have hb : below f v v.dropLast = f v.dropLast := JointRot.below_of_lt f v v.dropLast hlt
  have hswlast : (swapW v).getLast? = some Digit.three := by
    simpa [hlast, Digit.swapTwoThree] using JointRot.getLast_swapW v
  have hswphase : W1Odd (swapW v) = true := by simpa [JointRot.W1Odd_swapW] using hp
  have hswlt : (swapW v).dropLast.length < (swapW v).length :=
    JointRot.dropLast_length_lt hswlast
  have hswbelow : below f (swapW v) (swapW v).dropLast = f (swapW v).dropLast :=
    JointRot.below_of_lt f (swapW v) (swapW v).dropLast hswlt
  have hw := JointRot.eq_dropLast_append hlast
  have hsw := JointRot.eq_dropLast_append hswlast
  have hOdd6 := ConnectedAltL.altOdd_eqC6 D.S
    (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
    (fun x => (below f v x).aOdd) (fun x => (below f v x).aEven)
    (fun x => (below f v x).lOdd) v.dropLast
  rw [← hw] at hOdd6
  have hEven6 := ConnectedAltL.altEven_eqC6 D.S
    (fun x => (below f (swapW v) x).tOdd) (fun x => (below f (swapW v) x).tEven)
    (fun x => (below f (swapW v) x).aOdd) (fun x => (below f (swapW v) x).aEven)
    (fun x => (below f (swapW v) x).lEven) (swapW v).dropLast
  rw [← hsw] at hEven6
  constructor
  · simp [aOP, hOdd6, ConnectedAltL.altOddC6, ← hw, hp, hb, altOff, altAff,
      altP0Coeff, coeffOff, coeffAffine, aQ2, offsetA]
    rfl
  · simp [aEP, hEven6, ConnectedAltL.altEvenC6, ← hsw, hswphase, hswbelow,
      altOff, altAff, altQ0Coeff, coeffOff, coeffAffine]
    rw [JointRot.dropLast_swapW]
    rfl

/-- Both corrected entries have actual reading constants on their
placed domains in the two alternate odometers. -/
theorem final_two_entry_readings (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let O := stdPiece ((f v.dropLast).lOdd true true) (vQ1 v + vQ2 v) (aQ2 v)
    let E := stdPiece ((f (swapW v.dropLast)).lEven true true) (vP1 (swapW v)) 0
    (aOP D f v)[2]? = some O ∧ (aEP D f (swapW v))[0]? = some E ∧
      ∃ bO bE : ℤ,
        (∀ x ∈ O.placed, (f v).aOdd.val x = pieceVal O x + bO) ∧
        (∀ x ∈ E.placed, (f (swapW v)).aEven.val x = pieceVal E x + bE) := by
  let O := stdPiece ((f v.dropLast).lOdd true true) (vQ1 v + vQ2 v) (aQ2 v)
  let E := stdPiece ((f (swapW v.dropLast)).lEven true true) (vP1 (swapW v)) 0
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hswlen : (swapW v).length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simpa only [JointRot.length_swapW] using hvlen
  have he := final_two_entries D f v hp hlast
  have hO : RespectsPieces (f v).aOdd (aOP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.2.1
  have hE : RespectsPieces (f (swapW v)).aEven (aEP D f (swapW v)) :=
    ((hg (swapW v) hswlen).1.2.2.1.2.1 (Standard.nonbase_swap hv)).2.2.2
  obtain ⟨bO, hbO⟩ := hO.2 O (List.mem_of_getElem? he.1)
  obtain ⟨bE, hbE⟩ := hE.2 E (List.mem_of_getElem? he.2)
  refine ⟨he.1, he.2, bO, bE, ?_, ?_⟩
  · intro x hx
    have h := hbO x hx (by simp [O, stdPiece])
    simpa only [pieceVal] using h
  · intro x hx
    have h := hbE x hx (by simp [E, stdPiece])
    simpa only [pieceVal] using h

/-- The two scheduled L-piece coordinates at a final two are related by
the inherited L-rotation. Membership is stated at the actual rotated site. -/
theorem final_two_rotated_read (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (hlast : v.getLast? = some Digit.two) :
    let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
    let r := a - vP1 (swapW v)
    let y := vP1 v + vP2 v - vQ2 v
    (aOP D f v)[2]? = some
        (stdPiece ((f v.dropLast).lOdd true true) (vQ1 v + vQ2 v) (aQ2 v)) ∧
      (aEP D f (swapW v))[0]? = some
        (stdPiece ((f (swapW v.dropLast)).lEven true true) (vP1 (swapW v)) 0) ∧
      mulI r + (vP1 v - ((0 : ℤ), (1 : ℤ))) = y ∧
      ∃ c : ℤ, r ∈ ((f (swapW v.dropLast)).lEven true true).dom →
        y ∈ ((f v.dropLast).lOdd true true).dom ∧
          ((f (swapW v.dropLast)).lEven true true).val r =
            ((f v.dropLast).lOdd true true).val y - h0 r + c := by
  let a := vQ1 (swapW v) + ((1 : ℤ), (0 : ℤ))
  let r := a - vP1 (swapW v)
  let y := vP1 v + vP2 v - vQ2 v
  have hcoord : mulI r + (vP1 v - ((0 : ℤ), (1 : ℤ))) = y := by
    have haxes := JointRot.vecs_swapW v
    dsimp [r, a, y]
    rw [haxes.1, haxes.2.2.1]
    apply Prod.ext <;> simp [mulI, vP1, vP2, vQ2, texV1Odd, texV2] <;> ring
  have hlt : v.dropLast.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    have h := JointRot.dropLast_length_lt hlast
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hrot := JointRot.lrot_two f v hv hlast (hg v.dropLast hlt).2.2.2.2.1 true true
  simp only [hp, beq_self_eq_true] at hrot
  obtain ⟨c, hc⟩ := hrot
  refine ⟨(final_two_entries D f v hp hlast).1,
    (final_two_entries D f v hp hlast).2, hcoord, c, ?_⟩
  intro hr
  have h := hc r hr
  rw [hcoord] at h
  simpa only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] using h
end FLatticePaper.Tiles.LOppAltZeroEntryTwoSchedule
