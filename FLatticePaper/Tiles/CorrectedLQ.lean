import FLatticePaper.Tiles.CorrectedStdOdd
import FLatticePaper.Tiles.CorrectedDomainsFamily
import FLatticePaper.Tiles.AltShiftFamily
import FLatticePaper.Tiles.StdPairCompatPaper
import FLatticePaper.Tiles.CorrectedEdges
import FLatticePaper.Tiles.LTransport

/-! # The L entries against the full Q copies of a corrected decomposition (Section 8, Cases 2 and 4)

In the decompositions after a `3` (`tOP` of the odd standard child, `aEP` of the even alternate child), each L-correction
entry `L` (the even L-correction of `w.dropLast`, short in `tOP`, elongated in `aEP`) meets both full copies `Q` of
`T(q_1) = evenTile w.dropLast` (`CorrectedLQInput`). For the copy adjacent to `L`, offset by `d = ± v_{q_1,1}` (`tOP`) from
the slot of `L`, the overlap lies on the vertical side string of `T(q_1)` that the elongated L-correction keeps
(`AdjSideStd`, a statement about sets), where `L = o_{q_1} + c`; so the pair reduces to the lattice compatibility of
`o_{q_1}` along `d` (`adj_core`, `adj_std`). -/

namespace FLatticePaper.Tiles.CorrectedLQ

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase evenTile)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat oddLIdx altEvenLIdx)
open FLatticePaper.Tiles.TileStepAssembly (tOP aEP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells)

/-- **The L entries against the full Q copies** of the corrected decompositions after a `3` (part (d) of Section 8, Cases 2
and 4). -/
def CorrectedLQInput (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → CorrectedAfterThree w →
    (∀ i ∈ oddLIdx w, ∀ j ∈ (if W1Odd w then [3, 4] else [2, 5]), PairCompat (tOP D f w) i j) ∧
    (∀ i ∈ altEvenLIdx, ∀ j ∈ [1, 2], PairCompat (aEP D f w) i j)

/-- The vertical side of `T(q_0)` kept by the elongated even L-correction (`printedEvenSides`): `w_v` when `+` and `W_1` agree. -/
def vSide (odd plus : Bool) : Side := if plus == odd then .vPlus else .vMinus

theorem vSide_mem (odd plus : Bool) : vSide odd plus ∈ printedEvenSides odd plus := by
  cases odd <;> cases plus <;> simp [vSide, printedEvenSides]

/-- The offset of the Q copy adjacent to the slot of `L^±` in `tOP` of `u ++ [3]`, from that slot. -/
def adjStd (u : Word) (plus : Bool) : Site :=
  if plus == W1Odd u then texV1Even ((parentsAt u).current .even) else -texV1Even ((parentsAt u).current .even)

/-- **The adjacent Q copy meets the short L-correction on the kept vertical side** (a statement about sets): a site of the
short even L-correction of `u` whose translate by `-d` lies in `T(q_1)` lies on the vertical side `vSide` of `T(q_1)`. -/
def AdjSideStd : Prop :=
  ∀ (u : Word), EvenLDefined u → ¬ IsBase (u ++ [Digit.three]) → ∀ (plus : Bool),
    ∀ y ∈ evenLCells u plus false, y - adjStd u plus ∈ evenTile u →
      y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (vSide (W1Odd u) plus))

/-- The short even L-correction is the elongated one up to a constant on its domain (`CorrectedEdges.elong_const` for the
paper data). -/
def ElongConst (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (n : ℕ), GoodBelow D f n → ∀ u : Word, u.length < n → EvenLDefined u → ∀ plus : Bool,
    ∃ δ : ℤ, ∀ y ∈ ((f u).lEven plus false).dom,
      y ∈ ((f u).lEven plus true).dom ∧ ((f u).lEven plus true).val y = ((f u).lEven plus false).val y + δ

theorem elongConst_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) : ElongConst D :=
  fun f n hG u hu hdef plus => CorrectedEdges.elong_const D hS hA f n hG u hu hdef plus

/-- **The reduction for an adjacent copy.** If `L` agrees up to a constant with an odometer `L_e` that agrees with `T` on a
set `S`, the overlap of `L` with the copy of `T` at `d` lies in `S`, and `T` is compatible with its translate by `d` (affine
factor `b`), then the placed `L` and the placed copy differ by a constant on their overlap. -/
theorem adj_core (Lo Le T : PartialOdometer) (S : Set Site) (d offL offQ aL aQ b : Site)
    (hoff : offQ = offL + d) (haff : aQ = aL + b)
    (he : ∃ δ : ℤ, ∀ y ∈ Lo.dom, y ∈ Le.dom ∧ Le.val y = Lo.val y + δ)
    (hs : ∃ c : ℤ, ∀ y ∈ S, y ∈ Le.dom ∧ y ∈ T.dom ∧ Le.val y = T.val y + c)
    (hT : ∃ c : ℤ, ∀ y, y ∈ T.dom → y - d ∈ T.dom → T.val y - T.val (y - d) - dotS b y = c)
    (hgeo : ∀ y ∈ Lo.dom, y - d ∈ T.dom → y ∈ S) :
    ∃ c : ℤ, ∀ x ∈ (stdPiece Lo offL aL).placed, x ∈ (stdPiece T offQ aQ).placed →
      pieceVal (stdPiece Lo offL aL) x - pieceVal (stdPiece T offQ aQ) x = c := by
  obtain ⟨δ, hδ⟩ := he
  obtain ⟨c1, hc1⟩ := hs
  obtain ⟨cT, hcT⟩ := hT
  refine ⟨c1 - δ + cT - dotS b offL, fun x hx1 hx2 => ?_⟩
  subst hoff haff
  rw [LTransport.mem_placed_std] at hx1 hx2
  have e : x - (offL + d) = x - offL - d := by abel
  rw [e] at hx2
  obtain ⟨-, hT1, hv⟩ := hc1 _ (hgeo _ hx1 hx2)
  obtain ⟨-, hv2⟩ := hδ _ hx1
  have h3 := hcT _ hT1 hx2
  have hd : dotS b x = dotS b (x - offL) + dotS b offL := by
    simp only [dotS, Prod.fst_sub, Prod.snd_sub]; ring
  have hd2 : dotS (aL + b) x = dotS aL x + dotS b x := by
    simp only [dotS, Prod.fst_add, Prod.snd_add]; ring
  simp only [pieceVal, stdPiece, e, hd2, hd]
  linarith

/-- The lattice compatibility of a tile odometer along `± v_1` (`TileTranslation`), with affine factor `0`. -/
theorem lattice_v1 (o : PartialOdometer) (v1 v2 a2 : Site) (h : TileTranslation o v1 v2 a2) (s : Bool) :
    ∃ c : ℤ, ∀ y, y ∈ o.dom → y - (if s then v1 else -v1) ∈ o.dom →
      o.val y - o.val (y - (if s then v1 else -v1)) - dotS 0 y = c := by
  obtain ⟨α, β, -, h1, -⟩ := h
  cases s
  · refine ⟨-dotS α v1, fun y hy hy' => ?_⟩
    simp only [Bool.false_eq_true, if_false, sub_neg_eq_add] at hy' ⊢
    have := h1 y hy hy'
    simp only [normed] at this
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at this ⊢
    linarith
  · refine ⟨dotS α v1, fun y hy hy' => ?_⟩
    simp only [if_true] at hy' ⊢
    have := h1 (y - v1) hy' (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this
    simp only [normed] at this
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at this ⊢
    linarith

theorem w_eq (w : Word) (h3 : w.getLast? = some Digit.three) : w = w.dropLast ++ [Digit.three] := by
  have hne : w ≠ [] := by rintro rfl; simp at h3
  have := List.dropLast_append_getLast hne
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h3
  rw [h3] at this
  exact this.symm

/-- The Q entries of the odd standard decomposition after a `3`. -/
theorem tOP_getQ (D : JointData) (f : Word → JSlice) (w : Word) (hl : w.dropLast.length < w.length)
    (h3 : w.getLast? = some Digit.three) (hr : (regsAt w).2 = some w.dropLast) :
    (W1Odd w = true →
      (tOP D f w)[3]? = some (stdPiece (f w.dropLast).tEven (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus)) ∧
      (tOP D f w)[4]? = some (stdPiece (f w.dropLast).tEven (p0Off w .q1DMinus) (p0Aff w .q1DMinus))) ∧
    (W1Odd w = false →
      (tOP D f w)[2]? = some (stdPiece (f w.dropLast).tEven (p0Off w .q1DPlus) (p0Aff w .q1DPlus)) ∧
      (tOP D f w)[5]? = some (stdPiece (f w.dropLast).tEven (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus))) := by
  have e : below f w w.dropLast = f w.dropLast := JointRot.below_of_lt f w _ hl
  refine ⟨fun ho => ⟨?_, ?_⟩, fun ho => ⟨?_, ?_⟩⟩ <;> simp [tOP, tileOddPieces, e, h3, ho, hr, regOdo]

/-- The L index of `tOP` after a `3`, and the index of the Q copy adjacent to it. -/
def lIdxStd (w : Word) (plus : Bool) : ℕ := if W1Odd w then (if plus then 2 else 5) else (if plus then 3 else 4)
def adjIdxStd (w : Word) (plus : Bool) : ℕ := if W1Odd w then (if plus then 3 else 4) else (if plus then 2 else 5)

theorem evenLDefined_dropLast (w : Word) (hc : CorrectedAfterThree w) : EvenLDefined w.dropLast := by
  obtain ⟨hb, h3⟩ := hc
  have hw := w_eq w h3
  exact JointRot.evenLDefined_of_mem _ (by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hb (Or.inr (Or.inl fun d hd => by
      rw [hw] at hd; simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl; exacts [hc d hd, rfl])))

set_option maxHeartbeats 400000 in
/-- **The L entries of `tOP` against their adjacent Q copies**, from the set fact `AdjSideStd`. -/
theorem adj_std (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (hgeo : AdjSideStd) (hel : ElongConst D) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length)
    (hc : CorrectedAfterThree w) (plus : Bool) : PairCompat (tOP D f w) (lIdxStd w plus) (adjIdxStd w plus) := by
  have hdef := evenLDefined_dropLast w hc
  obtain ⟨hb, h3⟩ := hc
  have hw := w_eq w h3
  have hl : w.dropLast.length < w.length := by
    have hne : w ≠ [] := by rintro rfl; simp at h3
    rw [List.length_dropLast]; have := List.length_pos_iff.2 hne; omega
  have hr : (regsAt w).2 = some w.dropLast := by
    rw [hw, WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  have hWo : W1Odd w = W1Odd w.dropLast := by rw [hw, ConnectedAltL.W1Odd_snoc_three]; simp
  have hv : vQ1 w = texV1Even ((parentsAt w.dropLast).current .even) := by
    rw [vQ1, hw, (HorizontalStep.par_three _).2]; simp
  obtain ⟨hJ, hP⟩ := hg w.dropLast hl
  -- the domains
  have hdL : ((f w.dropLast).lEven plus false).dom = evenLCells w.dropLast plus false := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f w hg w.dropLast hl hdef plus false
    rwa [JointRot.below_of_lt f w _ hl] at this
  have hdT : (f w.dropLast).tEven.dom = evenTile w.dropLast := by
    rw [(WeakStepAssembly.slice_domains D f _ hJ).2, hS]; rfl
  -- the kept vertical side of the elongated L-correction
  have hs : ∃ c : ℤ, ∀ y ∈ {y : Site | y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0
      (vSide (W1Odd w.dropLast) plus))}, y ∈ ((f w.dropLast).lEven plus true).dom ∧ y ∈ (f w.dropLast).tEven.dom ∧
        ((f w.dropLast).lEven plus true).val y = (f w.dropLast).tEven.val y + c := by
    obtain ⟨-, c, hc'⟩ := (hJ.2.2.2.2 plus true hdef).2
    rw [hlS] at hc'
    refine ⟨c, fun y hy => hc' _ ?_ y hy⟩
    simpa [paperLSides] using vSide_mem (W1Odd w.dropLast) plus
  have hT := lattice_v1 _ _ _ _ hP.2.1.2.1 (plus == W1Odd w.dropLast)
  have hgeo' : ∀ y ∈ ((f w.dropLast).lEven plus false).dom, y - adjStd w.dropLast plus ∈ (f w.dropLast).tEven.dom →
      y ∈ {y : Site | y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0
        (vSide (W1Odd w.dropLast) plus))} := by
    intro y hy hy'
    rw [hdL] at hy
    rw [hdT] at hy'
    exact hgeo w.dropLast hdef (by rw [← hw]; exact hb) plus y hy hy'
  have hel' := hel f w.length hg w.dropLast hl hdef plus
  obtain ⟨hGL1, hGL2⟩ := CorrectedStdOdd.tOP_getL D f w hl h3
  obtain ⟨hGQ1, hGQ2⟩ := tOP_getQ D f w hl h3 hr
  intro p q hp hq
  have key : ∀ (offL offQ aL : Site), offQ = offL + adjStd w.dropLast plus →
      p = stdPiece ((f w.dropLast).lEven plus false) offL aL → q = stdPiece (f w.dropLast).tEven offQ aL →
      ∃ c : ℤ, ∀ x ∈ p.placed, x ∈ q.placed → x ∉ p.exc → x ∉ q.exc → pieceVal p x - pieceVal q x = c := by
    intro offL offQ aL hoff hpe hqe
    subst hpe hqe
    have hT' : ∃ c : ℤ, ∀ y, y ∈ (f w.dropLast).tEven.dom → y - adjStd w.dropLast plus ∈ (f w.dropLast).tEven.dom →
        (f w.dropLast).tEven.val y - (f w.dropLast).tEven.val (y - adjStd w.dropLast plus) - dotS 0 y = c := by
      simpa [adjStd] using hT
    obtain ⟨c, hc⟩ := adj_core _ _ _ _ _ offL offQ aL aL 0 hoff (by simp) hel' hs hT' hgeo'
    exact ⟨c, fun x h1 h2 _ _ => hc x h1 h2⟩
  rcases Bool.eq_false_or_eq_true (W1Odd w) with ho | ho <;> cases plus
  · -- W_1 odd, minus: L at 5, Q at 4
    simp only [lIdxStd, adjIdxStd, ho, if_true, Bool.false_eq_true, if_false] at hp hq
    rw [(hGL1 ho).2, Option.some.injEq] at hp
    rw [(hGQ1 ho).2, Option.some.injEq] at hq
    exact key _ _ _ (by rw [adjStd, ← hWo, ho, hv]; simp) hp.symm hq.symm
  · -- W_1 odd, plus: L at 2, Q at 3
    simp only [lIdxStd, adjIdxStd, ho, if_true] at hp hq
    rw [(hGL1 ho).1, Option.some.injEq] at hp
    rw [(hGQ1 ho).1, Option.some.injEq] at hq
    exact key _ _ _ (by rw [adjStd, ← hWo, ho, hv]; simp) hp.symm hq.symm
  · -- W_1 even, minus: L at 4, Q at 5
    simp only [lIdxStd, adjIdxStd, ho, Bool.false_eq_true, if_false] at hp hq
    rw [(hGL2 ho).2, Option.some.injEq] at hp
    rw [(hGQ2 ho).2, Option.some.injEq] at hq
    exact key _ _ _ (by rw [adjStd, ← hWo, ho, hv]; simp) hp.symm hq.symm
  · -- W_1 even, plus: L at 3, Q at 2
    simp only [lIdxStd, adjIdxStd, ho, Bool.false_eq_true, if_false, if_true] at hp hq
    rw [(hGL2 ho).1, Option.some.injEq] at hp
    rw [(hGQ2 ho).1, Option.some.injEq] at hq
    exact key _ _ _ (by rw [adjStd, ← hWo, ho, hv]; simp) hp.symm hq.symm

/-- The offset of the Q copy adjacent to `L^±` in `aEP` after a `3`, from `L^±`: `± S_q`. -/
def adjAlt (w : Word) (plus : Bool) : Site :=
  if plus then (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 else -(SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2

/-- **The adjacent Q copy meets the elongated L-correction on the kept vertical side** (a statement about sets), outside the
prefixes `2^j`. -/
def AdjSideAlt : Prop :=
  ∀ (u : Word), EvenLDefined u → ¬ IsBase (u ++ [Digit.three]) → ¬ (∀ d ∈ stripTrailing Digit.three u, d = Digit.two) →
    ∀ (plus : Bool), ∀ y ∈ evenLCells u plus true, y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u →
      y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (vSide (W1Odd u) plus))

/-- The compatibility of an odometer with its translate by `± S`, from `LatticeSelfCompatible`. -/
theorem shift_lattice (o : PartialOdometer) (S a : Site) (h : LatticeSelfCompatible o S a) (s : Bool) :
    ∃ c : ℤ, ∀ y, y ∈ o.dom → y - (if s then S else -S) ∈ o.dom →
      o.val y - o.val (y - (if s then S else -S)) - dotS (if s then a else -a) y = c := by
  obtain ⟨c, hc⟩ := h
  cases s
  · refine ⟨-c, fun y hy hy' => ?_⟩
    simp only [Bool.false_eq_true, if_false, sub_neg_eq_add] at hy' ⊢
    have := hc y hy hy'
    simp only [dotS, Prod.fst_neg, Prod.snd_neg] at this ⊢
    linarith
  · refine ⟨c - dotS a S, fun y hy hy' => ?_⟩
    simp only [if_true] at hy' ⊢
    have := hc (y - S) hy' (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this
    simp only [dotS, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith

/-! ### The entries -/

/-- The offset of the elongated even L entry of sign `±` in `aEP` of `w`. -/
def offL (w : Word) (plus : Bool) : Site :=
  if plus then altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
  else altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2

/-- Its affine factor. -/
def affL (w : Word) (plus : Bool) : Site :=
  if plus then altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
  else altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + aP2 w

/-- The offset of the Q copy adjacent to the L entry of sign `±` in `aEP` of `w`. -/
def offQ (w : Word) (plus : Bool) : Site :=
  if plus then altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
  else altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus)

/-- Its affine factor. -/
def affQ (w : Word) (plus : Bool) : Site :=
  if plus then altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + aP2 w
  else altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus)

theorem offQ_eq (w : Word) (plus : Bool) : offQ w plus = offL w plus + adjAlt w plus := by
  cases plus
  · simp only [offQ, offL, adjAlt, Bool.false_eq_true, if_false]; abel
  · simp only [offQ, offL, adjAlt, if_true]

theorem affQ_eq (w : Word) (plus : Bool) : affQ w plus = affL w plus + (if plus then aP2 w else -aP2 w) := by
  cases plus
  · simp only [affQ, affL, Bool.false_eq_true, if_false]; abel
  · simp only [affQ, affL, if_true]

theorem aEP_entries (D : JointData) (f : Word → JSlice) (u u1 : Word)
    (hr : regsAt (u ++ [Digit.three]) = (some u1, some u)) (hl1 : u1.length < (u ++ [Digit.three]).length) (plus : Bool) :
    (aEP D f (u ++ [Digit.three]))[if plus then 0 else 3]? =
        some (stdPiece ((f u).lEven plus true) (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)) ∧
      (aEP D f (u ++ [Digit.three]))[if plus then 1 else 2]? =
        some (stdPiece (f u).tEven (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus)) := by
  have hL := CorrectedAltEven.aEP_getL D f (u ++ [Digit.three]) (by simp) (by simp)
  simp only [List.dropLast_concat] at hL
  obtain ⟨hQ1, hQ2, -⟩ := StdPairCompatPaper.aEP_get D f (u ++ [Digit.three]) u1 u hr hl1 (by simp) (by simp)
  cases plus
  · simp only [Bool.false_eq_true, if_false, offL, affL, offQ, affQ]; exact ⟨hL.2, hQ2⟩
  · simp only [if_true, offL, affL, offQ, affQ]; exact ⟨hL.1, hQ1⟩

set_option maxHeartbeats 400000 in
/-- **The L entries of `aEP` against their adjacent Q copies**, from the set fact `AdjSideAlt`, outside the prefixes `2^j`. -/
theorem adj_alt (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides) (hgeo : AdjSideAlt) (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length) (hb : ¬ IsBase (u ++ [Digit.three])) (hdef : EvenLDefined u)
    (hfam : ¬ (∀ d ∈ stripTrailing Digit.three u, d = Digit.two)) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three])) (if plus then 0 else 3) (if plus then 1 else 2) := by
  have hl : u.length < (u ++ [Digit.three]).length := by simp
  have hr2 : (regsAt (u ++ [Digit.three])).2 = some u := by rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hr1⟩, -⟩ := JointRot.regs_some _ hb
  have hr : regsAt (u ++ [Digit.three]) = (some u1, some u) := Prod.ext hr1 hr2
  have hl1 : u1.length < (u ++ [Digit.three]).length := JointInduction.regsAt_lt _ u1 (Or.inl hr1)
  obtain ⟨hpE, hqE⟩ := aEP_entries D f u u1 hr hl1 plus
  obtain ⟨hJ, -⟩ := hg u hl
  have hdL : ((f u).lEven plus true).dom = evenLCells u plus true := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f (u ++ [Digit.three]) hg u hl hdef plus true
    rwa [JointRot.below_of_lt f _ u hl] at this
  have hdT : (f u).tEven.dom = evenTile u := by rw [(WeakStepAssembly.slice_domains D f _ hJ).2, hS]; rfl
  have hs : ∃ c : ℤ, ∀ y ∈ {y : Site | y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0
      (vSide (W1Odd u) plus))}, y ∈ ((f u).lEven plus true).dom ∧ y ∈ (f u).tEven.dom ∧
        ((f u).lEven plus true).val y = (f u).tEven.val y + c := by
    obtain ⟨-, c, hc'⟩ := (hJ.2.2.2.2 plus true hdef).2
    rw [hlS] at hc'
    refine ⟨c, fun y hy => hc' _ ?_ y hy⟩
    simpa [paperLSides] using vSide_mem (W1Odd u) plus
  have hT : ∃ c : ℤ, ∀ y, y ∈ (f u).tEven.dom → y - adjAlt (u ++ [Digit.three]) plus ∈ (f u).tEven.dom →
      (f u).tEven.val y - (f u).tEven.val (y - adjAlt (u ++ [Digit.three]) plus) -
        dotS (if plus then aP2 (u ++ [Digit.three]) else -aP2 (u ++ [Digit.three])) y = c :=
    shift_lattice _ _ _ (AltShiftFamily.shift_compat_family D hS hA f _ u1 u hg hb hr).2 plus
  obtain ⟨c, hc⟩ := adj_core ((f u).lEven plus true) ((f u).lEven plus true) (f u).tEven _
    (adjAlt (u ++ [Digit.three]) plus) (offL (u ++ [Digit.three]) plus) (offQ (u ++ [Digit.three]) plus)
    (affL (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus) _ (offQ_eq _ _) (affQ_eq _ _)
    ⟨0, fun y hy => ⟨hy, (add_zero _).symm⟩⟩ hs hT (fun y hy hyd => by
      rw [hdL] at hy
      rw [hdT] at hyd
      exact hgeo u hdef hb hfam plus y hy hyd)
  intro p q hp hq
  rw [hpE, Option.some.injEq] at hp
  rw [hqE, Option.some.injEq] at hq
  subst hp hq
  exact ⟨c, fun x h1 h2 _ _ => hc x h1 h2⟩

/-! ### A common extension -/

/-- A function that is constant on the good part of each piece of a decomposition with a connected overlap graph is constant
on the union. -/
theorem const_of_pieces (ps : List Piece) (hconn : (overlapGraph (JointGlue.goodPart ps)).Connected)
    (hcov : JointGlue.PiecesCovered ps) (F : Site → ℤ)
    (hF : ∀ p ∈ ps, ∃ c : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → F x = c) :
    ∃ c : ℤ, ∀ x ∈ pieceUnion ps, F x = c := by
  have hc : ∀ i : Fin ps.length, ∃ c : ℤ, ∀ x ∈ (ps.get i).placed, x ∉ (ps.get i).exc → F x = c :=
    fun i => hF _ (List.get_mem ps i)
  choose c hc using hc
  have adj : ∀ i j : Fin ps.length, (overlapGraph (JointGlue.goodPart ps)).Adj i j → c i = c j := by
    rintro i j ⟨-, ⟨x, hxi, hxj⟩⟩
    rw [← hc i x.1 hxi.1 hxi.2, hc j x.1 hxj.1 hxj.2]
  have reach : ∀ i j : Fin ps.length, c i = c j := by
    intro i j
    obtain ⟨q⟩ := hconn.preconnected i j
    induction q with
    | nil => rfl
    | cons h _ ih => exact (adj _ _ h).trans ih
  rcases Nat.eq_zero_or_pos ps.length with h0 | hpos
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨i, p, hp, -⟩ := hcov x hx
    have := (List.getElem?_eq_some_iff.1 hp).1
    omega
  · refine ⟨c ⟨0, hpos⟩, fun x hx => ?_⟩
    obtain ⟨i, p, hp, hx1, hx2⟩ := hcov x hx
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    rw [hc ⟨i, hi⟩ x hx1 hx2, reach]

/-- **A common extension.** If `o` respects a decomposition with a connected overlap graph, and on each piece the odometer `G`,
translated by `t`, is the placed piece plus `α^T x` up to a constant, then `G(· - t) = o + α^T x + c` on the domain of `o`. -/
theorem common_ext (o G : PartialOdometer) (ps : List Piece) (hR : RespectsPieces o ps)
    (hconn : (overlapGraph (JointGlue.goodPart ps)).Connected) (hcov : JointGlue.PiecesCovered ps) (t α : Site)
    (hG : ∀ p ∈ ps, ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x - t ∈ G.dom ∧ G.val (x - t) = pieceVal p x + dotS α x + κ) :
    ∃ c : ℤ, ∀ x ∈ o.dom, x - t ∈ G.dom ∧ G.val (x - t) = o.val x + dotS α x + c := by
  obtain ⟨c, hc⟩ := const_of_pieces ps hconn hcov (fun x => G.val (x - t) - o.val x - dotS α x) (fun p hp => by
    obtain ⟨b, hb⟩ := hR.2 p hp
    obtain ⟨κ, hκ⟩ := hG p hp
    refine ⟨κ - b, fun x hx1 hx2 => ?_⟩
    have e1 := hb x hx1 hx2
    have e2 := (hκ x hx1 hx2).2
    simp only [pieceVal] at e2
    show G.val (x - t) - o.val x - dotS α x = κ - b
    linarith)
  refine ⟨c, fun x hx => ?_⟩
  rw [hR.1] at hx
  obtain ⟨i, p, hp, hx1, hx2⟩ := hcov x hx
  have hpm : p ∈ ps := List.mem_of_getElem? hp
  obtain ⟨κ, hκ⟩ := hG p hpm
  refine ⟨(hκ x hx1 hx2).1, ?_⟩
  have := hc x hx
  linarith

/-- A piece that is a translate (by `t`, affine factor plus `α`) of a piece `E` of a decomposition respected by `G`: there `G`
translated by `t` is the piece minus `α^T x` up to a constant. -/
theorem transl_entry (G : PartialOdometer) (qs : List Piece) (hR : RespectsPieces G qs) (E p : Piece) (hE : E ∈ qs)
    (t α : Site) (ho : p.odo = E.odo) (hoff : p.off = E.off + t) (haff : p.aff = E.aff + α)
    (hexc : ∀ x ∈ p.placed, x ∉ p.exc → x - t ∉ E.exc) :
    ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x - t ∈ G.dom ∧ G.val (x - t) = pieceVal p x + dotS (-α) x + κ := by
  obtain ⟨b, hb⟩ := hR.2 E hE
  refine ⟨b - dotS E.aff t, fun x hx1 hx2 => ?_⟩
  have hxE : x - t ∈ E.placed := by
    simp only [Piece.placed, Finset.mem_image] at hx1 ⊢
    obtain ⟨z, hz, rfl⟩ := hx1
    refine ⟨z, by rwa [← ho], ?_⟩
    rw [hoff]; abel
  refine ⟨by rw [hR.1]; exact (JointGlue.mem_pieceUnion).2 ⟨E, hE, hxE⟩, ?_⟩
  rw [hb _ hxE (hexc x hx1 hx2)]
  have e : x - t - E.off = x - p.off := by rw [hoff]; abel
  simp only [pieceVal, e, ho, haff]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  ring

/-- A piece that is a translate (by `t`, affine factor plus `α`) of a piece `X` of an odometer `Lent` placed in a
decomposition respected by `G` as the entry `stdPiece Lent offE affE`. -/
theorem transl_sub (G Lent : PartialOdometer) (qs ls : List Piece) (hR : RespectsPieces G qs) (hRL : RespectsPieces Lent ls)
    (offE affE : Site) (hE : stdPiece Lent offE affE ∈ qs) (X p : Piece) (hX : X ∈ ls) (t α : Site)
    (ho : p.odo = X.odo) (hoff : p.off = X.off + offE + t) (haff : p.aff = X.aff + affE + α)
    (hexc : ∀ x ∈ p.placed, x ∉ p.exc → x - t - offE ∉ X.exc) :
    ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x - t ∈ G.dom ∧ G.val (x - t) = pieceVal p x + dotS (-α) x + κ := by
  obtain ⟨b, hb⟩ := hR.2 _ hE
  obtain ⟨b', hb'⟩ := hRL.2 X hX
  refine ⟨b + b' - dotS X.aff (t + offE) - dotS affE t, fun x hx1 hx2 => ?_⟩
  have hxX : x - t - offE ∈ X.placed := by
    simp only [Piece.placed, Finset.mem_image] at hx1 ⊢
    obtain ⟨z, hz, rfl⟩ := hx1
    refine ⟨z, by rwa [← ho], ?_⟩
    rw [hoff]; abel
  have hxL : x - t - offE ∈ Lent.dom := by rw [hRL.1]; exact (JointGlue.mem_pieceUnion).2 ⟨X, hX, hxX⟩
  have hxE : x - t ∈ (stdPiece Lent offE affE).placed := by
    rw [LTransport.mem_placed_std]; exact hxL
  refine ⟨by rw [hR.1]; exact (JointGlue.mem_pieceUnion).2 ⟨_, hE, hxE⟩, ?_⟩
  rw [hb _ hxE (by simp [stdPiece])]
  simp only [stdPiece]
  rw [hb' _ hxX (hexc x hx1 hx2)]
  have e : x - t - offE - X.off = x - p.off := by rw [hoff]; abel
  simp only [pieceVal, e, ho, haff]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  ring

end FLatticePaper.Tiles.CorrectedLQ
