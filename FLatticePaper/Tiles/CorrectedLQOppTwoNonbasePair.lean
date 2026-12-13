import FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePPeriod
import FLatticePaper.Tiles.CorrectedLQOppFamK0Glue
import FLatticePaper.Tiles.TileHalfTurnLRot

/-! # The opposite pair after a nonbase two

The stem and head share a common alternate extension. The retained P and
selected Q readings of that extension use the same normalization.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePair

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadHeights
open AltParentSharedCopies AltParentSharedSites AltParentMinusSites
open CorrectedLQOppTwoNonbaseStemValues CorrectedLQOppTwoNonbasePPeriod

set_option maxHeartbeats 400000 in
/-- The actual stem and first head have one difference against their common
alternate even extension, and both lie in its translated domain. -/
theorem stem_head_extension (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q) (n : ℕ)
    (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two] ++ [Digit.three]).length ≤ n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let F := pieceVal (outer f u true false)
    ∃ c : ℤ,
      (∀ z ∈ (placedStem f v).placed, z - O ∈ (f u).aEven.dom ∧
        F z - (f u).aEven.val (z - O) = c) ∧
      (∀ z ∈ (head D f u false true 0).placed, z - O ∈ (f u).aEven.dom ∧
        F z - (f u).aEven.val (z - O) = c) := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let S := placedStem f v
  let H := head D f u false true 0
  let F := pieceVal (outer f u true false)
  let ES := stdPiece (f v).tOdd (stdCorner v false) 0
  let EH := stdPiece (f v).aOdd (headCorner v false) (headAff v false)
  have hu : u.length < n := by simp [u] at hlen ⊢; omega
  have hgood : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length := by
    intro x hx
    exact hg x (lt_of_lt_of_le hx hlen)
  have hchild : ¬ IsBase (v ++ [Digit.two] ++ [Digit.three]) := by
    simpa [List.append_assoc] using
      CorrectedSixCopyAlternates.nonbase_append v [Digit.two, Digit.three] hv
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hu).1.2.2.1.2.1 hnu).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  have hs : ES ∈ aEP D f u := List.mem_of_getElem? (inherited_stem_entry D f v)
  have hh : EH ∈ aEP D f u :=
    List.mem_of_getElem? (CorrectedLQOppTwoNonbaseHead.inherited_entries D f v q hq).1
  have frame := common_frame D f v q
  change S = stdPiece (f v).tOdd (stdCorner v false + O) 0 ∧ _ ∧
    H = stdPiece (f v).aOdd (headCorner v false + O) (headAff v false) ∧ _ at frame
  obtain ⟨kS, hS⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR ES S hs O 0
    (by rw [frame.1]; simp [ES, stdPiece])
    (by rw [frame.1]; simp [ES, stdPiece])
    (by rw [frame.1]; simp [ES, stdPiece])
    (by intro z _ _; simp [ES, stdPiece])
  obtain ⟨kH, hH⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR EH H hh O 0
    (by rw [frame.2.2.1]; simp [EH, stdPiece])
    (by rw [frame.2.2.1]; simp [EH, stdPiece])
    (by rw [frame.2.2.1]; simp [EH, stdPiece])
    (by intro z _ _; simp [EH, stdPiece])
  obtain ⟨bS, hbS⟩ := stem_reading D f v n hg hu
  obtain ⟨bH, hbH⟩ := CorrectedLQOppTwo.head_value D f v hgood hchild
    (CorrectedLQOppTwoNonbaseHead.not_double v hv) true
  obtain ⟨z₀, hzS, hzH⟩ := stem_head_contact D f v hv n hg hu
  have valS : ∀ z ∈ S.placed, z - O ∈ (f u).aEven.dom ∧ F z - (f u).aEven.val (z - O) = bS - kS := by
    intro z hz
    have h := hS z hz (by rw [frame.1]; simp [stdPiece])
    have he : (f u).aEven.val (z - O) = pieceVal S z + kS := by simpa [dotS] using h.2
    have hf := hbS z hz
    exact ⟨h.1, by change F z = pieceVal S z + bS at hf; linarith⟩
  have valH : ∀ z ∈ H.placed, z - O ∈ (f u).aEven.dom ∧ F z - (f u).aEven.val (z - O) = bH - kH := by
    intro z hz
    have h := hH z hz (by rw [frame.2.2.1]; simp [stdPiece])
    have he : (f u).aEven.val (z - O) = pieceVal H z + kH := by simpa [dotS] using h.2
    have hf := hbH z hz
    exact ⟨h.1, by change F z = pieceVal H z + bH at hf; linarith⟩
  have htie : bH - kH = bS - kS := by
    have h₁ := (valS z₀ hzS).2
    have h₂ := (valH z₀ hzH).2
    linarith
  refine ⟨bS - kS, valS, ?_⟩
  intro z hz
  obtain ⟨hd, he⟩ := valH z hz
  exact ⟨hd, he.trans htie⟩

/-- The physical bridge of the positive correction. -/
def placedBridge (f : Word → JSlice) (v q : Word) : Piece :=
  let u := v ++ [Digit.two]
  stdPiece (f q).tEven
    (TileHalfTurnL.eBridgePos u true + CorrectedHeadColumn.evenOff u true false)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true) + outerAff u true false)

set_option maxHeartbeats 400000 in
/-- The actual short correction has one stem, one bridge, and one head. -/
theorem positive_cover (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q) (n : ℕ)
    (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    ∀ z ∈ (outer f u true false).placed,
      z ∈ (placedStem f v).placed ∨ z ∈ (placedBridge f v q).placed ∨
        z ∈ (head D f u false true 0).placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let ps := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false
  let P := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0))
  let B := stdPiece (f q).tEven (TileHalfTurnL.eBridgePos u true)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true))
  let H := stdPiece (f v).aOdd (ConnectedAltL.eHeadPos u true 0)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true 0))
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hreg : regsAt u = (some v, some q) := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    simp [regStep, hq]
  have hguard : (!(stripTrailing Digit.three u).isEmpty &&
      (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) = false := by
    simp [CorrectedLQOppTwoNonbaseHead.not_double v hv, u]
  have hbv : below f u v = f v := below_of_lt f _ _ (by simp [u])
  have hbq : below f u q = f q := below_of_lt f _ _
    (lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) (by simp [u]))
  have he : ps = [P, B, H] := by
    dsimp only [ps]
    rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hguard]
    simp [P, B, H, hpre, hcount, hreg, regOdo, hbv, hbq]
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hR := ((hg u hlen).1.2.2.2.2 true false hdef).1
  change RespectsPieces ((f u).lEven true false) ps at hR
  intro z hz
  have hlocal : z - O ∈ ((f u).lEven true false).dom := by
    exact (LTransport.mem_placed_std _ _ _ _).1 hz
  rw [hR.1, he, JointGlue.mem_pieceUnion] at hlocal
  obtain ⟨p, hp, hz'⟩ := hlocal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · left
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz'
    apply (LTransport.mem_placed_std _ _ _ _).2
    change z - (ConnectedAltL.eStemPos u true 0 + O) ∈ (f v).tOdd.dom
    have heq : z - (ConnectedAltL.eStemPos u true 0 + O) =
        z - O - ConnectedAltL.eStemPos u true 0 := by abel
    rw [heq]
    exact h
  · right; left
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz'
    apply (LTransport.mem_placed_std _ _ _ _).2
    change z - (TileHalfTurnL.eBridgePos u true + O) ∈ (f q).tEven.dom
    have heq : z - (TileHalfTurnL.eBridgePos u true + O) =
        z - O - TileHalfTurnL.eBridgePos u true := by abel
    rw [heq]
    exact h
  · right; right
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz'
    apply JointRot.mem_placed.mpr
    rw [CorrectedLQOppTwo.head_odo D f v true]
    have hoff : (head D f u false true 0).off = ConnectedAltL.eHeadPos u true 0 + O := by
      rfl
    rw [hoff]
    have heq : z - (ConnectedAltL.eHeadPos u true 0 + O) =
        z - O - ConnectedAltL.eHeadPos u true 0 := by abel
    rw [heq]
    exact h

set_option maxHeartbeats 400000 in
/-- The positive correction and the opposite child have one value difference
on their entire physical overlap. -/
theorem positive_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let F := pieceVal (outer f u true false)
    let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
      dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z
    ∃ c : ℤ, ∀ z ∈ (outer f u true false).placed,
      z - C ∈ (f u).tEven.dom → F z - G z = c := by
  dsimp only
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  let O := CorrectedHeadColumn.evenOff u true false
  let C := O + CorrectedLQOppStd.oppStd w true
  let F := pieceVal (outer f u true false)
  let G : Site → ℤ := fun z => (f u).tEven.val (z - C) +
    dotS (CorrectedLQOpp.oppAff w true) z
  let H := head D f u false true 0
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  have hu : u.length < w.length := by simp [w]
  have hvlen : v.length < w.length := by simp [w, u]
  have hgood : GoodBelow D f w.length := by simpa [w, u] using hg
  obtain ⟨q, cJG, hq, _, _, _, hQ, hP⟩ :=
    tied_q_p_reading D hS hlS f v hv w.length hgood hu
  obtain ⟨cFJ, hFJS, hFJH⟩ := stem_head_extension D f v q hv hq w.length hgood (by simp [w, u])
  have hcover := positive_cover D f v q hv hq w.length hgood hu
  have hstem := CorrectedLQOppTwoNonbaseStem.placed_stem_opposite_only_q
    D hS f v q hv hq w.length hgood hu
  have hbridge := CorrectedLQOppTwoNonbaseBridge.placed_bridge_disjoint
    D hS f v q hv hq w.length hgood hu true
  have hqv : q.length < v.length := JointInduction.regsAt_lt v q (Or.inr hq)
  have hqdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hgood q (lt_trans hqv hvlen)).1).2, hS]
    rfl
  have hudom : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hgood u hu).1
  obtain ⟨_, _, tile, _⟩ := (hgood v hvlen).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have hadom : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hldom : ((f u).lEven true false).dom = evenLCells u true false := by
    have h := CorrectedDomainsFamily.evenL_dom D hS hB f w hgood u hu hdef true false
    simpa [JointRot.below_of_lt f w u hu] using h
  have hreg : regsAt u = (some v, some q) := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    simp [regStep, hq]
  refine ⟨cFJ + cJG, ?_⟩
  intro z hz ho
  have hl : z - O ∈ evenLCells u true false := by
    rw [← hldom]
    exact (LTransport.mem_placed_std _ _ _ _).1 hz
  have hop : z - O - CorrectedLQOppStd.oppStd w true ∈ evenTile u := by
    have he : z - O - CorrectedLQOppStd.oppStd w true = z - C := by dsimp [C]; abel
    rw [he, ← hudom]
    exact ho
  have hsplit := CorrectedLQOppTwoNonbase.opposite_cover v hv true (z - O) hl hop
  have hregExact : regsAt (v ++ [Digit.two]) = (some v, some q) := hreg
  simp only [CorrectedLQOpp.oppSub, if_true, hregExact, regOdo, domOdo] at hsplit
  have hsplit' : z - (C + q0Off u .q1Plus) ∈ evenTile q ∨
      z - (C + CorrectedLQOppStd2.pSubOff u true) ∈ oddTile v := by
    have hqeq : z - O - CorrectedLQOppStd.oppStd w true - q0Off u .q1Plus =
        z - (C + q0Off u .q1Plus) := by dsimp [C]; abel
    have hpeq : z - O - CorrectedLQOppStd.oppStd w true - CorrectedLQOppStd2.pSubOff u true =
        z - (C + CorrectedLQOppStd2.pSubOff u true) := by dsimp [C]; abel
    change (z - O - CorrectedLQOppStd.oppStd w true - q0Off u .q1Plus ∈ evenTile q ∨
      z - O - CorrectedLQOppStd.oppStd w true - CorrectedLQOppStd2.pSubOff u true ∈ oddTile v) at hsplit
    rwa [hqeq, hpeq] at hsplit
  rcases hcover z hz with hs | hb | hh
  · have hzq := hstem z hs ho
    have hzQ : z ∈ (placedQ f v q).placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      exact hzq
    have h₁ := (hFJS z hs).2
    have h₂ := (hQ z hzQ).2
    change F z - (f u).aEven.val (z - O) = cFJ at h₁
    change (f u).aEven.val (z - O) - G z = cJG at h₂
    linarith
  · exact (hbridge z hb ho).elim
  · have h₁ := hFJH z hh
    change z - O ∈ (f u).aEven.dom ∧ F z - (f u).aEven.val (z - O) = cFJ at h₁
    rcases hsplit' with hqz | hpz
    · have hzQ : z ∈ (placedQ f v q).placed := by
        apply (LTransport.mem_placed_std _ _ _ _).2
        rw [hqdom]
        exact hqz
      have h₂ := (hQ z hzQ).2
      change (f u).aEven.val (z - O) - G z = cJG at h₂
      linarith [h₁.2]
    · have hx : z - H.off ∈ altOddT v := by
        have h := JointRot.mem_placed.mp hh
        rw [show H.odo = (f v).aOdd from CorrectedLQOppTwo.head_odo D f v true, hadom] at h
        exact h
      have coords := (CorrectedLQOppTwoNonbaseHead.head_coordinates D f v).2.1
      change H.off - (C + CorrectedLQOppStd2.pSubOff u true) =
        (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) at coords
      have he : z - (C + CorrectedLQOppStd2.pSubOff u true) =
          (z - H.off) + (H.off - (C + CorrectedLQOppStd2.pSubOff u true)) := by abel
      have ht : (z - H.off) +
          (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) ∈ oddTile v := by
        rw [← coords, ← he]
        exact hpz
      have hside := CorrectedLQOppTwoNonbaseP.head_kept_side v hv (z - H.off) hx ht
      have hzP : z - (placedP f v).off ∈
          placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) := by
        change z - (C + CorrectedLQOppStd2.pSubOff u true) ∈ _
        rw [he, coords]
        exact hside
      have h₂ := hP z hzP h₁.1
      change (f u).aEven.val (z - O) - G z = cJG at h₂
      linarith [h₁.2]

/-- The actual positive short-correction entry is compatible with the
opposite standard even entry. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length) :
    let w := v ++ [Digit.two] ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w)
      (CorrectedLQOppStd.lIdx w true) (CorrectedLQOppStd.oIdx w true) := by
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  let C := CorrectedHeadColumn.evenOff u true false + CorrectedLQOppStd.oppStd w true
  change TileCompatInputs.PairCompat (tOP D f w)
    (CorrectedLQOppStd.lIdx w true) (CorrectedLQOppStd.oIdx w true)
  have hreg : (regsAt w).2 = some w.dropLast := by
    dsimp only [w]
    rw [WeakStepPaper.regsAt_snoc]
    simp [regStep]
  have hL := (CorrectedLAdjacentP.entries D f u true false).1
  have hO := CorrectedLQOppStd.tOP_opp D f w (by simp [w]) (by simp [w]) hreg true
  have hp : (tOP D f w)[CorrectedLQOppStd.lIdx w true]? = some (outer f u true false) := by
    simpa [w, CorrectedLQOppStd.lIdx, outer] using hL
  have hq : (tOP D f w)[CorrectedLQOppStd.oIdx w true]? =
      some (stdPiece (f u).tEven C (CorrectedLQOpp.oppAff w true)) := by
    simpa [w, C, CorrectedLQOppStd.oppOff_eq] using hO
  obtain ⟨c, hc⟩ := positive_comparison D hS hB hlS f v hv hg
  intro P Q hP hQ
  rw [hp, Option.some.injEq] at hP
  rw [hq, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hz hzo _ _
  have hd : z - C ∈ (f u).tEven.dom := (LTransport.mem_placed_std _ _ _ _).1 hzo
  have h := hc z hz hd
  simpa [pieceVal, stdPiece, w, u, C] using h

set_option maxHeartbeats 400000 in
/-- The negative pair is the physical half-turn of the positive pair in
either phase. -/
theorem negative_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length) :
    let w := v ++ [Digit.two] ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w)
      (CorrectedLQOppStd.lIdx w false) (CorrectedLQOppStd.oIdx w false) := by
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  change TileCompatInputs.PairCompat (tOP D f w)
    (CorrectedLQOppStd.lIdx w false) (CorrectedLQOppStd.oIdx w false)
  have hl : u.length < w.length := by simp [w]
  have hvl : v.length < w.length := by simp [w, u]
  have hgW : GoodBelow D f w.length := by simpa [w, u] using hg
  have hgU : GoodBelow D f (u.length + 1) := by simpa [w, u] using hg
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hr1 : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hr : regsAt w = (some v, some u) := by
    rw [show w = u ++ [Digit.three] from rfl, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1]
  have hr2 : (regsAt w).2 = some u := by rw [hr]
  have hdrop : w.dropLast = u := by simp [w]
  have h3 : w.getLast? = some Digit.three := by simp [w]
  have hparent : (parentsAt w).even = (parentsAt u).current .even :=
    (WeakStepAssembly.regsAt_parents w).2 u hr2
  have hcross := TileHalfTurnLRot.lHalfTurn_even_rot D f u hgU hdef false false
  simp only [Bool.not_false] at hcross
  rw [← hparent] at hcross
  have hraw := TileHalfTurnInput.raw_reg_even D hS hA f w.length hgW w u hr2 hl
  obtain ⟨_, _, o25, o34, o43, o52⟩ := TileHalfTurnStd.odd_offs w
  obtain ⟨_, aQQ⟩ := TileHalfTurnStd.odd_affs w
  cases hW : W1Odd w
  · have hlist := (TileHalfTurnCorr.tOP_corr D f w v u hr hvl hl h3).2 hW
    have hp : (tOP D f w)[CorrectedLQOppStd.lIdx w false]? =
        some (stdPiece ((f u).lEven false false) (p0Off w .q1DMinus) (p0Aff w .q1DMinus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.lIdx, hW, hdrop, JointRot.below_of_lt f w u hl]
    have hq : (tOP D f w)[CorrectedLQOppStd.oIdx w false]? =
        some (stdPiece (f u).tEven (p0Off w .q1DPlus) (p0Aff w .q1DPlus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.oIdx, hW]
    have hp' : (tOP D f w)[CorrectedLQOppStd.lIdx w true]? =
        some (stdPiece ((f u).lEven true false) (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.lIdx, hW, hdrop, JointRot.below_of_lt f w u hl]
    have hq' : (tOP D f w)[CorrectedLQOppStd.oIdx w true]? =
        some (stdPiece (f u).tEven (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.oIdx, hW]
    apply CorrectedLQOppFamK0Glue.pairCompat_of_halfturn (tOP D f w)
      (CorrectedLQOppStd.lIdx w false) (CorrectedLQOppStd.oIdx w false)
      (CorrectedLQOppStd.lIdx w true) (CorrectedLQOppStd.oIdx w true)
      _ _ _ _ (TileHalfTurnStd.cOdd ((parentsAt w).current .odd))
      (TileHalfTurnStd.aF ((parentsAt w).current .odd)) hp hq hp' hq'
    · exact TileHalfTurnCorr.cross_pair _ _ _ _ hcross _ _ _ _ _ _ o43 ((add_comm _ _).trans aQQ)
    · exact TileHalfTurnGlue.std_pair _ _ _ hraw _ _ _ _ _ _ o25 aQQ
    · exact positive_pair D hS hB hlS f v hv hg
  · have hlist := (TileHalfTurnCorr.tOP_corr D f w v u hr hvl hl h3).1 hW
    have hp : (tOP D f w)[CorrectedLQOppStd.lIdx w false]? =
        some (stdPiece ((f u).lEven false false) (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.lIdx, hW, hdrop, JointRot.below_of_lt f w u hl]
    have hq : (tOP D f w)[CorrectedLQOppStd.oIdx w false]? =
        some (stdPiece (f u).tEven (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.oIdx, hW]
    have hp' : (tOP D f w)[CorrectedLQOppStd.lIdx w true]? =
        some (stdPiece ((f u).lEven true false) (p0Off w .q1DPlus) (p0Aff w .q1DPlus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.lIdx, hW, hdrop, JointRot.below_of_lt f w u hl]
    have hq' : (tOP D f w)[CorrectedLQOppStd.oIdx w true]? =
        some (stdPiece (f u).tEven (p0Off w .q1DMinus) (p0Aff w .q1DMinus)) := by
      rw [hlist]
      simp [CorrectedLQOppStd.oIdx, hW]
    apply CorrectedLQOppFamK0Glue.pairCompat_of_halfturn (tOP D f w)
      (CorrectedLQOppStd.lIdx w false) (CorrectedLQOppStd.oIdx w false)
      (CorrectedLQOppStd.lIdx w true) (CorrectedLQOppStd.oIdx w true)
      _ _ _ _ (TileHalfTurnStd.cOdd ((parentsAt w).current .odd))
      (TileHalfTurnStd.aF ((parentsAt w).current .odd)) hp hq hp' hq'
    · exact TileHalfTurnCorr.cross_pair _ _ _ _ hcross _ _ _ _ _ _ o52 ((add_comm _ _).trans aQQ)
    · exact TileHalfTurnGlue.std_pair _ _ _ hraw _ _ _ _ _ _ o34 aQQ
    · exact positive_pair D hS hB hlS f v hv hg

/-- Both signs of the opposite pair after a nonbase predecessor and a two. -/
theorem signed_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length) (plus : Bool) :
    let w := v ++ [Digit.two] ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w)
      (CorrectedLQOppStd.lIdx w plus) (CorrectedLQOppStd.oIdx w plus) := by
  cases plus
  · exact negative_pair D hS hA hB hlS f v hv hg
  · exact positive_pair D hS hB hlS f v hv hg

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePair
