import FLatticePaper.Tiles.WeakAltFamilyChoice
import FLatticePaper.Tiles.WeakAltFamilyAuditAdapter
import FLatticePaper.Tiles.WeakAltEvenNodeFromMarks
import FLatticePaper.Tiles.WeakAltOddNodeFromMarks
import FLatticePaper.Tiles.WeakAltOddGlue
import FLatticePaper.Tiles.WeakStandardCornerWitness
import FLatticePaper.Tiles.LCorrectionMinimum
import FLatticePaper.Tiles.CorrectedOddStandardWeak
import FLatticePaper.Tiles.CorrectedEvenStandardFields
import FLatticePaper.Tiles.CorrectedOddAlternateIsWeak
import FLatticePaper.Tiles.CorrectedEvenAlternateIsWeak

/-! The weak alternate witnesses in the same family as the standard and corrected tile odometers. -/

namespace FLatticePaper.Tiles.WeakAltFamilyComposition

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper
open Standard (IsBase swapW)
open SurgicalWeak (regsAt OddNodeP EvenNodeP)
open SurgicalAlt
open SiteStrings (hWordOf vWordOf)
open WeakAltEvenNodeFromMarks WeakAltOddNodeFromMarks WeakAltOddGlue WeakAltSelectedGlue
open WeakStandardWitness WeakStandardCornerWitness

/-- The corrected even weak node uses the actual two standard registers of the family. -/
def CorrectedEvenNodeAt (f : Word → JSlice) (w : Word) (e : PartialOdometer) : Prop :=
  ∃ u1 u2 κ, regsAt w = (some u1, some u2) ∧
    PaperCorrectedEvenNode w u2 e (f u1).tOdd (f u2).tEven κ

/-- The corrected odd weak node uses the actual two standard registers of the family. -/
def CorrectedOddNodeAt (f : Word → JSlice) (w : Word) (o : PartialOdometer) : Prop :=
  ∃ u1 u2 κ, regsAt w = (some u1, some u2) ∧
    PaperCorrectedOddNode w u1 o (f u1).tOdd (f u2).tEven κ

/-- The weak alternate recursion, with the prescribed partials at corrected children
and the two generator comparisons on the same weak odometers. -/
def WeakAlternatePart (g : Word → JSlice) (w : Word) : Prop :=
  let D := paperJointData
  let pO := fun u => (below g w u).tOdd
  let pE := fun u => (below g w u).tEven
  let aO := fun u => (below g w u).aOdd
  let aE := fun u => (below g w u).aEven
  let o := (g w).waOdd
  let e := (g w).waEven
  o.dom = D.altBdry (some w) true ∧ e.dom = D.altBdry (some w) false ∧
  (IsBase w → D.altBase w o e) ∧
  (¬ IsBase w → ¬ CorrectedAfterTwo w → AltOddNodeP D.S o pO pE aO aE w) ∧
  (¬ IsBase w → ¬ CorrectedAfterThree w → AltEvenNodeP D.S e pO pE aO aE w) ∧
  (CorrectedAfterTwo w → CorrectedOddNodeAt (below g w) w o) ∧
  (CorrectedAfterThree w → CorrectedEvenNodeAt (below g w) w e) ∧
  RespectsHalfV (altRevVAnchor D.anc w) (vWordOf w false) o.val ∧
  RespectsHalfH (altFwdHAnchor D.anc w) (hWordOf w true) e.val ∧
  (¬ IsBase w → ¬ CorrectedAfterTwo w →
    RespectsPieces o (tileAltOddPieces D.S pO pE aO aE (fun u => (below g w u).lOdd) w)) ∧
  (¬ IsBase w → ¬ CorrectedAfterThree w →
    RespectsPieces e (tileAltEvenPieces D.S pO pE aO aE (fun u => (below g w u).lEven) w)) ∧
  AltLatticeSelfCompat w o e

/-- The actual origin pieces of the alternate tile fields at a recursive child. -/
def AlternateOriginPieces (g : Word → JSlice) (w : Word) : Prop :=
  AltOriginPiece.HasOriginPiece (g w).aOdd
    (tileAltOddPieces paperJointData.S (fun u => (below g w u).tOdd) (fun u => (below g w u).tEven)
      (fun u => (below g w u).aOdd) (fun u => (below g w u).aEven) (fun u => (below g w u).lOdd) w) ∧
  AltOriginPiece.HasOriginPiece (g w).aEven
    (tileAltEvenPieces paperJointData.S (fun u => (below g w u).tOdd) (fun u => (below g w u).tEven)
      (fun u => (below g w u).aOdd) (fun u => (below g w u).aEven) (fun u => (below g w u).lEven) w)

/-- The corrected tile parents themselves have the weak nodes used in the recursion. -/
def CorrectedTileWeakNodes (g : Word → JSlice) (w : Word) : Prop :=
  let pO := fun u => (below g w u).tOdd
  let pE := fun u => (below g w u).tEven
  (CorrectedAfterThree w → OddNodeP WeakStepPaper.paperS (g w).tOdd pO pE w) ∧
  (CorrectedAfterTwo w → EvenNodeP WeakStepPaper.paperS (g w).tEven pO pE w) ∧
  (CorrectedAfterTwo w → CorrectedOddNodeAt (below g w) w (g w).aOdd) ∧
  (CorrectedAfterThree w → CorrectedEvenNodeAt (below g w) w (g w).aEven)

/-- Both weak lemmas and all standard, alternate and L-corrected tile parts of one family. -/
def PaperJointFamily (g : Word → JSlice) : Prop :=
  ∀ w : Word,
    WeakPart paperJointData (below g w) w (g w).wOdd (g w).wEven ∧
    WeakStandardProperties w (g w).wOdd (g w).wEven ∧
    WeakAlternatePart g w ∧
    TilePart paperJointData (below g w) w (g w).wOdd (g w).wEven (g w).waOdd (g w).waEven
      (g w).tOdd (g w).tEven (g w).aOdd (g w).aEven ∧
    LPart paperJointData (below g w) w (g w).tOdd (g w).tEven (g w).lOdd (g w).lEven ∧
    JointProps g w ∧ CorrectedTileWeakNodes g w ∧ TileOdometerNormalization.Identities g w ∧
    (¬ IsBase w → AlternateOriginPieces g w) ∧
    (∀ plus elong : Bool,
      (OddLDefined w → LCorrectionMinimum.IsMinOfPieces ((g w).lOdd plus elong)
        (LStepAssembly.oddPs paperJointData g w plus elong)) ∧
      (EvenLDefined w → LCorrectionMinimum.IsMinOfPieces ((g w).lEven plus elong)
        (LStepAssembly.evenPs paperJointData g w plus elong))) ∧
    WeakStandardCornerRestrictions w (g w).wOdd (g w).wEven

/-- The corrected even witness at its actual word, with the same constants for all placed pieces. -/
theorem even_at_corrected (f : Word → JSlice) (w : Word)
    (hg : GoodBelow paperJointData f w.length) (hc : CorrectedAfterThree w) :
    ∃ e : PartialOdometer,
      e.dom = paperJointData.altBdry (some w) false ∧ CorrectedEvenNodeAt f w e ∧
      RespectsHalfH (altFwdHAnchor paperJointData.anc w) (hWordOf w true) e.val ∧
      AltLatticeEven w e := by
  obtain ⟨v, d, rfl⟩ := WeakAltStepPaper.eq_snoc w (fun h => hc.1 (Or.inl h))
  have hd : d = Digit.three := by simpa using hc.2
  subst d
  obtain ⟨u1, u2, hr⟩ := WeakStepAssembly.regsAt_nonbase _ hc.1
  obtain ⟨e, κ, hd, hreq, -, hlat, hh⟩ := paper_even_selected_glue f v u1 u2 hc.1 hg hr
  have hn := paper_corrected_even_node_of_required f v u1 u2 hg hc.1 hr κ e.val hreq
  change PaperCorrectedEvenNode (v ++ [Digit.three]) u2
    ⟨SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (v ++ [Digit.three]), e.val⟩
    (f u1).tOdd (f u2).tEven κ at hn
  rw [← hd] at hn
  exact ⟨e, hd, ⟨u1, u2, κ, hr, hn⟩, hh, hlat⟩

/-- The corrected odd witness is the exact pullback of the selected even child at the swapped word. -/
theorem odd_at_corrected (f : Word → JSlice) (w : Word)
    (hg : GoodBelow paperJointData f w.length) (hc : CorrectedAfterTwo w) :
    ∃ o : PartialOdometer,
      o.dom = paperJointData.altBdry (some w) true ∧ CorrectedOddNodeAt f w o ∧
      RespectsHalfV (altRevVAnchor paperJointData.anc w) (vWordOf w false) o.val ∧
      AltLatticeOdd w o := by
  obtain ⟨v, d, rfl⟩ := WeakAltStepPaper.eq_snoc w (fun h => hc.1 (Or.inl h))
  have hd : d = Digit.two := by simpa using hc.2
  subst d
  let w := v ++ [Digit.two]
  let r := swapW v ++ [Digit.three]
  have hrw : r = swapW w := by
    change swapW v ++ [Digit.three] = swapW (v ++ [Digit.two])
    rw [JointRot.swapW_append]
    rfl
  have hwr : swapW r = w := by rw [hrw, JointRot.swapW_swapW']
  have hR : ¬ IsBase r := by
    intro h
    have hs := JointRot.isBase_swapW h
    rw [hwr] at hs
    exact hc.1 hs
  have hgR : GoodBelow paperJointData f r.length := by
    rw [hrw, JointRot.length_swapW]
    exact hg
  obtain ⟨u1, u2, hr⟩ := WeakStepAssembly.regsAt_nonbase r hR
  have hwreg : regsAt w = (some (swapW u2), some (swapW u1)) := by
    rw [← hwr, JointRot.regsAt_swapW, hr]
    rfl
  obtain ⟨e, κ, -, he, hs, -, hL, -, hv⟩ :=
    paper_selected_even_and_odd f (swapW v) u1 u2 hR hgR hr
  obtain ⟨κR, hn⟩ := paper_corrected_odd_node_of_selected f (swapW v) u1 u2
    hgR hR hr e κ he hs
  let o := oddPullback r e
  have hdom : o.dom = paperJointData.altBdry (some w) true := by
    change SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (swapW r) = _
    rw [hwr]
    rfl
  have hnode : CorrectedOddNodeAt f w o := by
    exact ⟨swapW u2, swapW u1, κR, hwreg, hwr ▸ hn⟩
  refine ⟨o, hdom, hnode, ?_, ?_⟩
  · change RespectsHalfV (altRevVAnchor paperJointData.anc w) (vWordOf w false) o.val
    rw [← hwr]
    exact hv
  · change AltLatticeOdd w o
    rw [← hwr]
    exact hL

/-- The choice of corrected weak alternates keeps all of the standard and tile recursion. -/
theorem paper_family_with_weak_alternates (f : Word → JSlice)
    (hf : IsJointFamily paperJointData f)
    (hs : ∀ w, WeakStandardProperties w (f w).wOdd (f w).wEven ∧
      WeakStandardCornerRestrictions w (f w).wOdd (f w).wEven) :
    ∃ g : Word → JSlice, PaperJointFamily g := by
  classical
  have hg (w : Word) : GoodBelow paperJointData f w.length := fun u _ => hf u
  let o (w : Word) :=
    if h : CorrectedAfterTwo w then Classical.choose (odd_at_corrected f w (hg w) h) else (f w).waOdd
  let e (w : Word) :=
    if h : CorrectedAfterThree w then Classical.choose (even_at_corrected f w (hg w) h) else (f w).waEven
  let g := withWeakAlternates f o e
  have ho (w : Word) (h : ¬ CorrectedAfterTwo w) : o w = (f w).waOdd := by simp [o, h]
  have he (w : Word) (h : ¬ CorrectedAfterThree w) : e w = (f w).waEven := by simp [e, h]
  have hop (w : Word) (h : CorrectedAfterTwo w) :
      (o w).dom = paperJointData.altBdry (some w) true ∧ CorrectedOddNodeAt f w (o w) ∧
      RespectsHalfV (altRevVAnchor paperJointData.anc w) (vWordOf w false) (o w).val ∧
      AltLatticeOdd w (o w) := by
    simpa only [o, dif_pos h] using Classical.choose_spec (odd_at_corrected f w (hg w) h)
  have hep (w : Word) (h : CorrectedAfterThree w) :
      (e w).dom = paperJointData.altBdry (some w) false ∧ CorrectedEvenNodeAt f w (e w) ∧
      RespectsHalfH (altFwdHAnchor paperJointData.anc w) (hWordOf w true) (e w).val ∧
      AltLatticeEven w (e w) := by
    simpa only [e, dif_pos h] using Classical.choose_spec (even_at_corrected f w (hg w) h)
  refine ⟨g, fun w => ?_⟩
  have same {α : Type} (get : JSlice → α) (h : ∀ u, get (g u) = get (f u)) :
      (fun u => get (below g w u)) = fun u => get (below f w u) := by
    funext u
    by_cases hu : u.length < w.length <;> simp [below, hu, h]
  have stO := same JSlice.tOdd (fun _ => rfl)
  have stE := same JSlice.tEven (fun _ => rfl)
  have atO := same JSlice.aOdd (fun _ => rfl)
  have atE := same JSlice.aEven (fun _ => rfl)
  have lO := same JSlice.lOdd (fun _ => rfl)
  have lE := same JSlice.lEven (fun _ => rfl)
  obtain ⟨hWeak, hAlt, -, hL⟩ := (hf w).1
  have hn : WeakPart paperJointData (below g w) w (g w).wOdd (g w).wEven := by
    change WeakPart paperJointData (below g w) w (f w).wOdd (f w).wEven
    unfold WeakPart
    rw [stO, stE, lO, lE]
    exact hWeak
  have hl : LPart paperJointData (below g w) w (g w).tOdd (g w).tEven (g w).lOdd (g w).lEven := by
    change LPart paperJointData (below g w) w (f w).tOdd (f w).tEven (f w).lOdd (f w).lEven
    unfold LPart
    rw [stO, stE, atO, atE]
    exact hL
  have hT := tilePart_with_weak_alternates paperJointData f hf o e ho he w
  have hTileWeak : CorrectedTileWeakNodes g w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hc
      change OddNodeP WeakStepPaper.paperS (f w).tOdd (fun u => (below g w u).tOdd)
        (fun u => (below g w u).tEven) w
      rw [stO, stE]
      exact CorrectedOddStandardWeak.corrected_odd_standard_is_weak_of_family f w hf hc
    · intro hc
      change EvenNodeP WeakStepPaper.paperS (f w).tEven (fun u => (below g w u).tOdd)
        (fun u => (below g w u).tEven) w
      rw [stO, stE]
      exact CorrectedEvenStandardFields.corrected_even_standard_is_weak_at f hf w hc
    · intro hc
      obtain ⟨u1, u2, κ, hr, hnode⟩ :=
        CorrectedOddAlternateIsWeak.corrected_odd_tile_is_weak_at f w hf hc
      have hl₁ := regsAt_lt w u1 (Or.inl (show (regsAt w).1 = some u1 by rw [hr]))
      have hl₂ := regsAt_lt w u2 (Or.inr (show (regsAt w).2 = some u2 by rw [hr]))
      refine ⟨u1, u2, κ, hr, ?_⟩
      rw [JointRot.below_of_lt g w u1 hl₁, JointRot.below_of_lt g w u2 hl₂]
      exact hnode
    · intro hc
      obtain ⟨u1, u2, κ, hr, hnode⟩ :=
        CorrectedEvenAlternateIsWeak.corrected_even_tile_is_weak_at f w hf hc
      have hl₁ := regsAt_lt w u1 (Or.inl (show (regsAt w).1 = some u1 by rw [hr]))
      have hl₂ := regsAt_lt w u2 (Or.inr (show (regsAt w).2 = some u2 by rw [hr]))
      refine ⟨u1, u2, κ, hr, ?_⟩
      rw [JointRot.below_of_lt g w u1 hl₁, JointRot.below_of_lt g w u2 hl₂]
      exact hnode
  have hmin (plus elong : Bool) :
      (OddLDefined w → LCorrectionMinimum.IsMinOfPieces ((g w).lOdd plus elong)
        (LStepAssembly.oddPs paperJointData g w plus elong)) ∧
      (EvenLDefined w → LCorrectionMinimum.IsMinOfPieces ((g w).lEven plus elong)
        (LStepAssembly.evenPs paperJointData g w plus elong)) := by
    simp only [LStepAssembly.oddPs, LStepAssembly.evenPs, stO, stE, atO, atE]
    exact LCorrectionMinimum.lcorrection_minimum_of_family f hf w plus elong
  refine ⟨hn, (hs w).1, ?_, hT, hl, (hf w).2, hTileWeak,
    WeakAltFamilyAuditAdapter.identities_with_weak_alternates f hf o e w,
    WeakAltFamilyAuditAdapter.origin_pieces_with_weak_alternates f hf o e w, hmin, (hs w).2⟩
  obtain ⟨hDO, hDE, hBase, hNode, hV, hH, hFullO, hFullE⟩ := hAlt
  have ho' : (o w).dom = paperJointData.altBdry (some w) true ∧
      RespectsHalfV (altRevVAnchor paperJointData.anc w) (vWordOf w false) (o w).val ∧
      AltLatticeOdd w (o w) := by
    by_cases h : CorrectedAfterTwo w
    · exact ⟨(hop w h).1, (hop w h).2.2.1, (hop w h).2.2.2⟩
    · rw [ho w h]
      exact ⟨hDO, hV, (lattice_on_uncorrected_weak_alternate paperJointData f hf w).1 h⟩
  have he' : (e w).dom = paperJointData.altBdry (some w) false ∧
      RespectsHalfH (altFwdHAnchor paperJointData.anc w) (hWordOf w true) (e w).val ∧
      AltLatticeEven w (e w) := by
    by_cases h : CorrectedAfterThree w
    · exact ⟨(hep w h).1, (hep w h).2.2.1, (hep w h).2.2.2⟩
    · rw [he w h]
      exact ⟨hDE, hH, (lattice_on_uncorrected_weak_alternate paperJointData f hf w).2 h⟩
  unfold WeakAlternatePart
  refine ⟨ho'.1, he'.1, ?_, ?_, ?_, ?_, ?_, ho'.2.1, he'.2.1, ?_, ?_, ho'.2.2, he'.2.2⟩
  · intro h
    change paperJointData.altBase w (o w) (e w)
    rw [ho w (fun hc => hc.1 h), he w (fun hc => hc.1 h)]
    exact hBase h
  · intro h hu
    change AltOddNodeP paperJointData.S (o w) (fun u => (below g w u).tOdd)
      (fun u => (below g w u).tEven) (fun u => (below g w u).aOdd) (fun u => (below g w u).aEven) w
    rw [ho w hu, stO, stE, atO, atE]
    exact (hNode h).1
  · intro h hu
    change AltEvenNodeP paperJointData.S (e w) (fun u => (below g w u).tOdd)
      (fun u => (below g w u).tEven) (fun u => (below g w u).aOdd) (fun u => (below g w u).aEven) w
    rw [he w hu, stO, stE, atO, atE]
    exact (hNode h).2
  · intro h
    obtain ⟨u1, u2, κ, hr, hn⟩ := (hop w h).2.1
    have hl₁ := regsAt_lt w u1 (Or.inl (show (regsAt w).1 = some u1 by rw [hr]))
    have hl₂ := regsAt_lt w u2 (Or.inr (show (regsAt w).2 = some u2 by rw [hr]))
    refine ⟨u1, u2, κ, hr, ?_⟩
    rw [JointRot.below_of_lt g w u1 hl₁, JointRot.below_of_lt g w u2 hl₂]
    exact hn
  · intro h
    obtain ⟨u1, u2, κ, hr, hn⟩ := (hep w h).2.1
    have hl₁ := regsAt_lt w u1 (Or.inl (show (regsAt w).1 = some u1 by rw [hr]))
    have hl₂ := regsAt_lt w u2 (Or.inr (show (regsAt w).2 = some u2 by rw [hr]))
    refine ⟨u1, u2, κ, hr, ?_⟩
    rw [JointRot.below_of_lt g w u1 hl₁, JointRot.below_of_lt g w u2 hl₂]
    exact hn
  · intro h hu
    change RespectsPieces (o w) (tileAltOddPieces paperJointData.S
      (fun u => (below g w u).tOdd) (fun u => (below g w u).tEven)
      (fun u => (below g w u).aOdd) (fun u => (below g w u).aEven)
      (fun u => (below g w u).lOdd) w)
    rw [ho w hu, stO, stE, atO, atE, lO]
    exact hFullO h hu
  · intro h hu
    change RespectsPieces (e w) (tileAltEvenPieces paperJointData.S
      (fun u => (below g w u).tOdd) (fun u => (below g w u).tEven)
      (fun u => (below g w u).aOdd) (fun u => (below g w u).aEven)
      (fun u => (below g w u).lEven) w)
    rw [he w hu, stO, stE, atO, atE, lE]
    exact hFullE h hu

/-- The paper family with both weak lemmas is conditional only on corrected tile compatibility. -/
theorem joint_family_paper_with_weak_properties
    (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ g : Word → JSlice, PaperJointFamily g := by
  obtain ⟨f, hf, hs⟩ := joint_family_paper_with_weak_standard_corners hcc
  exact paper_family_with_weak_alternates f hf hs

end FLatticePaper.Tiles.WeakAltFamilyComposition
