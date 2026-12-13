import FLatticePaper.Tiles.LOppAltZeroTwoTopContact
import FLatticePaper.Tiles.LOppAltZeroTwoGeometry
import FLatticePaper.Tiles.CorrectedLQOppAlt

/-! # The positive alternate opposite pair after a nonbase two

The short comparison supplies one constant for the elongated correction.
Both added-head donor overlaps use that same constant.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoPositivePair

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights TileStepAssembly TileCompatInputs
open LOppAltZeroTwoGeometry LOppAltZeroTwoHeadCover LOppAltZeroTwoTopContact

set_option maxHeartbeats 400000 in
/-- The elongated positive correction is covered by its short part and its
actual added head. -/
theorem elongated_cover (D : JointData) (f : Word → JSlice) (v : Word) (n : ℕ)
    (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true true
    let L := outer f u true true
    ∀ z ∈ L.placed, z - O ∈ ((f u).lEven true false).dom ∨
      z ∈ (head D f u true true 1).placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true true
  let ps := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true true
  let qs := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false
  let H := fun i : ℕ => JointRot.eHead D.S (fun t => (below f u t).tOdd)
    (fun t => (below f u t).tEven) (fun t => (below f u t).aOdd)
    (fun t => (below f u t).aEven) u true i
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hps : ps = qs ++ [H 1] := by
    dsimp only [ps, qs]
    rw [JointRot.evenLPieces_split, JointRot.evenLPieces_split]
    simp [hcount, H, List.range_succ, List.append_assoc]
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hlong := ((hg u hlen).1.2.2.2.2 true true hdef).1
  have hshort := ((hg u hlen).1.2.2.2.2 true false hdef).1
  change RespectsPieces ((f u).lEven true true) ps at hlong
  change RespectsPieces ((f u).lEven true false) qs at hshort
  intro z hz
  have hzlocal : z - O ∈ ((f u).lEven true true).dom := by
    exact (LTransport.mem_placed_std _ _ _ _).1 hz
  rw [hlong.1, hps, JointGlue.mem_pieceUnion] at hzlocal
  obtain ⟨r, hr, hzr⟩ := hzlocal
  rcases List.mem_append.mp hr with hr | hr
  · left
    rw [hshort.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨r, hr, hzr⟩
  · have heq : r = H 1 := by simpa using hr
    subst r
    right
    apply JointRot.mem_placed.mpr
    have h := JointRot.mem_placed.mp hzr
    change z - O - (H 1).off ∈ (H 1).odo.dom at h
    change z - ((H 1).off + O) ∈ (H 1).odo.dom
    have he : z - ((H 1).off + O) = z - O - (H 1).off := by abel
    rwa [he]

set_option maxHeartbeats 400000 in
/-- The positive elongated correction and the opposite even tile have one
value difference on their entire physical overlap. -/
theorem positive_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z ∈ L.placed, z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  classical
  dsimp only
  let u := v ++ [Digit.two]
  let L := outer f u true true
  let O := CorrectedHeadColumn.evenOff u true true
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
  let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
    (q0Aff u .p1DMinus + aP2 u)
  have hu : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  obtain ⟨q, hq⟩ := (JointRot.regs_some v hv).2
  let Q := stdPiece (f u).tEven C a
  obtain ⟨c, hshort, hthird⟩ :=
    LOppAltZeroTwoPeriodIdentity.entry_three_matches_short D hS hA hB hAnc hlS f v hv hg
  have hc (z : Site) (hz : z - L.off ∈ ((f u).lEven true false).dom)
      (hqz : z - C ∈ (f u).tEven.dom) :
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c :=
    hshort z hz (show z ∈ Q.placed from JointRot.mem_placed.mpr hqz)
  have hfirst (z : Site) (hz : z ∈ (head D f u true true 0).placed)
      (hqz : z - C ∈ (f u).tEven.dom) :
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c :=
    hc z (LOppAltZeroTwoThirdShort.first_head_in_short D f v hg z hz) hqz
  have hthree (z : Site) (hz : z ∈ H.placed) (hp : z - C ∈ P₃.placed) :
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c :=
    hthird z hz hp
  have htwo := remaining_entry_two_matches_short D hS hA hB hAnc hlS f v q hv hq hg c hfirst
  have hcover := elongated_cover D f v _ hg hu
  have hbridge := placed_bridge_disjoint D hS f v q hv hq _ hg hu
  have hhead := added_head_overlap_cover D hS hB f v q hv hq _ hg hu
  refine ⟨c, ?_⟩
  intro z hz hqz
  let R := stdPiece (f q).tEven (TileHalfTurnL.eBridgePos u true + O)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true) + outerAff u true true)
  by_cases hbridgez : z ∈ R.placed
  · exact False.elim (hbridge z hbridgez hqz)
  rcases hcover z hz with hshort | hHz
  · exact hc z hshort hqz
  · rcases hhead z hHz hqz with h₂ | h₃
    · by_cases hshort : z - O ∈ ((f u).lEven true false).dom
      · exact hc z hshort hqz
      · by_cases h₃ : z - C ∈ P₃.placed
        · exact hthree z hHz h₃
        · have hremain : z ∈ LOppAltZeroTwoSecondEntryValues.remainingEntryTwo D f v := by
            change z ∈ H.placed ∧ z - C ∈ P₂.placed ∧
              z - L.off ∉ ((f u).lEven true false).dom ∧ z - C ∉ P₃.placed
            exact ⟨hHz, h₂, hshort, h₃⟩
          exact htwo z hremain
    · exact hthree z hHz h₃

/-- Entries zero and two of the alternate even decomposition are compatible
after a nonbase two. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    PairCompat (aEP D f ((v ++ [Digit.two]) ++ [Digit.three])) 0 2 := by
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  let C := CorrectedLQ.offQ w false
  let a := CorrectedLQ.affQ w false
  have hentries := positive_entries D f v
  obtain ⟨c, hc⟩ := positive_comparison D hS hA hB hAnc hlS f v hv hg
  intro P Q hP hQ
  rw [hentries.1, Option.some.injEq] at hP
  rw [hentries.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hz hqz _ _
  have hdom : z - C ∈ (f u).tEven.dom := JointRot.mem_placed.mp hqz
  have h := hc z hz hdom
  simpa [pieceVal, stdPiece, u, w, C, a] using h

end FLatticePaper.Tiles.LOppAltZeroTwoPositivePair
