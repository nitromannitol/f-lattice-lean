import FLatticePaper.Tiles.LOppAltZeroTwoThirdTransport

/-! # The short comparison on the first elongated head

The first positive elongated head belongs to the short correction in the
same local frame. This transports a short-part comparison to entry three.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThirdShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoThirdTransport

/-- The first elongated head lies in the short correction at the same local
coordinate. -/
theorem first_head_in_short (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let L := outer f u true true
    ∀ z ∈ (head D f u true true 0).placed, z - L.off ∈ ((f u).lEven true false).dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let L := outer f u true true
  let H := head D f u true true 0
  let P := JointRot.eHead D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
    (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true 0
  change ∀ z ∈ H.placed, z - L.off ∈ ((f u).lEven true false).dom
  have hlu : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hR := ((hg u hlu).1.2.2.2.2 true false hdef).1
  have hm : P ∈ evenLPieces D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
      (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true false := by
    dsimp only [P]
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by simp [hcount]), rfl⟩
  intro z hz
  have hp : z - L.off ∈ P.placed := by
    apply JointRot.mem_placed.mpr
    have hh := JointRot.mem_placed.mp hz
    change z - (P.off + L.off) ∈ P.odo.dom at hh
    have he : z - L.off - P.off = z - (P.off + L.off) := by abel
    rwa [he]
  rw [hR.1]
  exact JointGlue.mem_pieceUnion.mpr ⟨P, hm, hp⟩

/-- A comparison on the short part supplies the first-head comparison in
the elongated frame, with the same constant. -/
theorem first_head_comparison (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (hshort : let u := v ++ [Digit.two]
      let L := outer f u true true
      let Q := stdPiece (f u).tEven (CorrectedLQ.offQ (u ++ [Digit.three]) false)
        (CorrectedLQ.affQ (u ++ [Digit.three]) false)
      ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom →
        z ∈ Q.placed → pieceVal L z - pieceVal Q z = c) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
      pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  obtain ⟨c, hc⟩ := hshort
  refine ⟨c, ?_⟩
  intro z hz hq
  have hs := first_head_in_short D f v hg z hz
  have hq' : z ∈ (stdPiece (f (v ++ [Digit.two])).tEven
      (CorrectedLQ.offQ ((v ++ [Digit.two]) ++ [Digit.three]) false)
      (CorrectedLQ.affQ ((v ++ [Digit.two]) ++ [Digit.three]) false)).placed := by
    apply JointRot.mem_placed.mpr
    exact hq
  have h := hc z hs hq'
  simpa [pieceVal, stdPiece] using h

/-- The short-part comparison supplies a constant on the entire entry-three
overlap of the added head. -/
theorem third_entry_of_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (hshort : let u := v ++ [Digit.two]
      let L := outer f u true true
      let Q := stdPiece (f u).tEven (CorrectedLQ.offQ (u ++ [Digit.three]) false)
        (CorrectedLQ.affQ (u ++ [Digit.three]) false)
      ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom →
        z ∈ Q.placed → pieceVal L z - pieceVal Q z = c) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ c : ℤ, ∀ z ∈ (head D f u true true 1).placed, z - C ∈ P.placed →
      pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  have hlen : (v ++ [Digit.two]).length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  exact third_entry_comparison D hS hB hlS f v hv _ hg hlen
    (first_head_comparison D f v hg hshort)

end FLatticePaper.Tiles.LOppAltZeroTwoThirdShort
