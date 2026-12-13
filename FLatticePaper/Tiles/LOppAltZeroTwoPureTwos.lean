import FLatticePaper.Tiles.LOppAltZeroTwoBaseContact
import FLatticePaper.Tiles.LOppAltZeroTwoSigned

/-! # The alternate opposite pair after a pure-two predecessor

The added head and the short part use the same comparison constant, fixed
at their common point with the opposite even copy.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoPureTwos

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- The positive elongated correction and the opposite even copy have one
value difference after a pure-two predecessor. -/
theorem positive_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate m Digit.two ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := List.replicate m Digit.two ++ [Digit.two]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z ∈ L.placed, z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  let v : Word := List.replicate m Digit.two
  let u := v ++ [Digit.two]
  let L := outer f u true true
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let z0 : Site := (2 * ((m : ℤ) + 1) + 1, 4 * ((m : ℤ) + 1) + 1)
  let Q := HeadQPieces.hqPiece (m + 1) (f u).tEven false
  change ∃ c : ℤ, ∀ z ∈ L.placed, z - C ∈ (f u).tEven.dom →
    pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c
  have hu : u = List.replicate (m + 1) Digit.two := by simp [u, v, List.replicate_succ']
  have hlu : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  have hg' : GoodBelow D f (m + 2) := by simpa [v, List.length_append] using hg
  obtain ⟨c, hc⟩ := LOppAltZeroTwoBaseShort.pure_twos_short D hS hA hB hlS f m hg
  obtain ⟨k, hk⟩ := LOppAltZeroTwoBaseHead.added_head_reading D f v (hg u hlu).1
  obtain ⟨d, hd⟩ := HeadQMinusBase.headQ_minus_two D hS hA f m hg'
  have hd' : ∀ z ∈ (EvenPlusBase.PP4 (fun t => (below f u t).aOdd) m).placed,
      z ∈ Q.placed →
        pieceVal (EvenPlusBase.PP4 (fun t => (below f u t).aOdd) m) z - pieceVal Q z = d := by
    simpa [u, v, Q, List.replicate_succ'] using hd
  have hH : H = EvenPlusBase.PP4 (fun t => (below f u t).aOdd) m := by
    simpa [H, hu] using LOppAltZeroTwoBaseHead.added_head D f m
  have hQ : Q = stdPiece (f u).tEven C a := by
    simp [Q, C, a, u, v, List.replicate_succ', HeadQPieces.hqPiece,
      HeadQPieces.hqWord, HeadQPieces.hqOffQ, HeadQPieces.hqAffQ,
      CorrectedLQ.offQ, CorrectedLQ.affQ]
  have hQplaced (z : Site) (hz : z - C ∈ (f u).tEven.dom) : z ∈ Q.placed := by
    rw [hQ]
    exact JointRot.mem_placed.mpr hz
  obtain ⟨hzero, hone, hqzero⟩ := LOppAltZeroTwoBaseContact.contact D hS hA f m hg
  have hzero' : z0 ∈ (head D f u true true 0).placed := by simpa [z0, hu] using hzero
  have hone' : z0 ∈ H.placed := by simpa [z0, H, hu] using hone
  have hqzero' : z0 - C ∈ (f u).tEven.dom := by simpa [z0, C, hu] using hqzero
  have hshort0 := hc z0 (LOppAltZeroTwoThirdShort.first_head_in_short D f v hg z0 hzero') hqzero'
  have hread0 := hk z0 hone'
  have hcompare0 := hd' z0 (hH ▸ hone') (hQplaced z0 hqzero')
  have hqval0 : pieceVal Q z0 = (f u).tEven.val (z0 - C) + dotS a z0 := by
    simp [hQ, pieceVal, stdPiece]
  have hHval0 : pieceVal H z0 =
      pieceVal (EvenPlusBase.PP4 (fun t => (below f u t).aOdd) m) z0 := by rw [hH]
  have hconstant : d + k = c := by linarith [hshort0, hread0, hcompare0, hqval0, hHval0]
  have hcover := LOppAltZeroTwoPositivePair.elongated_cover D f v _ hg hlu
  refine ⟨c, ?_⟩
  intro z hz hqz
  rcases hcover z hz with hs | hh
  · exact hc z hs hqz
  · have hread := hk z hh
    have hcompare := hd' z (hH ▸ hh) (hQplaced z hqz)
    have hqval : pieceVal Q z = (f u).tEven.val (z - C) + dotS a z := by
      simp [hQ, pieceVal, stdPiece]
    have hHval : pieceVal H z =
        pieceVal (EvenPlusBase.PP4 (fun t => (below f u t).aOdd) m) z := by rw [hH]
    linarith [hread, hcompare, hqval, hHval, hconstant]

/-- The positive alternate entries zero and two are compatible after a
pure-two predecessor, including the empty word. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate m Digit.two ++ [Digit.two]) ++ [Digit.three]).length) :
    PairCompat (aEP D f ((List.replicate m Digit.two ++ [Digit.two]) ++ [Digit.three])) 0 2 := by
  let v : Word := List.replicate m Digit.two
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  have hentries := LOppAltZeroTwoGeometry.positive_entries D f v
  obtain ⟨c, hc⟩ := positive_comparison D hS hA hB hlS f m hg
  intro P Q hP hQ
  rw [hentries.1, Option.some.injEq] at hP
  rw [hentries.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hz hqz _ _
  have hdom : z - C ∈ (f u).tEven.dom := JointRot.mem_placed.mp hqz
  have h := hc z hz hdom
  simpa [pieceVal, stdPiece, u, v, C, a] using h

/-- Both signed alternate opposite comparisons after a pure-two predecessor. -/
theorem signed_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate m Digit.two ++ [Digit.two]) ++ [Digit.three]).length)
    (plus : Bool) :
    PairCompat (aEP D f ((List.replicate m Digit.two ++ [Digit.two]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) :=
  LOppAltZeroTwoSigned.signed_after_two D hS hA f (List.replicate m Digit.two) hg
    (positive_pair D hS hA hB hlS f m hg) plus

end FLatticePaper.Tiles.LOppAltZeroTwoPureTwos
