import FLatticePaper.Tiles.LOppAltZeroTwoGeometry
import FLatticePaper.Tiles.CorrectedLQOppAlt
import FLatticePaper.Tiles.CorrectedLQOppTwoInput

/-! # The short part of the alternate opposite pair after a two

The standard opposite comparison transports to the short part of the
elongated alternate correction, including the base predecessor families.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoBaseShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs CorrectedHeadHeights LOppAltZeroTwoGeometry

set_option maxHeartbeats 400000 in
/-- A standard short opposite comparison gives the corresponding comparison
in the elongated alternate frame. -/
theorem short_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (hpair : let w := (v ++ [Digit.two]) ++ [Digit.three]
      PairCompat (tOP D f w) (CorrectedLQOppStd.lIdx w true)
        (CorrectedLQOppStd.oIdx w true)) :
    let u := v ++ [Digit.two]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  dsimp only
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  let Os := CorrectedHeadColumn.evenOff u true false
  let Ol := CorrectedHeadColumn.evenOff u true true
  let As := outerAff u true false
  let Al := outerAff u true true
  let E := CorrectedLQOppStd.oppStd w true
  let C := CorrectedLQ.offQ w false
  let a := CorrectedLQ.affQ w false
  let aS := CorrectedLQOpp.oppAff w true
  let L := outer f u true true
  have hu : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  obtain ⟨δ, hδ⟩ := CorrectedEdges.elong_const D hS hA f _ hg u hu hdef true
  have hreg : (regsAt w).2 = some w.dropLast := by
    dsimp only [w]
    rw [WeakStepPaper.regsAt_snoc]
    simp [regStep]
  have hL := (CorrectedLAdjacentP.entries D f u true false).1
  have hO := CorrectedLQOppStd.tOP_opp D f w (by simp [w]) (by simp [w]) hreg true
  have hp : (tOP D f w)[CorrectedLQOppStd.lIdx w true]? = some (outer f u true false) := by
    simpa [w, CorrectedLQOppStd.lIdx, outer] using hL
  have hq : (tOP D f w)[CorrectedLQOppStd.oIdx w true]? =
      some (stdPiece (f u).tEven (Os + E) aS) := by
    simpa [w, Os, E, aS, CorrectedLQOppStd.oppOff_eq] using hO
  obtain ⟨c, hc⟩ := hpair _ _ hp hq
  have hoff : C = Ol + E := opposite_offset u
  have haff := CorrectedLQOppAlt.rel_aff u true
  change a = Al + (aS - As) at haff
  refine ⟨c + δ + dotS (aS - As) (Os - Ol), ?_⟩
  intro z hz hqz
  let z' := z - Ol + Os
  have hlocal : z' - Os = z - L.off := by dsimp [z', L, outer, Os, Ol, stdPiece]; abel
  have hqeq : z' - (Os + E) = z - C := by rw [hoff]; dsimp [z']; abel
  have hz' : z' ∈ (outer f u true false).placed := by
    apply JointRot.mem_placed.mpr
    change z' - Os ∈ ((f u).lEven true false).dom
    rwa [hlocal]
  have hq' : z' ∈ (stdPiece (f u).tEven (Os + E) aS).placed := by
    apply JointRot.mem_placed.mpr
    change z' - (Os + E) ∈ (f u).tEven.dom
    rwa [hqeq]
  have h := hc z' hz' hq' (by simp [outer, stdPiece]) (by simp [stdPiece])
  have helong := (hδ (z - L.off) hz).2
  change ((f u).lEven true true).val (z - Ol) =
    ((f u).lEven true false).val (z - Ol) + δ at helong
  change pieceVal (outer f u true false) z' -
    ((f u).tEven.val (z' - (Os + E)) + dotS aS z') = c at h
  rw [hqeq] at h
  simp only [pieceVal, outer, stdPiece] at h ⊢
  change ((f u).lEven true false).val (z' - Os) + dotS As z' - _ = _ at h
  change ((f u).lEven true true).val (z - Ol) + dotS Al z -
    ((f u).tEven.val (z - C) + dotS a z) = _
  rw [hlocal] at h
  change ((f u).lEven true false).val (z - Ol) + dotS As z' - _ = _ at h
  rw [helong, haff]
  dsimp [z'] at h ⊢
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    add_mul, sub_mul, mul_sub] at h ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- The short part of the positive alternate comparison after any two. -/
theorem exit_two_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  let u := v ++ [Digit.two]
  have hn : ¬ IsBase (u ++ [Digit.three]) := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.two (by simp [u])
      cases he
    · have he := h Digit.three (by simp [u])
      cases he
  have hpair := CorrectedLQOppTwoInput.opp_two_input D hS hA hB hlS f u hg hn (by simp [u]) true
  exact short_comparison D hS hA f v hg hpair

/-- The short part of the positive alternate comparison after any run of
twos, including the empty predecessor. -/
theorem pure_twos_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j : ℕ)
    (hg : GoodBelow D f ((List.replicate j Digit.two ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := List.replicate j Digit.two ++ [Digit.two]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c :=
  exit_two_short D hS hA hB hlS f (List.replicate j Digit.two) hg

end FLatticePaper.Tiles.LOppAltZeroTwoBaseShort
