import FLatticePaper.Tiles.LOppAltZeroOneTwosFrame
import FLatticePaper.Tiles.LOppAltZeroTwoGeometry
import FLatticePaper.Tiles.CorrectedLQOppStdAssembly
import FLatticePaper.Tiles.CorrectedLQOppStd0

/-! # The short positive exit-one comparison

The standard opposite comparison transfers to the short part in the
elongated alternate frame with its physical affine factor.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs CorrectedHeadHeights LOppAltZeroTwoGeometry

set_option maxHeartbeats 400000 in
/-- A standard short opposite comparison gives the corresponding comparison
in the elongated alternate frame. -/
theorem short_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.one]) ++ [Digit.three]).length)
    (hpair : let w := (v ++ [Digit.one]) ++ [Digit.three]
      PairCompat (tOP D f w) (CorrectedLQOppStd.lIdx w true)
        (CorrectedLQOppStd.oIdx w true)) :
    let u := v ++ [Digit.one]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  dsimp only
  let u := v ++ [Digit.one]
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
  have hu : u.length < ((v ++ [Digit.one]) ++ [Digit.three]).length := by simp [u]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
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
/-- On the entire short part of the positive correction, the actual
opposite even entry has one difference after a nonempty run of twos. -/
theorem pure_twos_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let u := List.replicate (m + 1) Digit.two ++ [Digit.one]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u])
      cases he
    · have he := h Digit.one (by simp [u])
      cases he
  have hn : ¬ IsBase (u ++ [Digit.three]) := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u])
      cases he
    · have he := h Digit.one (by simp [u])
      cases he
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hpair := CorrectedLQOppStd0.opp_std0 D hS hA hB
    CorrectedLQOppStdAssembly.opp_sub_std f u hg hnb hn hdef (by simp [u]) true
  exact short_comparison D hS hA f v hg hpair

end FLatticePaper.Tiles.LOppAltZeroOneTwosValues
