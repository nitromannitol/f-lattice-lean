import FLatticePaper.Tiles.LOppAltZeroTwoFirstEven

/-! # The added-head overlap cover

The overlap with the opposite standard even child is covered by its two
remaining odd-register pieces.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoHeadCover

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoHeadSeparation LOppAltZeroTwoEvenSeparation LOppAltZeroTwoFirstEven

set_option maxHeartbeats 400000 in
/-- The added positive head meets the opposite standard even child only in
entries two and three of its standard decomposition. -/
theorem added_head_overlap_cover (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∀ z ∈ H.placed, z - C ∈ (f u).tEven.dom → z - C ∈ P₂.placed ∨ z - C ∈ P₃.placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P₀ := stdPiece (f v).tOdd (q0Off u .p1DPlus) (q0Aff u .p1DPlus)
  let P₁ := stdPiece ((f v).lOdd false false) (q0Off u .p1DPlus + vP2 u)
    (q0Aff u .p1DPlus + aP2 u)
  let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
  let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
    (q0Aff u .p1DMinus + aP2 u)
  let P₄ := stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)
  let P₅ := stdPiece (f q).tEven (q0Off u .q1Minus) (q0Aff u .q1Minus)
  change ∀ z ∈ H.placed, z - C ∈ (f u).tEven.dom → z - C ∈ P₂.placed ∨ z - C ∈ P₃.placed
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hr1 : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hr2 : (regsAt u).2 = some q := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    simpa [regStep] using hq
  have hbv : below f u v = f v := below_of_lt f _ _ (by simp [u])
  have hbq : below f u q = f q := below_of_lt f _ _
    (lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) (by simp [u]))
  have hdrop : u.dropLast = v := by simp [u]
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hlist : TileStepAssembly.tEP D f u = [P₀, P₁, P₂, P₃, P₄, P₅] := by
    simp [TileStepAssembly.tEP, tileEvenPieces, hr1, hr2, regOdo, hbv, hbq,
      hdrop, hlast, P₀, P₁, P₂, P₃, P₄, P₅]
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.1 :
    RespectsPieces (f u).tEven (TileStepAssembly.tEP D f u))
  intro z hh hz
  have hlocal {o : PartialOdometer} {off aff : Site}
      (h : ∀ z ∈ H.placed, z ∉ (stdPiece o (C + off) (a + aff)).placed) :
      z - C ∉ (stdPiece o off aff).placed := by
    intro hz'
    apply h z hh
    apply (LTransport.mem_placed_std _ _ _ _).2
    have hz'' := (LTransport.mem_placed_std _ _ _ _).1 hz'
    have he : z - (C + off) = z - C - off := by abel
    rwa [he]
  have h₀ : z - C ∉ P₀.placed := by
    apply hlocal
    exact (physical_added_head_avoids_first_odd D hS hB f v hv n hg hlen).2
  have h₁ : z - C ∉ P₁.placed := by
    apply hlocal
    simpa only [add_assoc] using
      (physical_added_head_avoids_corrected_odd D hS hB f v hv n hg hlen).2
  have h₄ : z - C ∉ P₄.placed := by
    apply hlocal
    exact (physical_added_head_avoids_first_even D hS hB f v q hv hq n hg hlen).2
  have h₅ : z - C ∉ P₅.placed := by
    apply hlocal
    exact (physical_added_head_avoids_second_even D hS hB f v q hv hq n hg hlen).2
  rw [hR.1] at hz
  change z - C ∈ pieceUnion (TileStepAssembly.tEP D f u) at hz
  rw [hlist, JointGlue.mem_pieceUnion] at hz
  obtain ⟨p, hp, hpz⟩ := hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (h₀ hpz)
  · exact False.elim (h₁ hpz)
  · exact Or.inl hpz
  · exact Or.inr hpz
  · exact False.elim (h₄ hpz)
  · exact False.elim (h₅ hpz)

end FLatticePaper.Tiles.LOppAltZeroTwoHeadCover
