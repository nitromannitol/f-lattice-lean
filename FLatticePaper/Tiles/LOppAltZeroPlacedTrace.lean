import FLatticePaper.Tiles.LOppAltZeroContact
import FLatticePaper.Tiles.MixedCompatEdges
import FLatticePaper.Tiles.SurgicalAffineChain

/-! # The placed top trace at an alternate zero-run exit

The standard opposite copy has an affine top trace in its rotated frame.
The formula retains the quarter-turn correction and the affine factor of the
actual entry of the even alternate decomposition. -/

namespace FLatticePaper.Tiles.LOppAltZeroPlacedTrace

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SiteStrings
open MixedCompatEdges

/-- The top trace of an inherited odd standard tile. -/
theorem odd_top_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (w : Word) (n : ℕ) (hg : GoodBelow D f n) (hw : w.length < n) :
    ∃ K : ℤ, ∀ x ∈ (f w).tOdd.dom,
      edge (hWordOf w false) (hWordOf (swapW w) true)
        (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .hMinus x →
      (f w).tOdd.val x = dotS ((fracOdd w).num, -(fracOdd w).den) x + K := by
  have hr : (swapW w).length < n := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < n) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have res (k : Word) (hk : k.length < n) :=
    WeakStepAssembly.slice_respects D f k (hg k hk).1
  have ht : ∃ K : ℤ, ∀ x ∈ (f w).tOdd.dom,
      edge (hWordOf w false) (hWordOf (swapW w) true)
        (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .hMinus x →
      (f w).tOdd.val x -
        edgeHeight (texV1Odd (fracOdd w)) ((fracOdd w).num, -(fracOdd w).den) .hMinus x = K := by
    exact four_edges _ _ _ _ _ _ _ _ _
      (hWordOf_head_last w false).1 (hWordOf_head_last w false).2
      (hWordOf_head_last (swapW w) true).1 (hWordOf_head_last (swapW w) true).2
      (res w hw).1 (res (swapW w) hr).2 (sl w hw).1 (sl (swapW w) hr).2.1
      (hg w hw).2.2.1.2.2.1 (hg w hw).2.2.2.1.1 .hMinus
  obtain ⟨K, hK⟩ := ht
  refine ⟨K, fun x hx he => ?_⟩
  have h := hK x hx he
  simp only [edgeHeight] at h
  omega

/-- The opposite standard entry, written in the common quarter-turn chart.
The trace hypothesis names the top walk and includes membership in the
rotated standard tile. The correction `h0` is the one used for rotating the
other copy in the same chart. -/
theorem opposite_top_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (v : Word) (s : Digit) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    let u := v ++ [s]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let c := texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))
    ∃ C : ℤ, (TileStepAssembly.aEP D f w)[2]? = some P ∧
      ∀ x ∈ (f (swapW u)).tOdd.dom,
        edge (hWordOf (swapW u) false) (hWordOf (swapW (swapW u)) true)
          (texV1Odd (fracOdd (swapW u))) (texV2 (fracOdd (swapW u))) .hMinus x →
        mulI x + c + P.off ∈ P.placed ∧
        pieceVal P (mulI x + c + P.off) - h0 x =
          dotS (((fracOdd (swapW u)).num, -(fracOdd (swapW u)).den) +
            JointRot.rotR P.aff) x + C := by
  let u := v ++ [s]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let c := texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))
  have hu : u.length < w.length := by simp [w]
  have hr : (swapW u).length < w.length := by rwa [JointRot.length_swapW]
  have hnb : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v s hn
  have hnbw : ¬ IsBase w := CorrectedLDisjoint.not_base_snoc u Digit.three hnb
  have hr2 : (regsAt w).2 = some u := by
    dsimp [w]
    rw [WeakStepPaper.regsAt_snoc]
    simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hr1⟩, -⟩ := JointRot.regs_some w hnbw
  have hregs : regsAt w = (some u1, some u) := Prod.ext hr1 hr2
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl hr1)
  have hentry : (TileStepAssembly.aEP D f w)[2]? = some P := by
    simpa only [w, P, Bool.false_eq_true, if_false] using
      (CorrectedLQ.aEP_entries D f u u1 hregs hl1 false).2
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have hrot := JointRot.rawRot_of_tileRotation_slopes (f u).tEven (f (swapW u)).tOdd
    (texV1Even (fracEven u)) (hg u hu).2.2.2.1.2.1 (sl u hu).2.1 (sl (swapW u) hr).1
  obtain ⟨R, hR⟩ := hrot
  obtain ⟨K, hK⟩ := odd_top_trace D hS hA f (swapW u) w.length hg hr
  refine ⟨K - R + dotS P.aff (c + P.off), hentry, fun x hx he => ?_⟩
  obtain ⟨hm, hv⟩ := hR x hx
  have ht := hK x hx he
  have hsub : mulI x + c + P.off - P.off = mulI x + c := by abel
  constructor
  · rw [JointRot.mem_placed, hsub]
    exact hm
  · change (f u).tEven.val (mulI x + c + P.off - P.off) +
      dotS P.aff (mulI x + c + P.off) - h0 x = _
    rw [hsub]
    simp only [dotS, mulI, JointRot.rotR, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hv ht ⊢
    linarith only [hv, ht]

end FLatticePaper.Tiles.LOppAltZeroPlacedTrace
