import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.SwapBaseTiles
import FLatticePaper.Tiles.LSidesOddV
import FLatticePaper.Tiles.LSidesEvenK
import FLatticePaper.Tiles.ConnectedAltL
import FLatticePaper.Tiles.StandardBaseBridge
import FLatticePaper.Tiles.BaseTileProps

/-! # The even-register value at the required alternate overlap -/

namespace FLatticePaper.Tiles.WeakAltSingletonValue

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper

/-- The prefix beginning with `2` and followed by `k` copies of `3`. -/
def chain (k : ℕ) : Word := [Digit.two] ++ List.replicate k Digit.three

private theorem chain_succ (k : ℕ) : chain (k + 1) = chain k ++ [Digit.three] := by
  simp [chain, List.replicate_succ']

private theorem chain_nonbase (k : ℕ) : ¬ IsBase (chain (k + 1)) := by
  intro h
  rcases h with h | h | h
  · simp [chain] at h
  · have e := h Digit.two (by simp [chain])
    cases e
  · have e := h Digit.three (by simp [chain])
    cases e

private theorem chain_phase (k : ℕ) : W1Odd (chain k) = false := by
  simp [W1Odd, phase, chain, List.count_replicate]

/-- An even-first tile contains its even register at the origin, with zero affine factor. -/
theorem even_origin_copy (D : JointData) (f : Word → JSlice) (n : ℕ)
    (hgood : GoodBelow D f n) (v u : Word) (hvlen : v.length < n)
    (hv : ¬ IsBase v) (hr : (regsAt v).2 = some u) (hphase : W1Odd v = false) :
    ∃ c : ℤ, ∀ z ∈ (f u).tEven.dom,
      z ∈ (f v).tEven.dom ∧ (f v).tEven.val z = (f u).tEven.val z + c := by
  have hu : u.length < v.length := regsAt_lt v u (Or.inr hr)
  have hb : below f v u = f u := by simp [below, hu]
  have hs := (hgood v hvlen).1
  have hR := (hs.2.2.1.2.1 hv).2.1
  have hoff : q0Off v .q1Plus = 0 := by simp [q0Off, SurgicalDict.offsetQ0, hphase]
  have haff : q0Aff v .q1Plus = 0 := (LSidesEvenK.q0Aff_zero v).2
  have hp : (tileEvenPieces D.S (fun t => (below f v t).tOdd) (fun t => (below f v t).tEven)
      (fun t => (below f v t).lOdd) v)[4]? = some (stdPiece (f u).tEven 0 0) := by
    simp [tileEvenPieces, hr, regOdo, hb, hoff, haff]
  obtain ⟨c, hc⟩ := LSidesOddV.placedEqA_of_respects hR hp
  refine ⟨c, fun z hz => ?_⟩
  simpa [dotS] using hc z hz

/-- Both sites lie in the normalized even base tile, with the required difference. -/
theorem base_two_difference (f : Word → JSlice) (n : ℕ)
    (hgood : GoodBelow paperJointData f n) (hn : 1 < n) :
    ((5, 5) : Site) ∈ (f [Digit.two]).tEven.dom ∧
      ((2, 0) : Site) ∈ (f [Digit.two]).tEven.dom ∧
      (f [Digit.two]).tEven.val (5, 5) - (f [Digit.two]).tEven.val (2, 0) = -2 := by
  have hb : IsBase [Digit.two] := Or.inr (Or.inr (by simp))
  have hbase := SwapBaseTiles.base_tiles_paper paperJointData paper_S f n hgood [Digit.two] (by simpa using hn) hb
  have hq := hbase.2.2 1 (by omega) (by simp)
  have hd : (f [Digit.two]).tEven.dom = Standard.nladderN 4 := by simpa using hq.2.2.1
  have h5 : ((5, 5) : Site) ∈ (f [Digit.two]).tEven.dom := by
    rw [hd, Standard.mem_nladderN_iff_paper (by norm_num)]
    norm_num [paperNearLadderTile, paperNearLadderA, paperNearLadderB, paperNearLadderC, paperNearLadderD]
  have h2 : ((2, 0) : Site) ∈ (f [Digit.two]).tEven.dom := by
    rw [hd, Standard.mem_nladderN_iff_paper (by norm_num)]
    norm_num [paperNearLadderTile, paperNearLadderA, paperNearLadderB, paperNearLadderC, paperNearLadderD]
  have hv5 := hq.2.2.2 (5, 5) h5
  have hv2 := hq.2.2.2 (2, 0) h2
  refine ⟨h5, h2, ?_⟩
  norm_num [paperNearLadderValue, paperNearLadderA, paperNearLadderB, Set.indicator_apply] at hv5 hv2
  omega

/-- The actual even-register odometer retains both sites and their value difference along `2 3^k`. -/
theorem chain_difference (f : Word → JSlice) (n : ℕ) (hgood : GoodBelow paperJointData f n)
    (k : ℕ) (hk : (chain k).length < n) :
    ((5, 5) : Site) ∈ (f (chain k)).tEven.dom ∧
      ((2, 0) : Site) ∈ (f (chain k)).tEven.dom ∧
      (f (chain k)).tEven.val (5, 5) - (f (chain k)).tEven.val (2, 0) = -2 := by
  revert hk
  induction k with
  | zero =>
    intro hk
    have hn : 1 < n := by simpa [chain] using hk
    simpa [chain] using base_two_difference f n hgood hn
  | succ k ih =>
    intro hk
    have hk' : (chain k).length < n := by
      rw [chain_succ] at hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      omega
    obtain ⟨h5, h2, hd⟩ := ih hk'
    have hr : (regsAt (chain (k + 1))).2 = some (chain k) := by
      rw [chain_succ]
      exact ConnectedAltL.regs_snoc_three (chain k)
    obtain ⟨c, hc⟩ := even_origin_copy paperJointData f n hgood (chain (k + 1)) (chain k) hk
      (chain_nonbase k) hr (chain_phase (k + 1))
    obtain ⟨hm5, hv5⟩ := hc (5, 5) h5
    obtain ⟨hm2, hv2⟩ := hc (2, 0) h2
    exact ⟨hm5, hm2, by omega⟩

/-- The two required placed values agree at the forward singleton for the actual even register. -/
theorem forward_singleton_agree (f : Word → JSlice) (k : ℕ)
    (hgood : GoodBelow paperJointData f (chain (k + 2)).length)
    (κ0 κ1 : ℤ) (hκ : κ1 - κ0 = 3) :
    ((5, 5) : Site) ∈ (f (chain (k + 1))).tEven.dom ∧
      ((2, 0) : Site) ∈ (f (chain (k + 1))).tEven.dom ∧
      (f (chain (k + 1))).tEven.val (5, 5) + κ0 =
        (f (chain (k + 1))).tEven.val (2, 0) + dotS (1, -2) (5, 5) + κ1 := by
  have hl : (chain (k + 1)).length < (chain (k + 2)).length := by simp [chain]
  obtain ⟨h5, h2, hd⟩ := chain_difference f _ hgood (k + 1) hl
  refine ⟨h5, h2, ?_⟩
  norm_num [dotS]
  omega


/-- The even parent on this branch has denominator minus twice numerator equal to `-1`. -/
theorem chain_parent_even_relation (k : ℕ) :
    (parentsAt (chain k)).even.den - 2 * (parentsAt (chain k)).even.num = -1 := by
  have hp : parentsAt [Digit.two] = ⟨⟨1, 2⟩, ⟨1, 1⟩⟩ := by
    simpa using BaseTileProps.parents_two 1
  rw [chain, JointRot.parents_append_threes, hp]
  simp; ring

/-- The explicit doubling constant and mixed-contact constant give the singleton constant. -/
theorem singleton_constants (k : ℕ) (κ0 κ1 κ3 : ℤ)
    (h03 : κ3 - κ0 = -h0 (-1, 3) - dotS (1, -2) (-1, 3))
    (h13 : κ1 - κ3 = -dotS (1, -2)
      ((4, 2) + texV1Even (parentsAt (chain k)).even)) :
    κ1 - κ0 = 3 := by
  have hq := chain_parent_even_relation k
  norm_num [h0, centeredQuarterTurnCorrection, chooseTwo, dotS] at h03
  simp [dotS, texV1Even] at h13
  omega

/-- The singleton agreement from the explicit doubling and mixed-contact constants. -/
theorem forward_singleton_of_constants (f : Word → JSlice) (k : ℕ)
    (hgood : GoodBelow paperJointData f (chain (k + 2)).length) (κ0 κ1 κ3 : ℤ)
    (h03 : κ3 - κ0 = -h0 (-1, 3) - dotS (1, -2) (-1, 3))
    (h13 : κ1 - κ3 = -dotS (1, -2)
      ((4, 2) + texV1Even (parentsAt (chain (k + 2))).even)) :
    ((5, 5) : Site) ∈ (f (chain (k + 1))).tEven.dom ∧
      ((2, 0) : Site) ∈ (f (chain (k + 1))).tEven.dom ∧
      (f (chain (k + 1))).tEven.val (5, 5) + κ0 =
        (f (chain (k + 1))).tEven.val (2, 0) + dotS (1, -2) (5, 5) + κ1 :=
  forward_singleton_agree f k hgood κ0 κ1 (singleton_constants (k + 2) κ0 κ1 κ3 h03 h13)

end FLatticePaper.Tiles.WeakAltSingletonValue
