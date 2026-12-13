import FLatticePaper.Tiles.LOppAltZeroTwoBaseHead

/-! # A common contact for the pure-two alternate opposite pair

The first and added heads meet the opposite even copy at one explicit site.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoBaseContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- The two heads and the actual opposite Q copy share the specified site. -/
theorem contact (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate m Digit.two ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := List.replicate (m + 1) Digit.two
    let z : Site := (2 * ((m : ℤ) + 1) + 1, 4 * ((m : ℤ) + 1) + 1)
    z ∈ (head D f u true true 0).placed ∧
      z ∈ (head D f u true true 1).placed ∧
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ (f u).tEven.dom := by
  let v : Word := List.replicate m Digit.two
  let u : Word := List.replicate (m + 1) Digit.two
  let z : Site := (2 * ((m : ℤ) + 1) + 1, 4 * ((m : ℤ) + 1) + 1)
  let pO := fun t => (below f u t).tOdd
  let aO := fun t => (below f u t).aOdd
  let aE := fun t => (below f u t).aEven
  have hg' : GoodBelow D f (m + 2) := by simpa [List.length_append] using hg
  have hu : u.length < m + 2 := by simp [u]
  have hv : v.length < m + 2 := by simp [v]
  have hbu : IsBase u := Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hbv : IsBase v := Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hPB := SwapBaseTiles.base_tiles_paper D hS f (m + 2) hg' u hu hbu
  have hAlt : PaperAltBaseCond v (aO v) (aE v) := by
    dsimp [aO, aE, u, v]
    rw [EvenBaseK0Unfold.below_two]
    exact ConnectedL.base_alt_cond D hA f _ (hg' v hv).1 hbv
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hchart0 : (z.1, z.2 - 1) ∈ paperNearStairAltTile (2 * (m : ℤ) + 3) := by
    rw [EvenPlusPairs.mem_altTile_explicit]
    dsimp [z]
    omega
  have hchart1 : (z.1 + 1, z.2 - 2 * (m : ℤ) - 4) ∈
      paperNearStairAltTile (2 * (m : ℤ) + 3) := by
    rw [EvenPlusPairs.mem_altTile_explicit]
    dsimp [z]
    omega
  have hp3 : z ∈ (EvenPlusBase.PP3 pO aO m).placed :=
    (EvenPlusBase.PP3_placed pO aO aE m hAlt z).2 hchart0
  have hp4 : z ∈ (EvenPlusBase.PP4 aO m).placed :=
    (EvenPlusBase.PP4_placed aO aE m hAlt z).2 hchart1
  have hodo : (head D f u true true 0).odo = (EvenPlusBase.PP3 pO aO m).odo := by
    change (JointRot.eHead D.S pO (fun t => (below f u t).tEven) aO aE u true 0).odo = _
    have he : (JointRot.eHead D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
        aO aE u true 0).odo =
        (JointRot.eHead D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
          aO aE u true 1).odo := by rfl
    rw [he, HeadQPlusHead.eHead_two_plus]
    rfl
  have hP : vP2 u = ((-1 : ℤ), 2 * (m : ℤ) + 3) := by
    simpa [u, LOppPureTwoGeometry.word, LBaseHeads.twos, LOppPureTwoGeometry.B] using
      (LOppPureTwoGeometry.word_periods m 0).2.1
  have hstride := (CorrectedHeadHeights.stride D f u true true 1).1
  simp only [if_true, Nat.cast_one, one_smul] at hstride
  have hstrip : stripTrailing Digit.three u = u := by
    rw [show u = List.replicate m Digit.two ++ [Digit.two] from List.replicate_succ']
    simp [JointRot.stripTrailing_snoc]
  change (head D f u true true 1).off = (head D f u true true 0).off +
    vP2 (stripTrailing Digit.three u) at hstride
  rw [hstrip, hP] at hstride
  rw [LOppAltZeroTwoBaseHead.added_head D f m] at hstride
  have hoff : (head D f u true true 0).off = ((0 : ℤ), (2 : ℤ)) := by
    have hx := congrArg Prod.fst hstride
    have hy := congrArg Prod.snd hstride
    simp [EvenPlusBase.PP4] at hx hy
    apply Prod.ext <;> simp <;> omega
  have hfirst : z ∈ (head D f u true true 0).placed := by
    apply JointRot.mem_placed.mpr
    have hp := (EvenPlusBase.placed_iff (EvenPlusBase.PP3 pO aO m) z).1 hp3
    rw [hodo, hoff]
    exact hp
  have hsecond : z ∈ (head D f u true true 1).placed := by
    rw [LOppAltZeroTwoBaseHead.added_head D f m]
    exact hp4
  have hq : z ∈ (HeadQPieces.hqPiece (m + 1) (f u).tEven false).placed := by
    apply (HeadQPieces.hq_placed m (f u).tOdd (f u).tEven hPB false z).2
    rw [HeadQPieces.hqOffQ_minus]
    have he : z - ((2 * ((m + 1 : ℕ) : ℤ) + 1, 4 * ((m + 1 : ℕ) : ℤ) + 1) : Site) +
        ((0 : ℤ), (1 : ℤ)) = (0, 1) := by ext <;> simp [z]
    rw [he]
    rw [HeadQRegion.mem_nladderF_explicit]
    push_cast
    simp; omega
  have hqeq : HeadQPieces.hqPiece (m + 1) (f u).tEven false =
      stdPiece (f u).tEven (CorrectedLQ.offQ (u ++ [Digit.three]) false)
        (CorrectedLQ.affQ (u ++ [Digit.three]) false) := rfl
  rw [hqeq] at hq
  exact ⟨hfirst, hsecond, JointRot.mem_placed.mp hq⟩

end FLatticePaper.Tiles.LOppAltZeroTwoBaseContact
