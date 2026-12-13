import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeTransport

/-! # The positive short correction after threes

The first stem and head use the same normalization, with the affine change
and constant determined at their common point. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositiveFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict ConnectedAltL
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect

/-- The local affine factors of the first positive stem and head. -/
theorem local_affines (m : ℕ) :
    let u := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) = 0 ∧
      TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true 0) = (1, 1 - d) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := word m 0
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) = 0 ∧
    TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true 0) = (1, 1 - d)
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hpre : stripTrailing Digit.three u = u := by rw [hu, JointRot.stripTrailing_snoc]; simp
  have hcount : trailingCount Digit.three u = 0 := by rw [hu, JointRot.trailingCount_snoc]; simp
  have hlast : u.getLast? = some Digit.two := by simp [hu]
  have hphase : W1Odd u = false := CorrectedLQOppStd2ThreeRegisters.phase m 0
  have hvp := BaseTileProps.parents_three (m + 1)
  change parentsAt v = _ at hvp
  constructor
  · simp [TileHalfTurnL.eAffAt, TileHalfTurnL.eStemC, evenLInitAff, q0Aff, hphase,
      altAff, coeffAffine, pairAffine, offsetA]
  · simp only [TileHalfTurnL.eAffAt, TileHalfTurnL.eHeadC, hphase, hcount, hpre, hlast,
      decide_true, evenLInitAff, q0Aff, Bool.false_eq_true, ↓reduceIte, altAff]
    rw [hu, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [d, evenKCoeff, coeffAffine, pairAffine, offsetA,
      Parents.step, Parents.current, Parents.combine]
    all_goals ring

/-- The three pieces of the short positive correction, at their actual
registers and offsets. -/
theorem local_pieces (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let ps := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
      (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false
    stdPiece (f v).tOdd (U d 0) 0 ∈ ps ∧
      stdPiece (f r).tEven 0 (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true)) ∈ ps ∧
      stdPiece (f v).aOdd (((1, -1) : Site) + B d) (1, 1 - d) ∈ ps ∧
      ps = [stdPiece (f v).tOdd (U d 0) 0,
        stdPiece (f r).tEven 0 (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true)),
        stdPiece (f v).aOdd (((1, -1) : Site) + B d) (1, 1 - d)] := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := word m 0
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let ps := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false
  change stdPiece (f v).tOdd (U d 0) 0 ∈ ps ∧
    stdPiece (f r).tEven 0 (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true)) ∈ ps ∧
    stdPiece (f v).aOdd (((1, -1) : Site) + B d) (1, 1 - d) ∈ ps ∧
    ps = [stdPiece (f v).tOdd (U d 0) 0,
      stdPiece (f r).tEven 0 (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true)),
      stdPiece (f v).aOdd (((1, -1) : Site) + B d) (1, 1 - d)]
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hpre : stripTrailing Digit.three u = u := by rw [hu, JointRot.stripTrailing_snoc]; simp
  have hcount : trailingCount Digit.three u = 0 := by rw [hu, JointRot.trailingCount_snoc]; simp
  have hguard : (!(stripTrailing Digit.three u).isEmpty &&
      (stripTrailing Digit.three u).all (fun t => decide (t = Digit.two))) = false := by
    rw [hpre, hu]
    simp [v]
  have hrv : (regsAt v).2 = some r := by
    dsimp only [v, r]
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    rfl
  have hr1 : (regsAt u).1 = some v := by rw [hu, WeakStepPaper.regsAt_snoc]; rfl
  have hr2 : (regsAt u).2 = some r := by rw [hu, WeakStepPaper.regsAt_snoc]; exact hrv
  have hvlen : v.length < u.length := by rw [hu]; simp
  have hrlen : r.length < u.length := by rw [hu]; simp [v, r]
  have hvbelow : below f u v = f v := JointRot.below_of_lt f u v hvlen
  have hrbelow : below f u r = f r := JointRot.below_of_lt f u r hrlen
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
  change eStemPos u true 0 = U d 0 - ((0 : ℤ) : ℤ) • A d ∧
    TileHalfTurnL.eBridgePos u true = 0 ∧
    eHeadPos u true 0 = ((1, -1) : Site) + ((0 : ℤ) + 1) • B d ∧ _ at hoff
  simp only [zero_smul, sub_zero, zero_add, one_smul] at hoff
  have ha := local_affines m
  change TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) = 0 ∧
    TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true 0) = (1, 1 - d) at ha
  dsimp only [ps]
  rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hguard]
  simp [hpre, hcount, hr1, hr2, regOdo, hvbelow, hrbelow, hoff.1, hoff.2.1, hoff.2.2.1, ha.1, ha.2]

/-- On its actual first stem and head the short correction has one stem
constant and the contact-determined head increment. -/
theorem local_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let u := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let h := ((1, -1) : Site) + B d
    ∃ c : ℤ,
      (∀ z ∈ (f v).tOdd.dom, z + U d 0 ∈ ((f u).lEven true false).dom ∧
        ((f u).lEven true false).val (z + U d 0) = paperLadderValue d z + c) ∧
      (∀ z ∈ (f v).aOdd.dom, z + h ∈ ((f u).lEven true false).dom ∧
        ((f u).lEven true false).val (z + h) = paperLadderAltValue d (z - (1, 1)) +
          dotS (1, 1 - d) (z + h) + (c + (d * (d - 1) / 2 - 1))) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := word m 0
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let h : Site := ((1, -1) : Site) + B d
  let ps := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false
  let pS := stdPiece (f v).tOdd (U d 0) 0
  let pH := stdPiece (f v).aOdd h ((1, 1 - d) : Site)
  change ∃ c : ℤ,
    (∀ z ∈ (f v).tOdd.dom, z + U d 0 ∈ ((f u).lEven true false).dom ∧
      ((f u).lEven true false).val (z + U d 0) = paperLadderValue d z + c) ∧
    (∀ z ∈ (f v).aOdd.dom, z + h ∈ ((f u).lEven true false).dom ∧
      ((f u).lEven true false).val (z + h) = paperLadderAltValue d (z - (1, 1)) +
        dotS (1, 1 - d) (z + h) + (c + (d * (d - 1) / 2 - 1)))
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hlu : u.length < n := by rw [hu]; simp [v]; omega
  have hdef : EvenLDefined u := by
    refine ⟨v, Digit.two, 0, by decide, ?_⟩
    simp [hu]
  have hR := (((hg u hlu).1.2.2.2).2 true false hdef).1
  change RespectsPieces ((f u).lEven true false) ps at hR
  have hp := local_pieces D f m
  change pS ∈ ps ∧ _ ∧ pH ∈ ps ∧ _ at hp
  obtain ⟨cS, hcS⟩ := hR.2 pS hp.1
  obtain ⟨cH, hcH⟩ := hR.2 pH hp.2.2.1
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hpd : (f v).tOdd.dom = ladderF d := hb.1
  have hpv : ∀ z ∈ (f v).tOdd.dom, (f v).tOdd.val z = paperLadderValue d z := hb.2.1
  have had : ∀ z : Site, z ∈ (f v).aOdd.dom ↔ z - (1, 1) ∈ paperLadderAltTile d := hb.2.2.2.2.1
  have hav : ∀ z ∈ (f v).aOdd.dom, (f v).aOdd.val z = paperLadderAltValue d (z - (1, 1)) :=
    hb.2.2.2.2.2
  have evalS : ∀ z ∈ (f v).tOdd.dom, z + U d 0 ∈ ((f u).lEven true false).dom ∧
      ((f u).lEven true false).val (z + U d 0) = paperLadderValue d z + cS := by
    intro z hz
    have hplaced : z + U d 0 ∈ pS.placed := by
      change z + U d 0 ∈ (stdPiece (f v).tOdd (U d 0) 0).placed
      apply (LTransport.mem_placed_std _ _ _ _).2
      simpa using hz
    have hdom : z + U d 0 ∈ ((f u).lEven true false).dom := by
      rw [hR.1]
      exact JointGlue.mem_pieceUnion.2 ⟨pS, hp.1, hplaced⟩
    have hv := hcS _ hplaced (by simp [pS, stdPiece])
    change ((f u).lEven true false).val (z + U d 0) =
      (f v).tOdd.val (z + U d 0 - U d 0) + dotS 0 (z + U d 0) + cS at hv
    simp only [add_sub_cancel_right, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hv
    rw [hpv z hz] at hv
    exact ⟨hdom, hv⟩
  have evalH : ∀ z ∈ (f v).aOdd.dom, z + h ∈ ((f u).lEven true false).dom ∧
      ((f u).lEven true false).val (z + h) = paperLadderAltValue d (z - (1, 1)) +
        dotS (1, 1 - d) (z + h) + cH := by
    intro z hz
    have hplaced : z + h ∈ pH.placed := by
      change z + h ∈ (stdPiece (f v).aOdd h (1, 1 - d)).placed
      apply (LTransport.mem_placed_std _ _ _ _).2
      simpa using hz
    have hdom : z + h ∈ ((f u).lEven true false).dom := by
      rw [hR.1]
      exact JointGlue.mem_pieceUnion.2 ⟨pH, hp.2.2.1, hplaced⟩
    have hv := hcH _ hplaced (by simp [pH, stdPiece])
    change ((f u).lEven true false).val (z + h) =
      (f v).aOdd.val (z + h - h) + dotS (1, 1 - d) (z + h) + cH at hv
    simp only [add_sub_cancel_right] at hv
    rw [hav z hz] at hv
    exact ⟨hdom, hv⟩
  have hc := CorrectedLQOppTwoBaseThreeValues.contact_sites d hd
  have hzS : ((2, d + 1) : Site) ∈ (f v).tOdd.dom := by rw [hpd]; exact hc.2.2.1
  have hchart : ((2 * d - 2, 1) : Site) ∈ paperLadderAltTile d :=
    (PaperAltDomains.ladderAltF_iff d (by omega) _).1 hc.2.2.2.1
  have hzH : ((2 * d - 1, 2) : Site) ∈ (f v).aOdd.dom := by
    apply (had _).2
    have he : ((2 * d - 1, 2) : Site) - (1, 1) = (2 * d - 2, 1) := by
      apply Prod.ext
      all_goals simp
      all_goals ring
    rwa [he]
  have hs := (evalS (2, d + 1) hzS).2
  have hh := (evalH (2 * d - 1, 2) hzH).2
  have heS : ((2, d + 1) : Site) + U d 0 = (d + 1, d + 2) := hc.2.2.2.2.2.1.symm
  have heH : ((2 * d - 1, 2) : Site) + h = (d + 1, d + 2) := by
    apply Prod.ext <;> simp [h, B] <;> ring
  have heChart : ((2 * d - 1, 2) : Site) - (1, 1) = (2 * d - 2, 1) := by
    apply Prod.ext
    all_goals simp
    all_goals ring
  rw [heS] at hs
  rw [heH, heChart] at hh
  simp only [dotS] at hh
  have ht := (CorrectedLQOppTwoBaseThreeValues.contact_increments d hd).2
  have htie : cH = cS + (d * (d - 1) / 2 - 1) := by linarith
  refine ⟨cS, evalS, ?_⟩
  intro z hz
  obtain ⟨hmem, hval⟩ := evalH z hz
  rw [htie] at hval
  exact ⟨hmem, hval⟩

/-- Every point of the short positive correction belongs to the first stem,
the bridge, or the first head. -/
theorem local_cover (D : JointData) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 2 < n) (y : Site) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    y ∈ ((f u).lEven true false).dom →
      y - U d 0 ∈ (f v).tOdd.dom ∨ y ∈ (f r).tEven.dom ∨
        y - (((1, -1) : Site) + B d) ∈ (f v).aOdd.dom := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := word m 0
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let h : Site := ((1, -1) : Site) + B d
  let ps := evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false
  let pS := stdPiece (f v).tOdd (U d 0) 0
  let pB := stdPiece (f r).tEven 0 (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true))
  let pH := stdPiece (f v).aOdd h ((1, 1 - d) : Site)
  change y ∈ ((f u).lEven true false).dom → y - U d 0 ∈ (f v).tOdd.dom ∨
    y ∈ (f r).tEven.dom ∨ y - h ∈ (f v).aOdd.dom
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hlu : u.length < n := by rw [hu]; simp [v]; omega
  have hdef : EvenLDefined u := by
    refine ⟨v, Digit.two, 0, by decide, ?_⟩
    simp [hu]
  have hR := (((hg u hlu).1.2.2.2).2 true false hdef).1
  change RespectsPieces ((f u).lEven true false) ps at hR
  have hp := local_pieces D f m
  change pS ∈ ps ∧ pB ∈ ps ∧ pH ∈ ps ∧ ps = [pS, pB, pH] at hp
  intro hy
  rw [hR.1, hp.2.2.2, JointGlue.mem_pieceUnion] at hy
  obtain ⟨p, hp, hy⟩ := hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · left
    exact (LTransport.mem_placed_std _ _ _ _).1 hy
  · right; left
    have h := (LTransport.mem_placed_std _ _ _ _).1 hy
    simpa only [sub_zero] using h
  · right; right
    exact (LTransport.mem_placed_std _ _ _ _).1 hy

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositiveFrame
