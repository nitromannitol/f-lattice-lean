import FLatticePaper.Tiles.CorrectedLQFam
import FLatticePaper.Tiles.CorrectedBaseEnds
import FLatticePaper.Tiles.CorrectedBaseArithmetic
import FLatticePaper.Tiles.CorrectedLQLastHeadSubBand
import FLatticePaper.Tiles.CorrectedLQLastHeadSubArithmetic
import FLatticePaper.Tiles.SwapVacuousV27
import FLatticePaper.Tiles.MarksIn

/-! Offsets of the last alternate head and the adjacent even-tile copies in a two-prefix family. -/

namespace FLatticePaper.Tiles.CorrectedLQLastHeadSub

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily CorrectedLQ CorrectedLQFam

/-- A word with a positive run of twos followed by a run of threes. -/
def word (m k : ℕ) : Word := List.replicate (m + 1) Digit.two ++ List.replicate k Digit.three

/-- Every defined two-prefix word has a positive run of twos followed by threes. -/
theorem word_of (u : Word) (hu : EvenLDefined u)
    (hfam : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two) :
    ∃ m k, u = word m k := by
  obtain ⟨v, s, k, hs, rfl⟩ := hu
  rw [JointRot.strip_of_defined Digit.three s hs v k] at hfam
  have he : s = Digit.two := hfam s (by simp)
  subst s
  have hv : v = List.replicate v.length Digit.two :=
    List.eq_replicate_iff.mpr ⟨rfl, fun d hd => hfam d (by simp [hd])⟩
  refine ⟨v.length, k, ?_⟩
  rw [word, List.replicate_succ', ← hv]

private theorem strip_word (m k : ℕ) :
    stripTrailing Digit.three (word m k) = List.replicate (m + 1) Digit.two := by
  simpa [word, List.replicate_succ', List.append_assoc] using
    JointRot.strip_of_defined Digit.three Digit.two (by decide) (List.replicate m Digit.two) k

private theorem count_word (m k : ℕ) : trailingCount Digit.three (word m k) = k := by
  induction k with
  | zero => simp [word, trailingCount]
  | succ k ih =>
    have hw : word m (k + 1) = word m k ++ [Digit.three] := by
      simp [word, List.replicate_succ', List.append_assoc]
    rw [hw, JointRot.trailingCount_snoc]
    simpa using congrArg Nat.succ ih

private theorem phase_word (m k : ℕ) : W1Odd (word m k) = false := by
  rw [word, JointRot.W1Odd_append_replicate _ _ _ (by decide)]
  simp [W1Odd, phase, List.count_replicate]

/-- The position of the sub-copy in the even tile, for both signs. -/
theorem sub_offset (m k : ℕ) (plus : Bool) :
    q0Off (word m k) (qSub (word m k) plus) =
      if plus then (2 * (m : ℤ) + 2, 6 * (m : ℤ) + 8) else (0, 0) := by
  simp only [qSub, q0Off, phase_word, SurgicalDict.offsetQ0]
  cases plus <;> ext <;>
    simp [vP1, vP2, word,
      JointRot.parents_append_threes, BaseTileProps.parents_two, texV1Odd, texV2] <;> ring

/-- The offset from the last head to its adjacent even-tile copy. -/
theorem adjacent_offset (m k : ℕ) (plus : Bool) :
    adjAlt (word m k ++ [Digit.three]) plus =
      if plus then (-2 - 2 * ((k : ℤ) + 1) * ((m : ℤ) + 2), -2 * (m : ℤ) * (k : ℤ) - 2 * (k : ℤ))
      else (2 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 2), 2 * (m : ℤ) * (k : ℤ) + 2 * (k : ℤ)) := by
  have hp : W1Odd (word m k ++ [Digit.three]) = false := by
    rw [ConnectedAltL.W1Odd_snoc_three, phase_word]
  have hw : word m k ++ [Digit.three] = word m (k + 1) := by
    simp [word, List.replicate_succ', List.append_assoc]
  rw [hw] at hp ⊢
  simp only [adjAlt, hp, SurgicalDict.altShifts, Bool.false_eq_true, if_false]
  cases plus <;> ext <;>
    simp [vP2, vQ1, word,
      JointRot.parents_append_threes, BaseTileProps.parents_two, texV1Even, texV2] <;> ring

set_option maxHeartbeats 400000 in
/-- The last head offset in closed form. -/
theorem last_head_offset (m k : ℕ) (plus : Bool) :
    (JointRot.eHead LCorrecProps.cellData (fun v => LCorrecProps.domOdo (Standard.oddTile v))
      (fun v => LCorrecProps.domOdo (Standard.evenTile v)) (fun v => LCorrecProps.domOdo (LCorrecProps.altOddT v))
      (fun v => LCorrecProps.domOdo (LCorrecProps.altEvenT v)) (word m k) plus (lastIdx (word m k))).off =
      if plus then (-2 * (k : ℤ) - 1, 2 + (2 * (k : ℤ) + 1) * (2 * (m : ℤ) + 3))
      else (2 + 2 * (k : ℤ) * ((m : ℤ) + 2), -2 * (m : ℤ) + 2 * (k : ℤ) * ((m : ℤ) + 1)) := by
  have hl : (List.replicate (m + 1) Digit.two).getLast? = some Digit.two := by
    rw [List.replicate_succ']
    simp
  simp only [JointRot.eHead, lastIdx, strip_word, count_word, JointRot.eK, phase_word, hl,
    evenLInitOff, q0Off, SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  cases plus <;> apply Prod.ext <;>
    simp [evenKCoeff, altOff, SurgicalAlt.coeffOff,
      vP1, vP2, vQ1, vQ2, word, JointRot.parents_append_threes, BaseTileProps.parents_two,
      texV1Odd, texV1Even, texV2] <;> ring

/-- The preceding even tile has these horizontal and vertical periods. -/
theorem preceding_periods (m k : ℕ) :
    let w := word m k
    texV1Even (SiteInduction.curE w) =
      (1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 2), 1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1)) ∧
    texV2 (SiteInduction.curE w) =
      (-2 * ((k : ℤ) + 1), 2 + 2 * ((k : ℤ) + 1) * (2 * (m : ℤ) + 3)) := by
  dsimp only
  constructor <;> ext <;>
    simp [word, SiteInduction.curE, JointRot.parents_append_threes, BaseTileProps.parents_two,
      Parents.current, Parents.combine, texV1Even, texV2] <;> ring

/-- Membership in the preceding sub-copy is exactly its four determinant-band tests. -/
theorem sub_mem_iff (m k : ℕ) (plus : Bool) (y : Site) :
    let u := word m (k + 1)
    let a : Site := (1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 2),
      1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1))
    let b : Site := (-2 * ((k : ℤ) + 1), 2 + 2 * ((k : ℤ) + 1) * (2 * (m : ℤ) + 3))
    y - adjAlt (u ++ [Digit.three]) plus - q0Off u (qSub u plus) ∈ Standard.evenTile u.dropLast ↔
      CorrectedCellsBands.Band a b 0 0
        (y - adjAlt (u ++ [Digit.three]) plus -
          (if plus then (2 * (m : ℤ) + 2, 6 * (m : ℤ) + 8) else (0, 0))) := by
  dsimp only
  have hd : (word m (k + 1)).dropLast = word m k := by
    have hw : word m (k + 1) = word m k ++ [Digit.three] := by
      simp [word, List.replicate_succ', List.append_assoc]
    rw [hw]
    simp
  rw [hd, sub_offset, CorrectedCellsBands.even_band]
  obtain ⟨ha, hb⟩ := preceding_periods m k
  rw [ha, hb]

/-- The last head is a single translate of the base head. -/
theorem last_head_cells (m k : ℕ) (plus : Bool) :
    lastHeadCells (word m k) plus = Standard.shift
      (LCorrecRecursion.headE (List.replicate (m + 1) Digit.two))
      (if plus then (-2 * (k : ℤ) - 1, 2 + (2 * (k : ℤ) + 1) * (2 * (m : ℤ) + 3))
       else (2 + 2 * (k : ℤ) * ((m : ℤ) + 2), -2 * (m : ℤ) + 2 * (k : ℤ) * ((m : ℤ) + 1))) := by
  rw [← last_head_offset m k plus]
  simp only [lastHeadCells, JointFamily.Piece.placed, Standard.shift, JointRot.eHead, strip_word,
    LCorrecRecursion.headE]

/-- The last head consists of two polygons and two exceptional strips in base coordinates. -/
theorem last_head_region (m k : ℕ) (plus : Bool) (y : Site) :
    let z := y - (if plus then (-2 * (k : ℤ) - 1, 2 + (2 * (k : ℤ) + 1) * (2 * (m : ℤ) + 3))
      else (2 + 2 * (k : ℤ) * ((m : ℤ) + 2), -2 * (m : ℤ) + 2 * (k : ℤ) * ((m : ℤ) + 1)))
    let d : ℤ := (m : ℤ) + 2
    let D : ℤ := 2 * d - 1
    y ∈ lastHeadCells (word m k) plus ↔
      (CorrectedCellsBands.Band (D,D-2) (-1,D) 0 0 z ∨
        CorrectedCellsBands.Band (D,D-2) (-1,D) 0 0 (z-(0,D-1))) ∨
      CorrectedBaseEnds.strip d 0 (z-(-1,D)) ∨ CorrectedBaseEnds.strip d 0 (z-(D+1,D-3)) := by
  dsimp only
  rw [last_head_cells, Standard.mem_shift]
  let z := y - (if plus then (-2 * (k : ℤ) - 1, 2 + (2 * (k : ℤ) + 1) * (2 * (m : ℤ) + 3))
      else (2 + 2 * (k : ℤ) * ((m : ℤ) + 2), -2 * (m : ℤ) + 2 * (k : ℤ) * ((m : ℤ) + 1)))
  have hz : z ∈ CorrectedColumnRuns.column
      (LCorrecRecursion.headE (List.replicate (m + 1) Digit.two)) (-1, 2 * ((m : ℤ) + 2) - 1) 0 ↔
      z ∈ LCorrecRecursion.headE (List.replicate (m + 1) Digit.two) := by
    simp [CorrectedColumnRuns.mem_column, show ((0, 0) : Site) = 0 from rfl]
  rw [← hz]
  simpa only [List.replicate_succ'] using CorrectedBaseEnds.two_column m 0 Digit.two (Or.inr rfl) z

private theorem base_head (m : ℕ) :
    LCorrecRecursion.headE (List.replicate (m + 1) Digit.two) =
      LCorrecProps.altOddT (List.replicate m Digit.two) := by
  have hr : (SurgicalWeak.regsAt (List.replicate (m + 1) Digit.two)).1 =
      some (List.replicate m Digit.two) := by
    have h := SwapVacuousV27.regsAt_rep_two_fst [] m
    simpa using h
  simp [LCorrecRecursion.headE, hr, SurgicalWeak.regOdo, LCorrecProps.domOdo]

private theorem word_drop (m k : ℕ) : (word m (k+1)).dropLast = word m k := by
  have hw : word m (k + 1) = word m k ++ [Digit.three] := by
    simp [word, List.replicate_succ', List.append_assoc]
  rw [hw]
  simp

private theorem even_reflect (w : Word) (x : Site) (hx : x ∈ Standard.evenTile w) :
    texV1Even (SiteInduction.curE w) + texV2 (SiteInduction.curE w) + ((1,-1) : Site) - x ∈
      Standard.evenTile w := by
  have hh := MarksIn.halfTurn_evenTile w x hx
  have he : SiteStrings.halfTurn (Standard.evenTile w) x =
      texV1Even (SiteInduction.curE w) + texV2 (SiteInduction.curE w) + ((1,-1) : Site) - x := by
    ext <;> simp [SiteStrings.halfTurn, SiteHullEven.centre_even, texV1Even, texV2]
    all_goals ring
  rw [← he]
  exact hh

private theorem negative (m k : ℕ) (y : Site) (hy : y ∈ lastHeadCells (word m (k+1)) false)
    (hx : y - adjAlt (word m (k+1) ++ [Digit.three]) false ∈ Standard.evenTile (word m (k+1))) :
    y - adjAlt (word m (k+1) ++ [Digit.three]) false ∈ Standard.evenTile (word m k) := by
  let d : ℤ := (m : ℤ)+2
  let n : ℤ := (k : ℤ)+1
  let z : Site := y - (2 + 2 * ((k : ℤ)+1) * ((m : ℤ)+2),
    -2*(m : ℤ)+2*((k : ℤ)+1)*((m : ℤ)+1))
  let x : Site := y - adjAlt (word m (k+1) ++ [Digit.three]) false
  have hz : z ∈ LCorrecProps.altOddT (List.replicate m Digit.two) := by
    rw [last_head_cells, Standard.mem_shift, base_head] at hy
    simpa [z] using hy
  have hmove : x = z - ((2*d, 2*d-4) : Site) := by
    rw [show x = y - adjAlt (word m (k+1) ++ [Digit.three]) false from rfl, adjacent_offset]
    ext <;> simp [z,d] <;> ring
  have hb := CorrectedLQLastHeadSubBand.head_bounds m z hz
  change 0 ≤ (z - ((2*d, 2*d-4) : Site)).2 - (z - ((2*d, 2*d-4) : Site)).1 ∧
    (z - ((2*d, 2*d-4) : Site)).2 - (z - ((2*d, 2*d-4) : Site)).1 ≤ 4*d+2 ∧
    0 ≤ 2*d*(z - ((2*d, 2*d-4) : Site)).2 - (2*d-2)*(z - ((2*d, 2*d-4) : Site)).1 ∧
    2*d*(z - ((2*d, 2*d-4) : Site)).2 - (2*d-2)*(z - ((2*d, 2*d-4) : Site)).1 ≤ 8*d^2-2 ∧
    (z - ((2*d, 2*d-4) : Site)).1 ≤ 0 ∧
    (2*d-1)*(z - ((2*d, 2*d-4) : Site)).1 + (z - ((2*d, 2*d-4) : Site)).2 ≤ 2*d-2 ∧
    ((z - ((2*d, 2*d-4) : Site)).1 ≤ -3 →
      (2*d-1)*(z - ((2*d, 2*d-4) : Site)).1 + (z - ((2*d, 2*d-4) : Site)).2 ≤ 0) at hb
  rw [← hmove] at hb
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have pu : texV1Even (SiteInduction.curE (word m k)) = CorrectedLQLastHeadSubArithmetic.horiz d n := by
    rw [(preceding_periods m k).1]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.horiz,d,n]
    all_goals ring
  have pv : texV2 (SiteInduction.curE (word m k)) = CorrectedLQLastHeadSubArithmetic.vert d n := by
    rw [(preceding_periods m k).2]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.vert,d,n]
    all_goals ring_nf
    all_goals simp
  have qu : texV1Even (SiteInduction.curE (word m (k+1))) = CorrectedLQLastHeadSubArithmetic.horiz d (n+1) := by
    rw [(preceding_periods m (k+1)).1]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.horiz,d,n]
    all_goals ring
  have qv : texV2 (SiteInduction.curE (word m (k+1))) = CorrectedLQLastHeadSubArithmetic.vert d (n+1) := by
    rw [(preceding_periods m (k+1)).2]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.vert,d,n]
    all_goals ring_nf
    all_goals simp
  have hf : CorrectedCellsBands.Band (CorrectedLQLastHeadSubArithmetic.horiz d (n+1))
      (CorrectedLQLastHeadSubArithmetic.vert d (n+1)) 0 0 x := by
    have h := (CorrectedCellsBands.even_band _ x).1 hx
    rwa [qu,qv] at h
  have h := CorrectedLQLastHeadSubArithmetic.band_step d n x.1 x.2 hd hn hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (by simpa using hf)
  apply (CorrectedCellsBands.even_band _ x).2
  rw [pu,pv]
  simpa using h

private theorem positive (m k : ℕ) (y : Site) (hy : y ∈ lastHeadCells (word m (k+1)) true)
    (hx : y - adjAlt (word m (k+1) ++ [Digit.three]) true ∈ Standard.evenTile (word m (k+1))) :
    y - adjAlt (word m (k+1) ++ [Digit.three]) true -
      q0Off (word m (k+1)) (qSub (word m (k+1)) true) ∈ Standard.evenTile (word m k) := by
  let d : ℤ := (m : ℤ)+2
  let n : ℤ := (k : ℤ)+1
  let C : Site := CorrectedLQLastHeadSubArithmetic.horiz d (n+1) +
    CorrectedLQLastHeadSubArithmetic.vert d (n+1) + (1,-1)
  let y' : Site := C-y
  have pu : texV1Even (SiteInduction.curE (word m k)) = CorrectedLQLastHeadSubArithmetic.horiz d n := by
    rw [(preceding_periods m k).1]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.horiz,d,n]
    all_goals ring
  have pv : texV2 (SiteInduction.curE (word m k)) = CorrectedLQLastHeadSubArithmetic.vert d n := by
    rw [(preceding_periods m k).2]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.vert,d,n]
    all_goals ring_nf
    all_goals simp
  have qu : texV1Even (SiteInduction.curE (word m (k+1))) = CorrectedLQLastHeadSubArithmetic.horiz d (n+1) := by
    rw [(preceding_periods m (k+1)).1]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.horiz,d,n]
    all_goals ring
  have qv : texV2 (SiteInduction.curE (word m (k+1))) = CorrectedLQLastHeadSubArithmetic.vert d (n+1) := by
    rw [(preceding_periods m (k+1)).2]
    ext <;> simp [CorrectedLQLastHeadSubArithmetic.vert,d,n]
    all_goals ring_nf
    all_goals simp
  have hhead : y' ∈ lastHeadCells (word m (k+1)) false := by
    rw [last_head_cells, Standard.mem_shift, base_head] at hy ⊢
    simp only [Bool.false_eq_true, if_false, if_true] at hy ⊢
    simp only [Nat.cast_add, Nat.cast_one] at hy ⊢
    have hs := CorrectedLQLastHeadSubBand.head_half_turn m _ hy
    have he : y' - ((2 + 2 * ((k : ℤ)+1) * ((m : ℤ)+2),
        -2*(m : ℤ)+2*((k : ℤ)+1)*((m : ℤ)+1)) : Site) =
      ((2*(m : ℤ)+3, 6*(m : ℤ)+5) : Site) -
        (y - ((-2*((k : ℤ)+1)-1, 2+(2*((k : ℤ)+1)+1)*(2*(m : ℤ)+3)) : Site)) := by
      ext <;> simp [y',C,CorrectedLQLastHeadSubArithmetic.horiz,CorrectedLQLastHeadSubArithmetic.vert,d,n] <;> ring
    rw [he]
    exact hs
  have hfull : y' - adjAlt (word m (k+1) ++ [Digit.three]) false ∈ Standard.evenTile (word m (k+1)) := by
    have hf := even_reflect (word m (k+1)) _ hx
    rw [qu,qv] at hf
    have he : y' - adjAlt (word m (k+1) ++ [Digit.three]) false =
        (CorrectedLQLastHeadSubArithmetic.horiz d (n+1) + CorrectedLQLastHeadSubArithmetic.vert d (n+1) +
          ((1,-1) : Site)) - (y - adjAlt (word m (k+1) ++ [Digit.three]) true) := by
      rw [adjacent_offset,adjacent_offset]
      ext <;> simp [y',C,CorrectedLQLastHeadSubArithmetic.horiz,CorrectedLQLastHeadSubArithmetic.vert,d,n] <;> ring
    rw [he]
    exact hf
  have hneg := negative m k y' hhead hfull
  have href := even_reflect (word m k) _ hneg
  rw [pu,pv] at href
  have he : y - adjAlt (word m (k+1) ++ [Digit.three]) true -
        q0Off (word m (k+1)) (qSub (word m (k+1)) true) =
      (CorrectedLQLastHeadSubArithmetic.horiz d n + CorrectedLQLastHeadSubArithmetic.vert d n +
        ((1,-1) : Site)) - (y' - adjAlt (word m (k+1) ++ [Digit.three]) false) := by
    rw [sub_offset,adjacent_offset,adjacent_offset]
    ext <;> simp [y',C,CorrectedLQLastHeadSubArithmetic.horiz,CorrectedLQLastHeadSubArithmetic.vert,d,n] <;> ring
  rw [he]
  exact href

/-- The last head meets its adjacent even-tile copy within the preceding sub-copy. -/
theorem last_head_sub : CorrectedLQFam.LastHeadSub := by
  intro u hu _ hlast hfam plus y hy hx
  obtain ⟨m,k,rfl⟩ := word_of u hu hfam
  cases k with
  | zero =>
    have h : (word m 0).getLast? = some Digit.two := by simp [word, List.replicate_succ']
    rw [h] at hlast
    cases hlast
  | succ k =>
    rw [word_drop]
    cases plus with
    | false =>
      simpa [sub_offset, show ((0, 0) : Site) = 0 from rfl] using negative m k y hy hx
    | true =>
      exact positive m k y hy hx

end FLatticePaper.Tiles.CorrectedLQLastHeadSub
