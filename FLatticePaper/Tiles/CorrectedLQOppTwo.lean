import FLatticePaper.Tiles.CorrectedLQOppStd0

/-! # The first head of the short correction after `2`

The head of the short even correction after `2` is a placed copy of the
alternate odd odometer at the preceding word. On a non-double prefix the
correction agrees with that copy on the entire head.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwo

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointRot (mem_placed)
open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedHeadHeights (head outer outerAff)

/-- The head after a two uses the alternate odd odometer of the preceding word. -/
theorem head_odo (D : JointData) (f : Word → JSlice) (v : Word) (plus : Bool) :
    (head D f (v ++ [Digit.two]) false plus 0).odo = (f v).aOdd := by
  have hv : v.length < (v ++ [Digit.two]).length := by simp
  change regOdo D.S _ _ (regsAt (stripTrailing Digit.three (v ++ [Digit.two]))).1 true = _
  rw [JointRot.stripTrailing_snoc]
  simp only [reduceCtorEq, if_false, JointRot.regsAt_append_singleton, SurgicalWeak.regStep, regOdo]
  exact congrArg JSlice.aOdd (JointRot.below_of_lt f _ _ hv)

/-- On the first head, the short correction has one normalization of the
placed alternate odd odometer, for either sign. -/
theorem head_value (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length)
    (hn : ¬ IsBase (v ++ [Digit.two] ++ [Digit.three]))
    (hnd : (stripTrailing Digit.three (v ++ [Digit.two])).all (fun d => decide (d = Digit.two)) = false)
    (plus : Bool) :
    ∃ c : ℤ, ∀ z ∈ (head D f (v ++ [Digit.two]) false plus 0).placed,
      pieceVal (outer f (v ++ [Digit.two]) plus false) z =
        pieceVal (head D f (v ++ [Digit.two]) false plus 0) z + c := by
  let u := v ++ [Digit.two]
  have lu : u.length < (u ++ [Digit.three]).length := by simp
  have hv : EvenLDefined u := by
    have h := CorrectedLQ.evenLDefined_dropLast (u ++ [Digit.three]) ⟨hn, by simp⟩
    simpa using h
  have hJ := (hg u lu).1
  have restrict := (hJ.2.2.2.2 plus false hv).1
  let p := JointRot.eHead D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u plus 0
  have member : p ∈ evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
      (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u plus false := by
    rw [JointRot.evenLPieces_split]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨c, hc⟩ := restrict.2 p member
  let o := evenOff u plus false
  have exc : p.exc = ∅ := by
    change (if (!(stripTrailing Digit.three u).isEmpty &&
      (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) && (0 : ℕ) == 0 then _ else ∅) = ∅
    simp [show (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two)) = false from hnd]
  refine ⟨c - dotS p.aff o, ?_⟩
  intro z hz
  have atSite : z - o ∈ p.placed := by
    apply mem_placed.mpr
    have point := mem_placed.mp hz
    change z - (p.off + o) ∈ p.odo.dom at point
    rwa [show z - o - p.off = z - (p.off + o) by abel]
  have value := hc (z - o) atSite (by simp [exc])
  change ((f u).lEven plus false).val (z - o) = _ at value
  change ((f u).lEven plus false).val (z - o) + dotS (outerAff u plus false) z =
    p.odo.val (z - (p.off + o)) + dotS (p.aff + outerAff u plus false) z + (c - dotS p.aff o)
  rw [value, show z - o - p.off = z - (p.off + o) by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Two signed lattice steps compare the first head with a translate of the
preceding alternate odd odometer wherever the intermediate point is present. -/
theorem head_value_two_steps (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (v ++ [Digit.two] ++ [Digit.three]).length)
    (hn : ¬ IsBase (v ++ [Digit.two] ++ [Digit.three]))
    (hnd : (stripTrailing Digit.three (v ++ [Digit.two])).all (fun d => decide (d = Digit.two)) = false)
    (plus s t : Bool) :
    let p := head D f (v ++ [Digit.two]) false plus 0
    let V := if s then texV1Odd ((parentsAt v).current .odd) else -texV1Odd ((parentsAt v).current .odd)
    let W := if t then texV2 ((parentsAt v).current .odd) else -texV2 ((parentsAt v).current .odd)
    let a := if t then offsetA ((parentsAt v).current .odd).num ((parentsAt v).current .odd).den true
      else -offsetA ((parentsAt v).current .odd).num ((parentsAt v).current .odd).den true
    ∃ c : ℤ, ∀ z ∈ p.placed, z - p.off - V ∈ (f v).aOdd.dom →
      z - p.off - V - W ∈ (f v).aOdd.dom →
      pieceVal (outer f (v ++ [Digit.two]) plus false) z -
        ((f v).aOdd.val (z - p.off - V - W) + dotS (p.aff + a) z) = c := by
  dsimp only
  let p := head D f (v ++ [Digit.two]) false plus 0
  let V := if s then texV1Odd ((parentsAt v).current .odd) else -texV1Odd ((parentsAt v).current .odd)
  let W := if t then texV2 ((parentsAt v).current .odd) else -texV2 ((parentsAt v).current .odd)
  let a := if t then offsetA ((parentsAt v).current .odd).num ((parentsAt v).current .odd).den true
    else -offsetA ((parentsAt v).current .odd).num ((parentsAt v).current .odd).den true
  change ∃ c : ℤ, ∀ z ∈ p.placed, z - p.off - V ∈ (f v).aOdd.dom →
    z - p.off - V - W ∈ (f v).aOdd.dom →
    pieceVal (outer f (v ++ [Digit.two]) plus false) z -
      ((f v).aOdd.val (z - p.off - V - W) + dotS (p.aff + a) z) = c
  have lv : v.length < (v ++ [Digit.two] ++ [Digit.three]).length := by simp
  have lat := (hg v lv).2.2.2.2.2.1
  obtain ⟨c₁, hc₁⟩ := CorrectedLQ.shift_lattice _ _ _ lat.1 s
  obtain ⟨c₂, hc₂⟩ := CorrectedLQ.shift_lattice _ _ _ lat.2 t
  obtain ⟨c₀, hc₀⟩ := head_value D f v hg hn hnd plus
  refine ⟨c₀ + c₁ + c₂ - dotS a (p.off + V), ?_⟩
  intro z hz h₁ h₂
  have h₀ : z - p.off ∈ (f v).aOdd.dom := by
    have h := mem_placed.mp hz
    rwa [show p.odo = (f v).aOdd from head_odo D f v plus] at h
  have e₁ := hc₁ (z - p.off) h₀ h₁
  have e₂ := hc₂ (z - p.off - V) h₁ h₂
  have e₀ := hc₀ z hz
  change pieceVal (outer f (v ++ [Digit.two]) plus false) z = pieceVal p z + c₀ at e₀
  change (f v).aOdd.val (z - p.off) - (f v).aOdd.val (z - p.off - V) -
    dotS (if s then (0 : Site) else -0) (z - p.off) = c₁ at e₁
  change (f v).aOdd.val (z - p.off - V) - (f v).aOdd.val (z - p.off - V - W) -
    dotS a (z - p.off - V) = c₂ at e₂
  have da : dotS a (z - p.off - V) = dotS a z - dotS a (p.off + V) := by
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have db : dotS (p.aff + a) z = dotS p.aff z + dotS a z := by
    simp only [dotS, Prod.fst_add, Prod.snd_add]
    ring
  change pieceVal (outer f (v ++ [Digit.two]) plus false) z =
    p.odo.val (z - p.off) + dotS p.aff z + c₀ at e₀
  rw [show p.odo = (f v).aOdd from head_odo D f v plus] at e₀
  simp only [neg_zero, ite_self, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at e₁
  rw [da] at e₂
  rw [db]
  linarith

end FLatticePaper.Tiles.CorrectedLQOppTwo
