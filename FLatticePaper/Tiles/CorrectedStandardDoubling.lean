import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.LSidesEven

/-! Weak standard doublings obtained by restricting one corrected child field. -/

namespace FLatticePaper.Tiles.CorrectedStandardDoubling

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily SurgicalWeak
open WeakStepPaper (dblSecondA dblA_respects)

/-- A first partial copy retains the complete marked side up to a constant. -/
theorem first_partial_std_of_field (oddChild sideSign : Bool) (n d : ℤ) (i : Bool)
    (wh wv : BinaryWord) (o : PartialOdometer) (v : Site) (k c : ℤ) (g : Field)
    (hfull : ∀ y ∈ (dblSecondA o v (offsetA n d i) k).dom,
      g y = (dblSecondA o v (offsetA n d i) k).val y)
    (hin : ∀ t ∈ sideString wh wv 0 (DoublingRespect.doublingSide oddChild sideSign),
      ∀ x ∈ tileShape t.1, x + t.2 ∈ o.dom)
    (hside : ∀ t ∈ sideString wh wv 0 (DoublingRespect.doublingSide oddChild sideSign),
      ∀ x ∈ tileShape t.1, g (x + t.2) = o.val (x + t.2) + c) :
    IsWeakDoublingStd oddChild sideSign true n d i wh wv o.dom o.dom v o
      ⟨o.dom ∪ o.dom.image (· + v), g⟩ := by
  let shifted := dblSecondA o v (offsetA n d i) k
  refine ⟨⟨o.dom, g⟩, ?_⟩
  rw [if_pos rfl]
  refine ⟨shifted, k, rfl, ⟨rfl, fun x _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun x _ => rfl, hfull⟩, ?_⟩
  intro t ht
  have hbase := dblA_respects n d i wh wv (DoublingRespect.doublingSide oddChild sideSign) o v k hin t ht
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  have he : slopeOf g ((tileShape t.1).map (· + t.2)) =
      slopeOf o.val ((tileShape t.1).map (· + t.2)) := by
    calc
      slopeOf g ((tileShape t.1).map (· + t.2)) =
          slopeOf (fun x => o.val x + c) ((tileShape t.1).map (· + t.2)) := by
        apply slopeOf_congr
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hside t ht x hx
      _ = slopeOf o.val ((tileShape t.1).map (· + t.2)) := LSidesEven.slopeOf_add_const _ _ _
  change slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) -
    slopeOf g ((tileShape t.1).map (· + t.2)) = _
  rw [he]
  exact hbase.2.2

/-- A second partial copy retains the translated marked side up to a constant. -/
theorem second_partial_std_of_field (oddChild sideSign : Bool) (n d : ℤ) (i : Bool)
    (wh wv : BinaryWord) (o : PartialOdometer) (v : Site) (k c : ℤ) (g : Field)
    (hfull : ∀ y ∈ o.dom, g y = o.val y)
    (hin : ∀ t ∈ sideString wh wv 0 (DoublingRespect.doublingSide oddChild sideSign),
      ∀ x ∈ tileShape t.1, x + t.2 ∈ o.dom)
    (hside : ∀ t ∈ sideString wh wv 0 (DoublingRespect.doublingSide oddChild sideSign),
      ∀ x ∈ tileShape t.1, g (x + (t.2 + v)) =
        (dblSecondA o v (offsetA n d i) k).val (x + (t.2 + v)) + c) :
    IsWeakDoublingStd oddChild sideSign false n d i wh wv o.dom o.dom v o
      ⟨o.dom ∪ o.dom.image (· + v), g⟩ := by
  let shifted := dblSecondA o v (offsetA n d i) k
  refine ⟨⟨o.dom.image (· + v), g⟩, ?_⟩
  rw [if_neg Bool.false_ne_true]
  refine ⟨⟨rfl, rfl, rfl, hfull, fun x _ => rfl⟩, ?_⟩
  intro t ht
  have hbase := dblA_respects n d i wh wv (DoublingRespect.doublingSide oddChild sideSign) o v k hin t ht
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  have he : slopeOf g ((tileShape t.1).map (· + (t.2 + v))) =
      slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) := by
    calc
      slopeOf g ((tileShape t.1).map (· + (t.2 + v))) =
          slopeOf (fun x => shifted.val x + c) ((tileShape t.1).map (· + (t.2 + v))) := by
        apply slopeOf_congr
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hside t ht x hx
      _ = slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) := LSidesEven.slopeOf_add_const _ _ _
  change slopeOf g ((tileShape t.1).map (· + (t.2 + v))) -
    slopeOf o.val ((tileShape t.1).map (· + t.2)) = _
  rw [he]
  exact hbase.2.2

/-- The child field pulled back through one standard placement. -/
def pulledField (child : PartialOdometer) (off a : Site) (b : ℤ) : Field :=
  fun y => child.val (y + off) - dotS a (y + off) - b

/-- A pullback realizes the same child field on any region of the child. -/
theorem pullback_placed (child : PartialOdometer) (T : Finset Site) (off a : Site) (b : ℤ)
    (K : Set Site) (hK : K ⊆ (↑child.dom : Set Site)) :
    PlacedOn child ⟨T, pulledField child off a b⟩ K off a := by
  refine ⟨b, fun x hx => hK hx, ?_⟩
  intro x _
  simp only [pulledField, sub_add_cancel, dotS]
  ring

theorem local_unshifted (C P : PartialOdometer) (off aff : Site) (b : ℤ) (x : Site)
    (h : C.val (x + off) = P.val x + dotS aff (x + off) + b) :
    pulledField C off aff b x = P.val x := by
  simp only [pulledField, h]
  ring

theorem local_shifted (C P : PartialOdometer) (off aff v a : Site) (b₀ b₁ : ℤ) (x : Site)
    (h : C.val (x + (off + v)) = P.val x + dotS (aff + a) (x + (off + v)) + b₁) :
    pulledField C off aff b₀ (x + v) =
      (dblSecondA P v a (b₁ - b₀ + dotS a off)).val (x + v) := by
  have he : x + v + off = x + (off + v) := by abel
  simp only [pulledField, dblSecondA, he, add_sub_cancel_right, h, dotS,
    Prod.fst_add, Prod.snd_add]
  ring

end FLatticePaper.Tiles.CorrectedStandardDoubling
