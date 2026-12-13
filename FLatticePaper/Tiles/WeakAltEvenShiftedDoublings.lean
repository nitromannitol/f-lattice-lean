import FLatticePaper.Tiles.WeakAltNode
import FLatticePaper.Tiles.ClosedPathAlt

/-! # Shifted even alternate doublings

The two shifted pieces are pulled back from one physically placed field. -/

namespace FLatticePaper.Tiles.WeakAltNode

open FLatticePaper.Farey FLatticePaper.Construction
open SurgicalAlt SurgicalWeak
open FLatticePaper.Tiles.WeakStepPaper (dblSecondA dblA_respects)

/-- A weak doubling with variable values on its first part. The full second
copy is the prescribed translate, and the first part matches the base field
on the meeting side. -/
theorem first_copy_of_field (s : Side) (n d : ℤ) (i : Bool)
    (wh wv : BinaryWord) (o : PartialOdometer) (v : Site) (k : ℤ) (g : Field)
    (hfull : ∀ y ∈ (dblSecondA o v (offsetA n d i) k).dom,
      g y = (dblSecondA o v (offsetA n d i) k).val y)
    (hin : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1, x + t.2 ∈ o.dom)
    (hside : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
      g (x + t.2) = o.val (x + t.2)) :
    IsWeakDoublingAlt true s n d i wh wv o.dom o.dom v o
      ⟨o.dom ∪ o.dom.image (· + v), g⟩ := by
  let shifted := dblSecondA o v (offsetA n d i) k
  refine ⟨⟨o.dom, g⟩, ?_⟩
  rw [if_pos rfl]
  refine ⟨shifted, k, rfl, ⟨rfl, fun x _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun x _ => rfl, hfull⟩, ?_⟩
  intro t ht _
  refine ⟨hin t ht, ?_⟩
  have he : slopeOf g ((tileShape t.1).map (· + t.2)) =
      slopeOf o.val ((tileShape t.1).map (· + t.2)) := by
    apply slopeOf_congr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hside t ht x hx
  change slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) -
    slopeOf g ((tileShape t.1).map (· + t.2)) = _
  rw [he]
  exact (dblA_respects n d i wh wv s o v k hin t ht).2.2

/-- A weak doubling with variable values on its second part. Its first
copy is the parent field, and the second part matches the translated field
on the meeting side. -/
theorem second_copy_of_field (s : Side) (n d : ℤ) (i : Bool)
    (wh wv : BinaryWord) (o : PartialOdometer) (v : Site) (k : ℤ) (g : Field)
    (hfull : ∀ y ∈ o.dom, g y = o.val y)
    (hin : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1, x + t.2 ∈ o.dom)
    (hside : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
      g (x + (t.2 + v)) = (dblSecondA o v (offsetA n d i) k).val (x + (t.2 + v))) :
    IsWeakDoublingAlt false s n d i wh wv o.dom o.dom v o
      ⟨o.dom ∪ o.dom.image (· + v), g⟩ := by
  let shifted := dblSecondA o v (offsetA n d i) k
  refine ⟨⟨o.dom.image (· + v), g⟩, ?_⟩
  rw [if_neg Bool.false_ne_true]
  refine ⟨⟨rfl, rfl, rfl, hfull, fun x _ => rfl⟩, ?_⟩
  intro t ht _
  refine ⟨hin t ht, ?_⟩
  have he : slopeOf g ((tileShape t.1).map (· + (t.2 + v))) =
      slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) := by
    apply slopeOf_congr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hside t ht x hx
  change slopeOf g ((tileShape t.1).map (· + (t.2 + v))) -
    slopeOf o.val ((tileShape t.1).map (· + t.2)) = _
  rw [he]
  exact (dblA_respects n d i wh wv s o v k hin t ht).2.2


/-- Pull back a child field to local doubled coordinates. Placement restores
the original child values on the whole placed doubled domain. -/
theorem placed_pullback (child : PartialOdometer) (T : Finset Site) (off a : Site) (b : ℤ)
    (hdom : T.image (· + off) ⊆ child.dom) :
    PlacedOn child
      ⟨T, fun x => child.val (x + off) - dotS a (x + off) - b⟩
      (↑(T.image (· + off)) : Set Site) off a := by
  refine ⟨b, fun x hx => hdom (Finset.mem_coe.1 hx), ?_⟩
  intro x _
  change child.val x =
    child.val (x - off + off) - dotS a (x - off + off) - b + (a.1 * x.1 + a.2 * x.2) + b
  rw [sub_add_cancel]
  simp only [dotS]
  ring

end FLatticePaper.Tiles.WeakAltNode

namespace FLatticePaper.Tiles.WeakAltEvenShiftedDoublings

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open SurgicalWeak SurgicalAlt SurgicalDict JointFamily ClosedPathAlt
open FLatticePaper.Tiles.WeakStepPaper (dblSecondA dblA_respects side_inside)

/-- A marked side belongs to the specified partial domain. -/
def SideIn (T : Finset Site) (wh wv : BinaryWord) (s : Side) : Prop :=
  ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1, x + t.2 ∈ T

/-- Agreement with a physically placed parent on every tile of a marked side. -/
def PhysicalSide (child parent : PartialOdometer) (wh wv : BinaryWord) (s : Side)
    (off a : Site) (b : ℤ) : Prop :=
  ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
    child.val (x + t.2 + off) = parent.val (x + t.2) + dotS a (x + t.2 + off) + b

/-- Agreement with a physically placed parent throughout its full domain. -/
def PhysicalFull (child parent : PartialOdometer) (off a : Site) (b : ℤ) : Prop :=
  ∀ y ∈ parent.dom, child.val (y + off) = parent.val y + dotS a (y + off) + b

/-- The local field obtained from the one child field at a placed copy. -/
def localField (child : PartialOdometer) (off a : Site) (b : ℤ) : Field :=
  fun y => child.val (y + off) - dotS a (y + off) - b

/-- The local translation constant of a pair in ordinary copy order. -/
def shiftConstant (κ : ℕ → ℤ) (unshifted shifted : ℕ) (a off : Site) : ℤ :=
  κ shifted - κ unshifted + dotS a off

/-- Physical unshifted values become parent values in local coordinates. -/
theorem local_unshifted (child parent : PartialOdometer) (off a : Site) (b : ℤ) (y : Site)
    (h : child.val (y + off) = parent.val y + dotS a (y + off) + b) :
    localField child off a b y = parent.val y := by
  simp only [localField, h]
  ring

/-- Physical shifted values become the translated parent with the local constant. -/
theorem local_shifted (child parent : PartialOdometer) (off a v av : Site) (b0 b1 : ℤ) (y : Site)
    (h : child.val (y + (v + off)) = parent.val y + dotS (a + av) (y + (v + off)) + b1) :
    localField child off a b0 (y + v) =
      (dblSecondA parent v av (b1 - b0 + dotS av off)).val (y + v) := by
  have he : y + v + off = y + (v + off) := by abel
  simp only [localField, dblSecondA, he, add_sub_cancel_right, h, dotS,
    Prod.fst_add, Prod.snd_add]
  ring

/-- A first partial copy can use an arbitrary full partial-domain field, provided its meeting side agrees. -/
theorem first_copy_of_field_partial (s : Side) (n d : ℤ) (i : Bool)
    (wh wv : BinaryWord) (o : PartialOdometer) (T : Finset Site) (v : Site) (k : ℤ) (g : Field)
    (hfull : ∀ y ∈ (dblSecondA o v (offsetA n d i) k).dom,
      g y = (dblSecondA o v (offsetA n d i) k).val y)
    (hin : SideIn o.dom wh wv s) (hpartial : SideIn T wh wv s)
    (hside : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
      g (x + t.2) = o.val (x + t.2)) :
    IsWeakDoublingAlt true s n d i wh wv o.dom T v o
      ⟨T ∪ o.dom.image (· + v), g⟩ := by
  let shifted := dblSecondA o v (offsetA n d i) k
  refine ⟨⟨T, g⟩, ?_⟩
  rw [if_pos rfl]
  refine ⟨shifted, k, rfl, ⟨rfl, fun x _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun x _ => rfl, hfull⟩, ?_⟩
  intro t ht _
  refine ⟨hpartial t ht, ?_⟩
  have he : slopeOf g ((tileShape t.1).map (· + t.2)) =
      slopeOf o.val ((tileShape t.1).map (· + t.2)) := by
    apply slopeOf_congr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hside t ht x hx
  change slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) -
    slopeOf g ((tileShape t.1).map (· + t.2)) = _
  rw [he]
  exact (dblA_respects n d i wh wv s o v k hin t ht).2.2

/-- A second partial copy can use an arbitrary full partial-domain field, provided its meeting side agrees. -/
theorem second_copy_of_field_partial (s : Side) (n d : ℤ) (i : Bool)
    (wh wv : BinaryWord) (o : PartialOdometer) (T : Finset Site) (v : Site) (k : ℤ) (g : Field)
    (hfull : ∀ y ∈ o.dom, g y = o.val y)
    (hin : SideIn o.dom wh wv s)
    (hside : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
      g (x + (t.2 + v)) = (dblSecondA o v (offsetA n d i) k).val (x + (t.2 + v))) :
    IsWeakDoublingAlt false s n d i wh wv o.dom T v o
      ⟨o.dom ∪ T.image (· + v), g⟩ := by
  let shifted := dblSecondA o v (offsetA n d i) k
  refine ⟨⟨T.image (· + v), g⟩, ?_⟩
  rw [if_neg Bool.false_ne_true]
  refine ⟨⟨rfl, rfl, rfl, hfull, fun x _ => rfl⟩, ?_⟩
  intro t ht _
  refine ⟨hin t ht, ?_⟩
  have he : slopeOf g ((tileShape t.1).map (· + (t.2 + v))) =
      slopeOf shifted.val ((tileShape t.1).map (· + (t.2 + v))) := by
    apply slopeOf_congr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hside t ht x hx
  change slopeOf g ((tileShape t.1).map (· + (t.2 + v))) -
    slopeOf o.val ((tileShape t.1).map (· + t.2)) = _
  rw [he]
  exact (dblA_respects n d i wh wv s o v k hin t ht).2.2

/-- The Q-plus vertical side, with the manuscript's phase convention. -/
def plusSide (w : Word) : Side := DoublingRespect.doublingSide false (phase w == 1)

/-- The opposite Q-minus vertical side. -/
def minusSide (w : Word) : Side := DoublingRespect.doublingSide false (!(phase w == 1))

/-- The physical offset of the first copy of Q-plus. -/
def plusOffset (w : Word) : Site := cofW w (altQ0Coeff (phase w == 1) .dsQ1Plus)

/-- The physical affine factor of the first copy of Q-plus. -/
def plusAffine (w : Word) : Site := cafW w (altQ0Coeff (phase w == 1) .dsQ1Plus)

/-- The physical offset of the first copy of Q-minus. -/
def minusOffset (w : Word) : Site := cofW w (altQ0Coeff (phase w == 1) .dsQ1Minus)

/-- The physical affine factor of the first copy of Q-minus. -/
def minusAffine (w : Word) : Site := cafW w (altQ0Coeff (phase w == 1) .dsQ1Minus)

/-- The first partial copy retains a side and the parent values there. -/
def FirstRetained (T : Finset Site) (wh wv : BinaryWord) (s : Side)
    (o : PartialOdometer) (g : Field) : Prop :=
  SideIn T wh wv s ∧ ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
    g (x + t.2) = o.val (x + t.2)

/-- The second partial copy retains a side and the translated parent values there. -/
def SecondRetained (T : Finset Site) (wh wv : BinaryWord) (s : Side)
    (o : PartialOdometer) (v a : Site) (k : ℤ) (g : Field) : Prop :=
  SideIn T wh wv s ∧ ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
    g (x + (t.2 + v)) = (dblSecondA o v a k).val (x + (t.2 + v))

/-- The two shifted even doublings placed from one child field, with their retained sides. -/
def PaperEvenShiftedDoublings (w u : Word) (child Q : PartialOdometer)
    (Tplus Tminus : Finset Site) (κ : ℕ → ℤ) : Prop :=
  let wh := SiteStrings.hWordOf u true
  let wv := SiteStrings.vWordOf u true
  let v := shiftQ w
  let a := affS w
  let op := plusOffset w
  let om := minusOffset w
  let ap := plusAffine w
  let am := minusAffine w
  let kp := shiftConstant κ 0 1 a op
  let km := shiftConstant κ 2 3 a om
  let gp := localField child op ap (κ 0)
  let gm := localField child om am (κ 2)
  ∃ dp dm : PartialOdometer,
    dp.dom = Tplus ∪ Q.dom.image (· + v) ∧
    dm.dom = Q.dom ∪ Tminus.image (· + v) ∧
    dp.val = gp ∧ dm.val = gm ∧
    IsTranslationOf (dblSecondA Q v a kp) Q v a kp ∧
    (∀ y ∈ (dblSecondA Q v a kp).dom, dp.val y = (dblSecondA Q v a kp).val y) ∧
    (∀ y ∈ Q.dom, dm.val y = Q.val y) ∧
    IsWeakDoublingAlt true (plusSide w) (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv Q.dom Tplus v Q dp ∧
    IsWeakDoublingAlt false (minusSide w) (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv Q.dom Tminus v Q dm ∧
    PlacedOn child dp (↑((Tplus ∪ Q.dom.image (· + v)).image (· + op)) : Set Site) op ap ∧
    PlacedOn child dm (↑((Q.dom ∪ Tminus.image (· + v)).image (· + om)) : Set Site) om am ∧
    FirstRetained Tplus wh wv .hPlus Q gp ∧
    FirstRetained Tplus wh wv (plusSide w) Q gp ∧
    SecondRetained Tminus wh wv .hMinus Q v a km gm ∧
    SecondRetained Tminus wh wv (minusSide w) Q v a km gm

/-- The phase chooses the printed opposite vertical sides for the two partial copies. -/
theorem paper_vertical_sides (w : Word) :
    (phase w = 1 → plusSide w = .vPlus ∧ minusSide w = .vMinus) ∧
    (phase w ≠ 1 → plusSide w = .vMinus ∧ minusSide w = .vPlus) := by
  constructor
  · intro h
    simp [plusSide, minusSide, DoublingRespect.doublingSide, h]
  · intro h
    simp [plusSide, minusSide, DoublingRespect.doublingSide, h]

/-- The shift affine factor is the odd parent’s second affine vector. -/
theorem shift_affine_eq (w : Word) : affS w = aP2 w := by
  rfl

/-- The physical and affine charts use ordinary indices 0, 1, 2, and 3. -/
theorem paper_even_copy_charts (w : Word) :
    (altEvenD w).getD 0 0 = plusOffset w ∧
    (altEvenD w).getD 1 0 = shiftQ w + plusOffset w ∧
    (altEvenD w).getD 2 0 = minusOffset w ∧
    (altEvenD w).getD 3 0 = shiftQ w + minusOffset w ∧
    (altEvenAff w).getD 0 0 = plusAffine w ∧
    (altEvenAff w).getD 1 0 = plusAffine w + affS w ∧
    (altEvenAff w).getD 2 0 = minusAffine w ∧
    (altEvenAff w).getD 3 0 = minusAffine w + affS w := by
  simp [altEvenD, altEvenAff, plusOffset, minusOffset, plusAffine, minusAffine]

/-- A physical side equality pulls back to the first local copy. -/
theorem first_retained_of_physical (child Q : PartialOdometer) (T : Finset Site)
    (wh wv : BinaryWord) (s : Side) (off a : Site) (b : ℤ)
    (hT : SideIn T wh wv s) (hside : PhysicalSide child Q wh wv s off a b) :
    FirstRetained T wh wv s Q (localField child off a b) := by
  refine ⟨hT, ?_⟩
  intro t ht x hx
  exact local_unshifted child Q off a b (x + t.2) (hside t ht x hx)

/-- A physical shifted side equality pulls back to the second local copy. -/
theorem second_retained_of_physical (child Q : PartialOdometer) (T : Finset Site)
    (wh wv : BinaryWord) (s : Side) (off a v av : Site) (b0 b1 : ℤ)
    (hT : SideIn T wh wv s) (hside : PhysicalSide child Q wh wv s (v + off) (a + av) b1) :
    SecondRetained T wh wv s Q v av (b1 - b0 + dotS av off) (localField child off a b0) := by
  refine ⟨hT, ?_⟩
  intro t ht x hx
  simpa only [add_assoc] using local_shifted child Q off a v av b0 b1 (x + t.2) (hside t ht x hx)

/-- Selected physical values and full partners produce the two placed shifted doublings. -/
theorem paper_even_shifted_doublings_of_values (w u : Word) (child Q : PartialOdometer)
    (Tplus Tminus : Finset Site) (κ : ℕ → ℤ)
    (hR : RespectsAnchored Q.dom (SiteStrings.hWordOf u true) (SiteStrings.vWordOf u true) Q.val)
    (hplusT : ∀ s, s = .hPlus ∨ s = plusSide w →
      SideIn Tplus (SiteStrings.hWordOf u true) (SiteStrings.vWordOf u true) s)
    (hminusT : ∀ s, s = .hMinus ∨ s = minusSide w →
      SideIn Tminus (SiteStrings.hWordOf u true) (SiteStrings.vWordOf u true) s)
    (hplusSide : ∀ s, s = .hPlus ∨ s = plusSide w →
      PhysicalSide child Q (SiteStrings.hWordOf u true) (SiteStrings.vWordOf u true) s
        (plusOffset w) (plusAffine w) (κ 0))
    (hminusSide : ∀ s, s = .hMinus ∨ s = minusSide w →
      PhysicalSide child Q (SiteStrings.hWordOf u true) (SiteStrings.vWordOf u true) s
        (shiftQ w + minusOffset w) (minusAffine w + affS w) (κ 3))
    (hplusFull : PhysicalFull child Q (shiftQ w + plusOffset w) (plusAffine w + affS w) (κ 1))
    (hminusFull : PhysicalFull child Q (minusOffset w) (minusAffine w) (κ 2))
    (hplusDom : (Tplus ∪ Q.dom.image (· + shiftQ w)).image (· + plusOffset w) ⊆ child.dom)
    (hminusDom : (Q.dom ∪ Tminus.image (· + shiftQ w)).image (· + minusOffset w) ⊆ child.dom) :
    PaperEvenShiftedDoublings w u child Q Tplus Tminus κ := by
  let wh := SiteStrings.hWordOf u true
  let wv := SiteStrings.vWordOf u true
  let v := shiftQ w
  let a := affS w
  let op := plusOffset w
  let om := minusOffset w
  let ap := plusAffine w
  let am := minusAffine w
  let kp := shiftConstant κ 0 1 a op
  let km := shiftConstant κ 2 3 a om
  let gp := localField child op ap (κ 0)
  let gm := localField child om am (κ 2)
  have rpH : FirstRetained Tplus wh wv .hPlus Q gp :=
    first_retained_of_physical child Q Tplus wh wv .hPlus op ap (κ 0)
      (hplusT .hPlus (Or.inl rfl)) (hplusSide .hPlus (Or.inl rfl))
  have rpV : FirstRetained Tplus wh wv (plusSide w) Q gp :=
    first_retained_of_physical child Q Tplus wh wv (plusSide w) op ap (κ 0)
      (hplusT (plusSide w) (Or.inr rfl)) (hplusSide (plusSide w) (Or.inr rfl))
  have rmH : SecondRetained Tminus wh wv .hMinus Q v a km gm := by
    simpa [km, shiftConstant, gm] using
      second_retained_of_physical child Q Tminus wh wv .hMinus om am v a (κ 2) (κ 3)
        (hminusT .hMinus (Or.inl rfl)) (hminusSide .hMinus (Or.inl rfl))
  have rmV : SecondRetained Tminus wh wv (minusSide w) Q v a km gm := by
    simpa [km, shiftConstant, gm] using
      second_retained_of_physical child Q Tminus wh wv (minusSide w) om am v a (κ 2) (κ 3)
        (hminusT (minusSide w) (Or.inr rfl)) (hminusSide (minusSide w) (Or.inr rfl))
  have hin (s : Side) : SideIn Q.dom wh wv s := side_inside Q.dom wh wv Q.val hR s
  have hpf : ∀ y ∈ (dblSecondA Q v a kp).dom, gp y = (dblSecondA Q v a kp).val y := by
    intro y hy
    change y ∈ Q.dom.image (· + v) at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    simpa [gp, kp, shiftConstant] using
      local_shifted child Q op ap v a (κ 0) (κ 1) z (hplusFull z hz)
  have hmf : ∀ y ∈ Q.dom, gm y = Q.val y := by
    intro y hy
    exact local_unshifted child Q om am (κ 2) y (hminusFull y hy)
  let dp : PartialOdometer := ⟨Tplus ∪ Q.dom.image (· + v), gp⟩
  let dm : PartialOdometer := ⟨Q.dom ∪ Tminus.image (· + v), gm⟩
  have hdp : IsWeakDoublingAlt true (plusSide w) (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv Q.dom Tplus v Q dp := by
    exact first_copy_of_field_partial (plusSide w) _ _ true wh wv Q Tplus v kp gp
      hpf (hin _) rpV.1 rpV.2
  have hdm : IsWeakDoublingAlt false (minusSide w) (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv Q.dom Tminus v Q dm := by
    exact second_copy_of_field_partial (minusSide w) _ _ true wh wv Q Tminus v km gm
      hmf (hin _) rmV.2
  have hp : PlacedOn child dp (↑((Tplus ∪ Q.dom.image (· + v)).image (· + op)) : Set Site) op ap := by
    exact WeakAltNode.placed_pullback child (Tplus ∪ Q.dom.image (· + v)) op ap (κ 0) hplusDom
  have hm : PlacedOn child dm (↑((Q.dom ∪ Tminus.image (· + v)).image (· + om)) : Set Site) om am := by
    exact WeakAltNode.placed_pullback child (Q.dom ∪ Tminus.image (· + v)) om am (κ 2) hminusDom
  exact ⟨dp, dm, rfl, rfl, rfl, rfl, ⟨rfl, fun _ _ => rfl⟩, hpf, hmf,
    hdp, hdm, hp, hm, rpH, rpV, rmH, rmV⟩

/-- The first partial domain used by the paper's even alternate node. -/
def paperPlusPartial (S : WeakData) (w u : Word) : Finset Site :=
  altPartial S (some u) false (altTypeOf w == some Digit.three) true

/-- The second partial domain used by the paper's even alternate node. -/
def paperMinusPartial (S : WeakData) (w u : Word) : Finset Site :=
  altPartial S (some u) false (altTypeOf w == some Digit.three) false

/-- The exact selected-field and domain assumptions for the two shifted pieces. -/
def SelectedEvenDoublingValues (w u : Word) (child Q : PartialOdometer)
    (Tplus Tminus : Finset Site) (κ : ℕ → ℤ) : Prop :=
  let wh := SiteStrings.hWordOf u true
  let wv := SiteStrings.vWordOf u true
  RespectsAnchored Q.dom wh wv Q.val ∧
  (∀ s, s = .hPlus ∨ s = plusSide w → SideIn Tplus wh wv s) ∧
  (∀ s, s = .hMinus ∨ s = minusSide w → SideIn Tminus wh wv s) ∧
  (∀ s, s = .hPlus ∨ s = plusSide w → PhysicalSide child Q wh wv s
    (plusOffset w) (plusAffine w) (κ 0)) ∧
  (∀ s, s = .hMinus ∨ s = minusSide w → PhysicalSide child Q wh wv s
    (shiftQ w + minusOffset w) (minusAffine w + affS w) (κ 3)) ∧
  PhysicalFull child Q (shiftQ w + plusOffset w) (plusAffine w + affS w) (κ 1) ∧
  PhysicalFull child Q (minusOffset w) (minusAffine w) (κ 2) ∧
  (Tplus ∪ Q.dom.image (· + shiftQ w)).image (· + plusOffset w) ⊆ child.dom ∧
  (Q.dom ∪ Tminus.image (· + shiftQ w)).image (· + minusOffset w) ⊆ child.dom

/-- The paper's even shifted node, with its original partial domains and opposite meeting sides. -/
def PaperEvenShiftedNode (S : WeakData) (w u : Word) (child Q : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  S.bdry (some u) false = Q.dom ∧
    PaperEvenShiftedDoublings w u child Q (paperPlusPartial S w u) (paperMinusPartial S w u) κ

/-- The selected physical values certify the paper's two shifted even pieces. -/
theorem paper_even_shifted_node_of_selected (S : WeakData) (w u : Word)
    (child Q : PartialOdometer) (κ : ℕ → ℤ)
    (hbdry : S.bdry (some u) false = Q.dom)
    (h : SelectedEvenDoublingValues w u child Q (paperPlusPartial S w u) (paperMinusPartial S w u) κ) :
    PaperEvenShiftedNode S w u child Q κ := by
  obtain ⟨hR, hpT, hmT, hpS, hmS, hpF, hmF, hpD, hmD⟩ := h
  exact ⟨hbdry, paper_even_shifted_doublings_of_values w u child Q
    (paperPlusPartial S w u) (paperMinusPartial S w u) κ hR hpT hmT hpS hmS hpF hmF hpD hmD⟩

end FLatticePaper.Tiles.WeakAltEvenShiftedDoublings
