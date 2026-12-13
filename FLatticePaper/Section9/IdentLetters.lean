import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.IdentTransport
import FLatticePaper.Tiles.JointFamilyPaper

/-! # The end letters (the proof of Proposition 9.2)

At a nonbase physical word the leaves without a source are the letters `T_{0/1}` placed as the
bridge of an odd L-correction after `3^j` (chart two at `2^j 3^m`: `W = (1,1)`, `F_*` are the end
letters). The first head of the same L-correction is the physical even alternate `H` of the base
word `3^(j-1)` with its upper right corner increased, placed by a translation (sign `-`) or a
reversal (sign `+`) of the grid. Under this placement the six sites of the letter go to the
extra rectangle `[d, d + 2] × [0, 2]` of Lemma 9.7 (`BaseExtraH`), where the part of
`H` determines `F = y`. Transported to the child (Lemma 9.5), this gives the readings of the
letter up to a constant.

`LetterHeadBump` states the placement of the bumped `H` next to each letter; from it and the base
readings, `letterStatement_of_head` proves `LetterStatement`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-- The placement of the even alternate `H` of the base word `u` with its upper right corner
increased inside the part of `(w, t)`: even `α`, the placed part lies in the part of the child,
and the physical grid of the child agrees there with the placed bumped grid. -/
def BumpPlacedIn (w : Word) (t : TileType) (u : Word) (P : Placement) : Prop :=
  Even P.α ∧ ∀ c ∈ physPart u .H, P.cell c ∈ physPart w t ∧
    physGrid w t (P.cell c).1 (P.cell c).2 =
      P.grid (bump (1, 1) (physGrid u .H)) (P.cell c).1 (P.cell c).2

/-- **The heads next to the end letters** (the proof of Proposition 9.2): every leaf without a source is a
copy of `T_{0/1}`, and next to it the even alternate `H` of a base word `3^k` with its upper
right corner increased is placed inside the part of the child: by a translation with the
letter at `(d + 1, 0)` and the same gradient, or by a reversal with the letter at
`(d + 2, 2) - z`, `d` the denominator of the even child of `3^k`. -/
def LetterHeadBump : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType,
      ∀ l ∈ leaves f w t, l.src = none →
        l.piece.odo = WeakStepPaper.paperS.zeroO ∧
          ∃ (k : ℕ) (P : Placement),
            BumpPlacedIn w t (List.replicate k Digit.three) P ∧
            ((P.rev = false ∧
                P.vec = l.piece.off -
                  (((fracEven (List.replicate k Digit.three)).den : ℤ) + 1, 0) ∧
                P.slope = l.piece.aff) ∨
              (P.rev = true ∧
                P.vec = l.piece.off +
                  (((fracEven (List.replicate k Digit.three)).den : ℤ) + 2, 2) ∧
                P.slope = -l.piece.aff + (0, 1)))

/-- The sites of a leaf lie in its placed domain. -/
private theorem mem_placed_of_sites {l : Leaf} {x : Site} (hx : x ∈ l.sites) :
    ∃ s ∈ l.piece.odo.dom, x = s + l.piece.off := by
  obtain ⟨hp, -, -⟩ := hx
  simp only [Piece.placed, Finset.mem_image] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  exact ⟨s, hs, rfl⟩

private theorem mem_zeroTile {s : Site} (hs : s ∈ Standard.zeroTile) :
    s = (0, 0) ∨ s = (0, 1) ∨ s = (0, 2) ∨ s = (1, 0) ∨ s = (1, 1) ∨ s = (1, 2) := by
  simpa [Standard.zeroTile] using hs

/-- The readings of `T_{0/1}` are `y - C(y + 1, 2)`. -/
private theorem zeroOdometer_eq {s : Site} (hs : s ∈ Standard.zeroTile) :
    zeroOdometer s = s.2 - s.2 * (s.2 + 1) / 2 := by
  rcases mem_zeroTile hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Reversed: `y - C(y + 1, 2) + y` at `y = 2 - s₂` is `T_{0/1}` plus one. -/
private theorem zeroOdometer_rev {s : Site} (hs : s ∈ Standard.zeroTile) :
    (2 - s.2) - (2 - s.2) * (2 - s.2 + 1) / 2 + (2 - s.2) = zeroOdometer s + 1 := by
  rcases mem_zeroTile hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The placement of the bumped `H` determines the readings of the letter. -/
private theorem leafDetermined_of_bump (hB : BaseReadingsStatement)
    {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} {t : TileType} {l : Leaf}
    (hodo : l.piece.odo = WeakStepPaper.paperS.zeroO) {k : ℕ} {P : Placement}
    (hP : BumpPlacedIn w t (List.replicate k Digit.three) P)
    (hm : (P.rev = false ∧
          P.vec = l.piece.off - (((fracEven (List.replicate k Digit.three)).den : ℤ) + 1, 0) ∧
          P.slope = l.piece.aff) ∨
        (P.rev = true ∧
          P.vec = l.piece.off + (((fracEven (List.replicate k Digit.three)).den : ℤ) + 2, 2) ∧
          P.slope = -l.piece.aff + (0, 1))) :
    LeafDetermined w t l := by
  set u := List.replicate k Digit.three with hu
  set d : ℤ := ((fracEven u).den : ℤ) with hd
  obtain ⟨hα, hcell⟩ := hP
  have hE : BaseExtraH u := (hB f hf k .H).2.2
  have hT : ∀ U, Ambient U → (∀ p ∈ physPart w t, U p.1 p.2 = physGrid w t p.1 p.2) →
      ∀ z ∈ {z : Site | d ≤ z.1 ∧ z.1 ≤ d + 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2},
        invField U (P.site z) = (z.2 - z.2 * (z.2 + 1) / 2) + dotS P.slope z + P.const := by
    intro U hU hag z hz
    refine transportStatement P (physPart u .H) _ _ (fun z => z.2 - z.2 * (z.2 + 1) / 2) hα hE
      U hU (fun c hc => ?_) z hz
    rw [hag _ (hcell c hc).1, (hcell c hc).2]
  have hdom : l.piece.odo.dom = Standard.zeroTile := by rw [hodo]; rfl
  have hval : ∀ s, l.piece.odo.val s = zeroOdometer s := by
    intro s; rw [hodo]; rfl
  rcases hm with ⟨hrev, hvec, hsl⟩ | ⟨hrev, hvec, hsl⟩
  · refine ⟨P.const - dotS l.piece.aff P.vec, fun U hU hag x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_placed_of_sites hx
    rw [hdom] at hs
    have hz : s + l.piece.off - P.vec ∈
        {z : Site | d ≤ z.1 ∧ z.1 ≤ d + 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2} := by
      rw [hvec]
      rcases mem_zeroTile hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
        omega
    have h := hT U hU hag _ hz
    have hsite : P.site (s + l.piece.off - P.vec) = s + l.piece.off := by
      simp only [Placement.site, hrev, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
    rw [hsite] at h
    simp only [add_sub_cancel_right]
    rw [h, hval, zeroOdometer_eq hs, hsl]
    have h2 : (s + l.piece.off - P.vec).2 = s.2 := by
      rw [hvec]; simp only [Prod.snd_sub, Prod.snd_add]; ring
    rw [h2]
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  · refine ⟨P.const - dotS l.piece.aff P.vec + 1, fun U hU hag x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_placed_of_sites hx
    rw [hdom] at hs
    have hz : P.vec - (s + l.piece.off) ∈
        {z : Site | d ≤ z.1 ∧ z.1 ≤ d + 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2} := by
      rw [hvec]
      rcases mem_zeroTile hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
        omega
    have h := hT U hU hag _ hz
    have hsite : P.site (P.vec - (s + l.piece.off)) = s + l.piece.off := by
      simp only [Placement.site, hrev, ↓reduceIte, sub_sub_cancel]
    rw [hsite] at h
    simp only [add_sub_cancel_right]
    rw [h, hval, hsl]
    have hr := zeroOdometer_rev hs
    have hv2 : P.vec.2 = l.piece.off.2 + 2 := by rw [hvec]; rfl
    have h2 : (P.vec - (s + l.piece.off)).2 = 2 - s.2 := by
      rw [hvec]; simp only [Prod.snd_sub, Prod.snd_add]; ring
    rw [h2]
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    linear_combination hr + hv2

/-- **The end letters** (the proof of Proposition 9.2), given the placement of the bumped heads: the part of
the child determines the readings of every leaf without a source. -/
theorem letterStatement_of_head (hB : BaseReadingsStatement) (hH : LetterHeadBump) :
    LetterStatement := by
  intro f hf w hw hb t l hl hsrc
  obtain ⟨hodo, k, P, hP, hm⟩ := hH f hf w hw hb t l hl hsrc
  exact leafDetermined_of_bump hB hf hodo hP hm

end FLatticePaper.Section9.Ident
