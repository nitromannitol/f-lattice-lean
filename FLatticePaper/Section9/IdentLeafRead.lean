import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.IdentTransport
import FLatticePaper.Section9.IdentLeaves
import FLatticePaper.Section9.SlopeGrid.PhysicalMixed

/-! # The readings of the leaves with a source (fl-a 991–1001)

At a nonbase physical word, a leaf of the tile decomposition with a source `(u, t')` copies
the tile odometer of `u`, a shorter physical word, and its grid part is the placed part of the
physical grid of `u` (or of a corner variant at a base word) inside the part of the child. By
the identification at `u` (Lemma "Base readings" at the base words) the part of `u` determines
the tile odometer of `u` up to a constant off the omissions; determination passes to the placed
grid (fl-a 735–741), which gives the readings of the leaf with the prescribed gradient. For a
reversal the half-turn of the physical field of `u` and the half-turn symmetry of its tile
carry the readings back to the leaf.

The placement `GridPlaced` requires the placed cells to lie in the part of the child, which is
what lets an ambient grid restricted only on the part of the child see the placed grid of the
source. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-! ### Tiles and their half-turns -/

/-- The tile odometer of a joint family lives on its tile, at every word. -/
private theorem dom_eq_tile {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) (t : TileType) :
    ((t.odometer f u).dom : Set Site) = t.tile u := by
  obtain ⟨-, -, -, -, -, -, -, -, hd1, hd2, hd3, hd4⟩ := (hf u).1.2.2.1
  cases t
  · simp only [TileType.odometer, TileType.tile]
    rw [hd1]
    rfl
  · simp only [TileType.odometer, TileType.tile]
    rw [hd2]
    rfl
  · simp only [TileType.odometer, TileType.tile]
    rw [hd3, (JointFamilyPaper.paper_altBdry u).1]
  · simp only [TileType.odometer, TileType.tile]
    rw [hd4, (JointFamilyPaper.paper_altBdry u).2]

/-- The first vector of `u` is odd exactly when the sign of `u` is `-1`. -/
private theorem w1Odd_iff (u : Word) : W1Odd u = true ↔ wordSign u = -1 := by
  rw [wordSign, W1Odd, phase]
  rcases Nat.even_or_odd (u.count Digit.one) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul]; simp
  · rw [hk, pow_add, pow_mul]; simp

/-- The centre of the half-turn of the odometer `aOdd` of Lemma 8.4(b) is `physCentre u J`. -/
private theorem altD_true (u : Word) : altD u true = physCentre u .J := by
  rw [physCentre_J, altD]
  rcases wordSign_eq_one_or u with h | h
  · have h1 : W1Odd u = false := by
      cases e : W1Odd u
      · rfl
      · rw [(w1Odd_iff u).1 e] at h; norm_num at h
    simp only [h1, h, vP1, vP2, vQ1, vQ2]
    ext <;> simp <;> ring
  · have h1 : W1Odd u = true := (w1Odd_iff u).2 h
    simp only [h1, h, vP1, vP2, vQ2]
    ext <;> simp <;> ring

/-- The centre of the half-turn of the odometer `aEven` of Lemma 8.4(b) is `physCentre u H`. -/
private theorem altD_false (u : Word) : altD u false = physCentre u .H := by
  rw [physCentre_H, altD]
  rcases wordSign_eq_one_or u with h | h
  · have h1 : W1Odd u = false := by
      cases e : W1Odd u
      · rfl
      · rw [(w1Odd_iff u).1 e] at h; norm_num at h
    simp only [h1, h, vP1, vP2, vQ2]
    ext <;> simp <;> ring
  · have h1 : W1Odd u = true := (w1Odd_iff u).2 h
    simp only [h1, h, vP1, vP2, vQ1, vQ2]
    ext <;> simp <;> ring

/-- The tile of `(u, t)` is symmetric under the half-turn about `physCentre u t` (the domain
clause of Lemma 8.4(b)). -/
private theorem tile_halfTurn {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) (t : TileType) :
    ∀ y ∈ t.tile u, physCentre u t - y ∈ t.tile u := by
  intro y hy
  rw [← dom_eq_tile hf u t] at hy ⊢
  obtain ⟨-, -, ⟨_, _, -, h1⟩, ⟨_, _, -, h2⟩, ⟨_, _, -, h3⟩, ⟨_, _, -, h4⟩⟩ :=
    (hf u).2.2.1
  cases t
  · exact (h1 y hy).1
  · exact (h2 y hy).1
  · rw [← altD_true]; exact (h3 y hy).1
  · rw [← altD_false]; exact (h4 y hy).1

/-- The half-turn of the tile odometer at a physical word with the identification: with the
gradient `-physSlope u t` about `physCentre u t`. -/
private theorem odo_halfTurn {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {u : Word} (hu : Physical u)
    {t : TileType} (hI : IdentAt f u t) (y : Site) (hy : y ∈ t.tile u) :
    (t.odometer f u).val (physCentre u t - y) = (t.odometer f u).val y -
      dotS (physSlope u t) y + dotS (physSlope u t) (physCentre u t) / 2 := by
  obtain ⟨c, hc⟩ := hI
  have e1 := hc y hy
  have e2 := hc _ (tile_halfTurn hf u t y hy)
  have e3 := halfTurn_physField (w := u) t (physicalC_physGrid' hu t) y
  omega

/-! ### The source determines its odometer -/

/-- A physical base word is a power of `3`. -/
private theorem eq_replicate_three {w : Word} (hw : Physical w) (hb : Standard.IsBase w) :
    w = List.replicate w.length Digit.three := by
  rcases hb with rfl | h3 | h2
  · rfl
  · exact List.eq_replicate_iff.2 ⟨rfl, h3⟩
  · rcases w with _ | ⟨d, u⟩
    · rfl
    · have hd := h2 d List.mem_cons_self
      subst hd
      rcases hw with h | h | h <;> simp at h

/-- At a shorter physical word, every grid that may stand on the part of `(u, t)` determines the
tile odometer up to one constant off the omissions. -/
private theorem srcDet (hB : BaseReadingsStatement) {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {n : ℕ} (hI : IdentBelow f n)
    {u : Word} (hu : Physical u) (hn : u.length < n) (t : TileType) :
    ∃ c : ℤ, ∀ V : ℤ → ℤ → ℤ, PartVariant u t V →
      Determines (physPart u t) V (t.tile u \ baseOmit u t)
        (fun x => (t.odometer f u).val x + c) := by
  by_cases hb : Standard.IsBase u
  · have e := eq_replicate_three hu hb
    have h := (hB f hf u.length t).1
    rw [← e] at h
    exact h
  · obtain ⟨c, hc⟩ := (hI u hu hn t).2 hb
    refine ⟨c, fun V hV U hU hag z hz => ?_⟩
    rcases hV with rfl | ⟨hb', -⟩
    · exact hc U hU hag z hz.1
    · exact absurd hb' hb

/-! ### The readings of one leaf -/

/-- The readings of one leaf with a source, given the identification below the word. -/
private theorem leafDetermined (hB : BaseReadingsStatement) (hP : PlacementStatement)
    {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word}
    (hw : Physical w) (hb : ¬ Standard.IsBase w) (hI : IdentBelow f w.length) (t : TileType)
    {l : Leaf} (hl : l ∈ leaves f w t) {u : Word} {t' : TileType} (hs : l.src = some (u, t')) :
    LeafDetermined w t l := by
  obtain ⟨hodo, hu, hlen⟩ := (leafStatement f hf w hw hb t).2.2 l hl u t' hs
  obtain ⟨P, V, hα, hV, hag, hm⟩ := hP f hf w hw hb t trivial l hl u t' hs trivial
  obtain ⟨c0, hc0⟩ := srcDet hB hf hI hu hlen t'
  have hdet := hc0 V hV
  have hdom := dom_eq_tile hf u t'
  have homit : l.omit = baseOmit u t' := by simp [Leaf.omit, hs]
  -- an ambient grid restricted on the part of the child agrees with the placed source grid
  have hagU : ∀ U : ℤ → ℤ → ℤ, (∀ p ∈ physPart w t, U p.1 p.2 = physGrid w t p.1 p.2) →
      ∀ c ∈ physPart u t', U (P.cell c).1 (P.cell c).2 = P.grid V (P.cell c).1 (P.cell c).2 := by
    intro U hU c hc
    rw [hU _ (hag c hc).1, (hag c hc).2]
  -- the shifted site of a leaf site lies in the tile of the source, off its omissions
  have hsite : ∀ x ∈ l.sites, x - l.piece.off ∈ t'.tile u ∧ x - l.piece.off ∉ baseOmit u t' := by
    intro x hx
    obtain ⟨hxp, -, hxo⟩ := hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxp
    rw [homit] at hxo
    refine ⟨?_, hxo⟩
    rw [← hdom, hodo.symm]
    simpa using hy
  unfold LeafDetermined
  rw [hodo]
  set off := l.piece.off
  set aff := l.piece.aff
  cases hr : P.rev
  · -- a translation
    simp only [Placement.Matches, hr, Bool.false_eq_true, if_false] at hm
    obtain ⟨hvec, hsl⟩ := hm
    refine ⟨c0 - dotS aff off + P.const, fun U hU hagr x hx => ?_⟩
    obtain ⟨hxt, hxo⟩ := hsite x hx
    have e := transportStatement P _ V _ _ hα hdet U hU (hagU U hagr) (x - off) ⟨hxt, hxo⟩
    simp only [Placement.site, hr, Bool.false_eq_true, if_false, hvec, sub_add_cancel] at e
    rw [e, hsl]
    simp only [dotS, Prod.fst_sub, Prod.snd_sub]
    ring
  · -- a reversal, through the half-turn of the source
    simp only [Placement.Matches, hr, if_true] at hm
    obtain ⟨hvec, hsl⟩ := hm
    set C := physCentre u t'
    set s := physSlope u t'
    refine ⟨c0 + P.const + dotS s C / 2 - dotS (aff + s) C - dotS aff off,
      fun U hU hagr x hx => ?_⟩
    obtain ⟨hxt, hxo⟩ := hsite x hx
    have hzt : C - (x - off) ∈ t'.tile u := tile_halfTurn hf u t' _ hxt
    have hzo : C - (x - off) ∉ baseOmit u t' := by
      rintro (h | h)
      · exact hxo (Or.inr h)
      · apply hxo (Or.inl ?_)
        have e : physCentre u t' - (C - (x - off)) = x - off := sub_sub_cancel _ _
        have h' : physCentre u t' - (C - (x - off)) ∈ baseOmitListed u t' := h
        rwa [e] at h'
    have e := transportStatement P _ V _ _ hα hdet U hU (hagU U hagr) (C - (x - off))
      ⟨hzt, hzo⟩
    have hx' : P.site (C - (x - off)) = x := by
      simp only [Placement.site, hr, if_true, hvec]
      abel
    rw [hx'] at e
    have hh := odo_halfTurn hf hu ((hI u hu hlen t').1) (x - off) hxt
    rw [e, hh, hsl]
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    ring

/-! ### The statement -/

/-- **The readings of the leaves with a source** (fl-a 991–1001): from Lemma "Base readings"
and Lemma "Placements" with the placed parts inside the part of the child, given the
identification at the shorter physical words, the part of the child determines each leaf with a
source up to a constant. -/
theorem leafReadingsStatement_of (hB : BaseReadingsStatement) (hP : PlacementStatement) :
    LeafReadingsStatement := by
  intro f hf w hw hb hI t l hl hs
  obtain ⟨⟨u, t'⟩, hs'⟩ := Option.ne_none_iff_exists'.1 hs
  exact leafDetermined hB hP hf hw hb hI t hl hs'

end FLatticePaper.Section9.Ident
