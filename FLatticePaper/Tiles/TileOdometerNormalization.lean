import FLatticePaper.Tiles.JointRot

/-! # Normalisation of the tile odometers

The values in the translation, half-turn and rotation identities are taken with the same constant subtracted,
namely the value at the origin. The first tile has affine factor zero. -/

namespace FLatticePaper.Tiles.TileOdometerNormalization

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily

/-- The value of a tile odometer with its value at the origin subtracted. -/
def atOrigin (o : PartialOdometer) (x : Site) : ℤ := o.val x - o.val 0

private theorem normal_at_origin (o : PartialOdometer) (h : JointRot.SlopeZero o) :
    FirstTileNormal o 0 (o.val 0) := by
  obtain ⟨β, hβ⟩ := h
  have hzero : (0 : Site) ∈ tileShape ZTile.one := by decide
  have hbase : zTileOdo ZTile.one (0 : Site) = 0 := by decide
  have hval : o.val 0 - β = 0 := by
    simpa [normed, dotS, hbase] using (hβ 0 hzero).2
  rw [show o.val 0 = β by omega]
  exact hβ

private theorem normed_at_origin (o : PartialOdometer) (x : Site) :
    normed o 0 (o.val 0) x = atOrigin o x := by
  simp [normed, atOrigin, dotS]

/-- The first tiles of both standard and both alternate odometers have zero affine factor. -/
theorem firstTileNormal_of_family (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (hf : IsJointFamily D f) (w : Word) :
    FirstTileNormal (f w).tOdd 0 ((f w).tOdd.val 0) ∧
    FirstTileNormal (f w).tEven 0 ((f w).tEven.val 0) ∧
    FirstTileNormal (f w).aOdd 0 ((f w).aOdd.val 0) ∧
    FirstTileNormal (f w).aEven 0 ((f w).aEven.val 0) := by
  obtain ⟨hO, hE, hAO, hAE⟩ :=
    JointRot.family_slopes D f w.length (fun u _ => (hf u).1) (JointRot.baseSlopes_paper D hS hA) w le_rfl
  exact ⟨normal_at_origin _ hO, normal_at_origin _ hE, normal_at_origin _ hAO, normal_at_origin _ hAE⟩

private theorem translation_at_origin {o : PartialOdometer} {v₁ v₂ a : Site}
    (hn : FirstTileNormal o 0 (o.val 0)) (h : TileTranslation o v₁ v₂ a) :
    (∀ x, x ∈ o.dom → x + v₁ ∈ o.dom → atOrigin o (x + v₁) = atOrigin o x) ∧
    (∀ x, x ∈ o.dom → x + v₂ ∈ o.dom →
      atOrigin o (x + v₂) = atOrigin o x + dotS a x - h0 v₂) := by
  obtain ⟨α, β, hN, h₁, h₂⟩ := h
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique o α 0 β (o.val 0) hN hn
  simpa only [normed_at_origin] using And.intro h₁ h₂

private theorem halfTurn_at_origin {o : PartialOdometer} {d a : Site}
    (hn : FirstTileNormal o 0 (o.val 0)) (h : AltHalfTurn o d a) :
    ∀ x ∈ o.dom, d - x ∈ o.dom ∧
      2 * (atOrigin o (d - x) - atOrigin o x) = dotS a d - 2 * dotS a x := by
  obtain ⟨α, β, hN, hturn⟩ := h
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique o α 0 β (o.val 0) hN hn
  simpa only [normed_at_origin] using hturn

private theorem rotation_at_origin {o oR : PartialOdometer} {v : Site}
    (hn : FirstTileNormal o 0 (o.val 0)) (hnR : FirstTileNormal oR 0 (oR.val 0)) (h : TileRotation o oR v) :
    ∀ x ∈ oR.dom, mulI x + v - ((0 : ℤ), (1 : ℤ)) ∈ o.dom ∧
      atOrigin oR x = atOrigin o (mulI x + v - ((0 : ℤ), (1 : ℤ))) - h0 x := by
  obtain ⟨α, β, αR, βR, hN, hNR, hrot⟩ := h
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique o α 0 β (o.val 0) hN hn
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique oR αR 0 βR (oR.val 0) hNR hnR
  simpa only [normed_at_origin] using hrot

private theorem altRotation_at_origin {o oR : PartialOdometer} {c γ : Site}
    (hn : FirstTileNormal o 0 (o.val 0)) (hnR : FirstTileNormal oR 0 (oR.val 0)) (h : AltRotation o oR c γ) :
    ∃ c₀ : ℤ, ∀ x ∈ oR.dom, mulI x + c ∈ o.dom ∧
      atOrigin oR x = atOrigin o (mulI x + c) - h0 x + dotS γ x + c₀ := by
  obtain ⟨α, β, αR, βR, c₀, hN, hNR, hrot⟩ := h
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique o α 0 β (o.val 0) hN hn
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique oR αR 0 βR (oR.val 0) hNR hnR
  exact ⟨c₀, fun x hx => by simpa only [normed_at_origin] using hrot x hx⟩

/-- The standard translation, half-turn and rotation identities with the origin normalization. -/
def StandardIdentities (o oR : PartialOdometer) (v₁ v₂ a : Site) : Prop :=
  (∀ x, x ∈ o.dom → x + v₁ ∈ o.dom → atOrigin o (x + v₁) = atOrigin o x) ∧
  (∀ x, x ∈ o.dom → x + v₂ ∈ o.dom → atOrigin o (x + v₂) = atOrigin o x + dotS a x - h0 v₂) ∧
  (∀ x ∈ o.dom, (v₁ + v₂ + ((1 : ℤ), (-1 : ℤ))) - x ∈ o.dom ∧
    2 * (atOrigin o ((v₁ + v₂ + ((1 : ℤ), (-1 : ℤ))) - x) - atOrigin o x) =
      dotS a (v₁ + v₂ + ((1 : ℤ), (-1 : ℤ))) - 2 * dotS a x) ∧
  (∀ x ∈ oR.dom, mulI x + v₁ - ((0 : ℤ), (1 : ℤ)) ∈ o.dom ∧
    atOrigin oR x = atOrigin o (mulI x + v₁ - ((0 : ℤ), (1 : ℤ))) - h0 x)

/-- The alternate half-turn and rotation identities with the origin normalization. -/
def AlternateIdentities (o oR : PartialOdometer) (d a c γ : Site) : Prop :=
  (∀ x ∈ o.dom, d - x ∈ o.dom ∧
    2 * (atOrigin o (d - x) - atOrigin o x) = dotS a d - 2 * dotS a x) ∧
  (∃ c₀ : ℤ, ∀ x ∈ oR.dom, mulI x + c ∈ o.dom ∧
    atOrigin oR x = atOrigin o (mulI x + c) - h0 x + dotS γ x + c₀)

private theorem standard_identities {o oR : PartialOdometer} {v₁ v₂ a : Site}
    (hn : FirstTileNormal o 0 (o.val 0)) (hnR : FirstTileNormal oR 0 (oR.val 0))
    (ht : TileTranslation o v₁ v₂ a) (hh : TileHalfTurn o v₁ v₂ a) (hr : TileRotation o oR v₁) :
    StandardIdentities o oR v₁ v₂ a :=
  ⟨(translation_at_origin hn ht).1, (translation_at_origin hn ht).2, halfTurn_at_origin hn hh,
    rotation_at_origin hn hnR hr⟩

/-- The first-tile normalization and the tile identities of both children at one word. -/
def Identities (f : Word → JSlice) (w : Word) : Prop :=
  let p := (parentsAt w).current .odd
  let q := (parentsAt w).current .even
  let r := f (Standard.swapW w)
  FirstTileNormal (f w).tOdd 0 ((f w).tOdd.val 0) ∧
  FirstTileNormal (f w).tEven 0 ((f w).tEven.val 0) ∧
  FirstTileNormal (f w).aOdd 0 ((f w).aOdd.val 0) ∧
  FirstTileNormal (f w).aEven 0 ((f w).aEven.val 0) ∧
  StandardIdentities (f w).tOdd r.tEven (texV1Odd p) (texV2 p) (offsetA p.num p.den true) ∧
  StandardIdentities (f w).tEven r.tOdd (texV1Even q) (texV2 q) (offsetA q.num q.den true) ∧
  AlternateIdentities (f w).aOdd r.aEven (altD w true) (altE w) (altCf w true).1 (altCf w true).2 ∧
  AlternateIdentities (f w).aEven r.aOdd (altD w false) (altE w) (altCf w false).1 (altCf w false).2

/-- The three identities use the same normalization on every tile of the joint family. -/
theorem identities_of_family (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (hf : IsJointFamily D f) (w : Word) :
    Identities f w := by
  obtain ⟨nO, nE, nAO, nAE⟩ := firstTileNormal_of_family D hS hA f hf w
  obtain ⟨nRO, nRE, nRAO, nRAE⟩ := firstTileNormal_of_family D hS hA f hf (Standard.swapW w)
  obtain ⟨_, ht, hr, _, _⟩ := (hf w).2
  obtain ⟨tO, tE, hO, hE, hAO, hAE⟩ := ht
  obtain ⟨rO, rE, rAO, rAE⟩ := hr
  exact ⟨nO, nE, nAO, nAE, standard_identities nO nRE tO hO rO, standard_identities nE nRO tE hE rE,
    ⟨halfTurn_at_origin nAO hAO, altRotation_at_origin nAO nRAE rAO⟩,
    ⟨halfTurn_at_origin nAE hAE, altRotation_at_origin nAE nRAO rAE⟩⟩

end FLatticePaper.Tiles.TileOdometerNormalization
