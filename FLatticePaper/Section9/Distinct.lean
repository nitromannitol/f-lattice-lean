import FLatticePaper.Section9.Target
import FLatticePaper.Section9.AlternateExtension
import FLatticePaper.Section9.HalfTurnIncrements
import FLatticePaper.Section9.AltCover
import FLatticePaper.Tiles.CommonExtensionWitness
import FLatticePaper.Tiles.TileOdometerNormalization

/-! # The standard and alternate plane fields of a child are distinct

The plane field of the standard tile odometer and that of the alternate tile odometer of the same child have the same
period relation but different lattice constants. The half-turn of each tile odometer pins the lattice constants of its
plane field (`HalfTurnIncrements`): the standard one from one overlap, the alternate one from two overlaps with
the translates of the tile. The two constants differ by `±1` along a vector of `2ℤ²`, which an integer affine
function cannot realize. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

/-! ### Shared helpers -/

/-- The even parent of a word has odd numerator and denominator (its determinant with the odd parent is `±1`). -/
private theorem frame_parity (w : Word) :
    (parentsAt w).even.num % 2 = 1 ∧ (parentsAt w).even.den % 2 = 1 := by
  have hv := parentsAt_valid w
  have he : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hv.even_parity
  have hd := hv.unit_det
  simp only [Fraction.det] at hd
  generalize (parentsAt w).even = q at he hd ⊢
  generalize (parentsAt w).odd = p at hd
  constructor <;> by_contra hc
  · obtain ⟨k, hk⟩ : ∃ k, q.num = 2 * k := ⟨q.num / 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, q.den = 2 * m := ⟨q.den / 2, by omega⟩
    rw [hk, hm] at hd
    rcases hd with h | h
    · have : (2 : ℤ) * (p.num * m - k * p.den) = 1 := by linear_combination h
      omega
    · have : (2 : ℤ) * (p.num * m - k * p.den) = -1 := by linear_combination h
      omega
  · obtain ⟨k, hk⟩ : ∃ k, q.num = 2 * k := ⟨q.num / 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, q.den = 2 * m := ⟨q.den / 2, by omega⟩
    rw [hk, hm] at hd
    rcases hd with h | h
    · have : (2 : ℤ) * (p.num * m - k * p.den) = 1 := by linear_combination h
      omega
    · have : (2 : ℤ) * (p.num * m - k * p.den) = -1 := by linear_combination h
      omega

/-- A point with `D - u` in `2ℤ²` is a double plus `u`. -/
private theorem exists_half (D u : Site) (h1 : (D.1 - u.1) % 2 = 0) (h2 : (D.2 - u.2) % 2 = 0) :
    ∃ y : Site, D = y + y + u :=
  ⟨((D.1 - u.1) / 2, (D.2 - u.2) / 2), by ext <;> simp <;> omega⟩

/-- A plane field of a fraction has the generator increments along the TeX vectors. -/
private theorem plane_generators (F : Fraction) (hint : F.InUnitInterval) (v1 : Site)
    (hker : F.modifiedDeck.kernel = v1) (g : Field) (hp : SatisfiesPeriodicity F g) :
    ∃ e1 e2 : ℤ, (∀ x, g (x + v1) = g x + e1) ∧
      ∀ x, g (x + texV2 F) = g x + dotZ (F.num, -F.den) x + e2 := by
  obtain ⟨e1, e2, h1, h2⟩ := generators_of_satisfiesPeriodicity hint hp
  refine ⟨e1, e2, fun x => ?_, fun x => ?_⟩
  · rw [← hker]
    exact h1 x
  · rw [← FLatticePaper.Tiles.DeckCoverage.modifiedDeck_transverse]
    exact h2 x

/-- The half-turn identity of a tile odometer holds for a plane field of it, with the same center and factor. -/
private theorem halfTurn_plane (S : Set Site) (O : PartialOdometer) (hS : ∀ x, x ∈ S ↔ x ∈ O.dom) (D b : Site)
    (hid : ∀ x ∈ O.dom, D - x ∈ O.dom ∧
      2 * (TileOdometerNormalization.atOrigin O (D - x) - TileOdometerNormalization.atOrigin O x) =
        dotS b D - 2 * dotS b x)
    (g : Field) (c : ℤ) (hg : ∀ x ∈ S, g x = O.val x + c) :
    ∀ x ∈ S, D - x ∈ S ∧ 2 * (g (D - x) - g x) = dotZ b D - 2 * dotZ b x := by
  intro x hx
  obtain ⟨h1, h2⟩ := hid x ((hS x).1 hx)
  have h1' := (hS _).2 h1
  refine ⟨h1', ?_⟩
  rw [hg _ h1', hg x hx]
  simp only [TileOdometerNormalization.atOrigin, dotS] at h2
  simp only [dotZ]
  linarith

/-- Two overlaps of the translates of a tile with its half-turn image pin both lattice constants of a function with the
generator increments, when the center is a double plus `vP m₁` and a double plus `vP m₂` with `m₁`, `m₂` of odd
determinant, and the translates cover the plane. -/
private theorem alt_two_relations (S : Set Site) (g : Field) (v1 v2 a b D : Site) (e1 e2 : ℤ)
    (ha : dotZ a v1 = 0) (h1 : ∀ x, g (x + v1) = g x + e1) (h2 : ∀ x, g (x + v2) = g x + dotZ a x + e2)
    (hhalf : ∀ x ∈ S, D - x ∈ S ∧ 2 * (g (D - x) - g x) = dotZ b D - 2 * dotZ b x)
    (hcover : ∀ x : Site, ∃ p, x - vP v1 v2 p ∈ S) (m1 m2 : ℤ × ℤ)
    (hy1 : ∃ y : Site, D = y + y + vP v1 v2 m1) (hy2 : ∃ y : Site, D = y + y + vP v1 v2 m2)
    (hdet : (m1.1 * m2.2 - m1.2 * m2.1) % 2 = 1) :
    2 * e1 - dotZ b v1 = 0 ∧ 2 * e2 + dotZ a D - dotZ a v2 - dotZ b v2 = 0 := by
  have key : ∀ m : ℤ × ℤ, (∃ y : Site, D = y + y + vP v1 v2 m) → ∃ q : ℤ × ℤ,
      (m.1 + 2 * q.1) * (2 * e1 - dotZ b v1) +
        (m.2 + 2 * q.2) * (2 * e2 + dotZ a D - dotZ a v2 - dotZ b v2) = 0 := by
    rintro m ⟨y, hy⟩
    obtain ⟨q, hq⟩ := hcover y
    refine ⟨q, ?_⟩
    have e : vP v1 v2 (m.1 + 2 * q.1, m.2 + 2 * q.2) = vP v1 v2 m + vP v1 v2 q + vP v1 v2 q := by
      ext <;> simp only [vP, Prod.fst_add, Prod.snd_add] <;> ring
    have hD : D - (y - vP v1 v2 q) = (y - vP v1 v2 q) + vP v1 v2 (m.1 + 2 * q.1, m.2 + 2 * q.2) := by
      rw [e, hy]
      abel
    exact halfTurn_center_relation S g v1 v2 a b D e1 e2 ha h1 h2 hhalf _ hq _ hD
  obtain ⟨q1, hr1⟩ := key m1 hy1
  obtain ⟨q2, hr2⟩ := key m2 hy2
  refine eq_zero_of_two_relations _ _ (m1.1 + 2 * q1.1, m1.2 + 2 * q1.2) (m2.1 + 2 * q2.1, m2.2 + 2 * q2.2)
    hr1 hr2 ?_
  intro h0
  have : (m1.1 + 2 * q1.1) * (m2.2 + 2 * q2.2) - (m1.2 + 2 * q1.2) * (m2.1 + 2 * q2.1) =
      (m1.1 * m2.2 - m1.2 * m2.1) +
        2 * (m1.1 * q2.2 + q1.1 * m2.2 + 2 * q1.1 * q2.2 - m1.2 * q2.1 - q1.2 * m2.1 - 2 * q1.2 * q2.1) := by
    ring
  simp only at h0
  omega

/-! ### The even child -/

private theorem dotZ_even_kernel (w : Word) :
    dotZ ((fracEven w).num, -(fracEven w).den) (texV1Even (fracEven w)) = 0 := by
  simp only [dotZ, texV1Even]
  ring

private theorem altE_eq_even (w : Word) :
    JointFamily.altE w = ((fracEven w).num, -(fracEven w).den) := by
  ext <;> simp [JointFamily.altE, JointFamily.aP2, JointFamily.aQ2, offsetA, fracEven, Parents.current,
    Parents.combine]
  all_goals ring

/-- The center of the alternate half-turn of the even child is congruent to `v₁` modulo `2ℤ²`. -/
private theorem altD_even_parity (w : Word) :
    ((JointFamily.altD w false).1 - (vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (1, 0)).1) % 2 = 0 ∧
    ((JointFamily.altD w false).2 - (vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (1, 0)).2) % 2 = 0 := by
  obtain ⟨hn, hd⟩ := frame_parity w
  cases hW : JointFamily.W1Odd w <;>
    simp [JointFamily.altD, hW, JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2, texV1Odd,
      texV1Even, texV2, vP, fracEven, Parents.current, Parents.combine] <;> omega

/-- The difference of the centers of the standard and alternate half-turns of the even child. -/
private theorem dot_centers_even (w : Word) :
    (JointFamily.W1Odd w = false →
      dotZ ((fracEven w).num, -(fracEven w).den)
          (texV1Even (fracEven w) + texV2 (fracEven w) + ((1 : ℤ), (-1 : ℤ))) -
        dotZ ((fracEven w).num, -(fracEven w).den) (JointFamily.altD w false) =
        2 * ((parentsAt w).odd.det (parentsAt w).even)) ∧
    (JointFamily.W1Odd w = true →
      dotZ ((fracEven w).num, -(fracEven w).den)
          (texV1Even (fracEven w) + texV2 (fracEven w) + ((1 : ℤ), (-1 : ℤ))) -
        dotZ ((fracEven w).num, -(fracEven w).den) (JointFamily.altD w false) =
        -(2 * ((parentsAt w).odd.det (parentsAt w).even))) := by
  constructor <;> intro hW <;>
    simp [dotZ, JointFamily.altD, hW, JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2,
      texV1Odd, texV1Even, texV2, fracEven, Parents.current, Parents.combine, Fraction.det] <;> ring

/-- **Distinctness, even child.** The plane fields of the standard and the alternate even tile odometers of a word of a
paper joint family do not differ by an integer affine function. -/
theorem evenPairDistinct (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) : EvenPairDistinct f w := by
  rintro gS gA ⟨⟨cS, hcS⟩, hperS, -⟩ ⟨⟨cA, hcA⟩, hperA, -⟩ haff
  have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
  obtain ⟨-, -, -, -, -, ⟨-, -, hhalfS, -⟩, -, ⟨hhalfA, -⟩⟩ := hid
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, -, hde, -, hdae⟩ := hT
  have hdomS : (f w).tEven.dom = Standard.evenTile w := hde
  have hdomA : (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w :=
    hdae.trans (JointFamilyPaper.paper_altBdry w).2
  obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := recursion_unique w
  have hker : (fracEven w).modifiedDeck.kernel = texV1Even (fracEven w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_even (parentsAt_valid w).current_even_parity
  have hev : ((fracEven w).num + (fracEven w).den) % 2 = 0 := (parentsAt_valid w).current_even_parity
  obtain ⟨hqn, hqd⟩ := frame_parity w
  have hdet := (parentsAt_valid w).unit_det
  -- the standard relation
  obtain ⟨eS1, eS2, hS1, hS2⟩ := plane_generators (fracEven w) hint _ hker gS hperS
  have hhS := halfTurn_plane (↑(Standard.evenTile w) : Set Site) (f w).tEven
    (fun x => by rw [Finset.mem_coe, hdomS]) _ ((fracEven w).num, -(fracEven w).den) hhalfS gS cS hcS
  have hxp : ((1 : ℤ), (0 : ℤ)) + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (0, 1) ∈
      (↑(Standard.evenTile w) : Set Site) := by
    have e : ((1 : ℤ), (0 : ℤ)) + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (0, 1) =
        texV2 (fracEven w) + (1, 0) := by
      ext <;> simp [vP]
      all_goals ring
    rw [e]
    exact Finset.mem_coe.2 (CommonExtWitness.vtwo_mem_evenTile w)
  have RS0 := halfTurn_increment_relation _ gS _ _ _ ((fracEven w).num, -(fracEven w).den) _ eS1 eS2
    (dotZ_even_kernel w) hS1 hS2 hhS (1, 0) (Finset.mem_coe.2 (CommonExtWitness.one_zero_mem_evenTile w)) (0, 1) hxp
  simp only [zero_mul, one_mul, zero_add] at RS0
  have RS : 2 * eS2 + dotZ ((fracEven w).num, -(fracEven w).den)
        (texV1Even (fracEven w) + texV2 (fracEven w) + ((1 : ℤ), (-1 : ℤ))) -
      dotZ ((fracEven w).num, -(fracEven w).den) (texV2 (fracEven w)) -
      dotZ ((fracEven w).num, -(fracEven w).den) (texV2 (fracEven w)) = 0 := RS0
  -- the alternate relation
  obtain ⟨eA1, eA2, hA1, hA2⟩ := plane_generators (fracEven w) hint _ hker gA hperA
  have hhalfA' := hhalfA
  rw [altE_eq_even] at hhalfA'
  have hhA := halfTurn_plane (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
    (f w).aEven (fun x => by rw [Finset.mem_coe, hdomA]) _ ((fracEven w).num, -(fracEven w).den) hhalfA' gA cA hcA
  obtain ⟨hp1, hp2⟩ := altD_even_parity w
  have hy1 : ∃ y : Site, JointFamily.altD w false =
      y + y + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (1, 0) := exists_half _ _ hp1 hp2
  have hy2 : ∃ y : Site, JointFamily.altD w false =
      y + y + vP (texV1Even (fracEven w)) (texV2 (fracEven w)) (1, 1) := by
    refine exists_half _ _ ?_ ?_
    · have := hp1
      simp only [vP, texV2, texV1Even] at this ⊢
      omega
    · have := hp2
      simp only [vP, texV2, texV1Even] at this ⊢
      omega
  obtain ⟨-, RA⟩ : 2 * eA1 - dotZ ((fracEven w).num, -(fracEven w).den) (texV1Even (fracEven w)) = 0 ∧
      2 * eA2 + dotZ ((fracEven w).num, -(fracEven w).den) (JointFamily.altD w false) -
        dotZ ((fracEven w).num, -(fracEven w).den) (texV2 (fracEven w)) -
        dotZ ((fracEven w).num, -(fracEven w).den) (texV2 (fracEven w)) = 0 := alt_two_relations _ gA _ _ _ _ _ eA1 eA2 (dotZ_even_kernel w) hA1 hA2 hhA
    (fun x => altEven_dom_cover w x) (1, 0) (1, 1) hy1 hy2 (by norm_num)
  -- the difference
  have hd := dot_centers_even w
  have hodd : (eA2 - eS2) % 2 = 1 := by
    cases hW : JointFamily.W1Odd w
    · have := hd.1 hW
      rcases hdet with h | h <;> rw [h] at this <;> omega
    · have := hd.2 hW
      rcases hdet with h | h <;> rw [h] at this <;> omega
  refine not_integerAffine_of_odd_increment _ (texV2 (fracEven w)) (0, 0) ?_ ?_ ?_ haff
  · simp only [texV2]
    omega
  · simp only [texV2]
    omega
  · show (gA ((0, 0) + texV2 (fracEven w)) - gS ((0, 0) + texV2 (fracEven w)) - (gA (0, 0) - gS (0, 0))) % 2 = 1
    rw [hA2, hS2]
    simp only [dotZ, mul_zero, add_zero]
    omega

/-! ### The odd child -/

/-- The plane fields of the standard and the alternate odd tile odometer of the word do not differ by an integer affine
function. -/
def OddPairDistinct (f : Word → JointFamily.JSlice) (w : Word) : Prop :=
  ∀ gS gA : Field, IsPlaneField (fracOdd w) (↑(Standard.oddTile w) : Set Site) (f w).tOdd gS →
    IsPlaneField (fracOdd w) (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aOdd gA →
    ¬ IntegerAffine (fun x => gA x - gS x)

private theorem dotZ_odd_kernel (w : Word) :
    dotZ ((fracOdd w).num, -(fracOdd w).den) (texV1Odd (fracOdd w)) = 0 := by
  simp only [dotZ, texV1Odd]
  ring

/-- The affine factor `Ê` of the alternate half-turn pairs with the kernel vector of the odd child to `2δ`. -/
private theorem dot_altE_odd (w : Word) :
    dotZ (JointFamily.altE w) (texV1Odd (fracOdd w)) = 2 * ((parentsAt w).odd.det (parentsAt w).even) := by
  simp [dotZ, JointFamily.altE, JointFamily.aP2, JointFamily.aQ2, offsetA, texV1Odd, fracOdd, Parents.current,
    Parents.combine, Fraction.det]
  ring

/-- The center of the alternate half-turn of the odd child is congruent to `v₂` and to `v₁ + v₂` modulo `2ℤ²`. -/
private theorem altD_odd_parity (w : Word) :
    ((JointFamily.altD w true).1 - (vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (0, 1)).1) % 2 = 0 ∧
    ((JointFamily.altD w true).2 - (vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (0, 1)).2) % 2 = 0 ∧
    ((JointFamily.altD w true).1 - (vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (1, 1)).1) % 2 = 0 ∧
    ((JointFamily.altD w true).2 - (vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (1, 1)).2) % 2 = 0 := by
  have hv := parentsAt_valid w
  have hp : ((parentsAt w).odd.num + (parentsAt w).odd.den) % 2 = 1 := hv.odd_parity
  have hq : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hv.even_parity
  cases hW : JointFamily.W1Odd w <;>
    simp [JointFamily.altD, hW, JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2, texV1Odd,
      texV1Even, texV2, vP, fracOdd, Parents.current, Parents.combine] <;> omega

/-- **Distinctness, odd child.** The plane fields of the standard and the alternate odd tile odometers of a word of a
paper joint family do not differ by an integer affine function. -/
theorem oddPairDistinct (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) : OddPairDistinct f w := by
  rintro gS gA ⟨⟨cS, hcS⟩, hperS, -⟩ ⟨⟨cA, hcA⟩, hperA, -⟩ haff
  have hid := TileOdometerNormalization.identities_of_family JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f hf w
  obtain ⟨-, -, -, -, ⟨-, -, hhalfS, -⟩, -, ⟨hhalfA, -⟩, -⟩ := hid
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, hdo, -, hdao, -⟩ := hT
  have hdomS : (f w).tOdd.dom = Standard.oddTile w := hdo
  have hdomA : (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w :=
    hdao.trans (JointFamilyPaper.paper_altBdry w).1
  obtain ⟨-, -, -, -, -, -, -, -, hint, -⟩ := recursion_unique w
  have hker : (fracOdd w).modifiedDeck.kernel = texV1Odd (fracOdd w) :=
    FLatticePaper.Tiles.DeckCoverage.modifiedDeck_kernel_of_odd (parentsAt_valid w).current_odd_parity
  have hod : ((fracOdd w).num + (fracOdd w).den) % 2 = 1 := (parentsAt_valid w).current_odd_parity
  have hdet := (parentsAt_valid w).unit_det
  -- the standard relation
  obtain ⟨eS1, eS2, hS1, hS2⟩ := plane_generators (fracOdd w) hint _ hker gS hperS
  have hhS := halfTurn_plane (↑(Standard.oddTile w) : Set Site) (f w).tOdd
    (fun x => by rw [Finset.mem_coe, hdomS]) _ ((fracOdd w).num, -(fracOdd w).den) hhalfS gS cS hcS
  have hxp : ((0 : ℤ), (0 : ℤ)) + vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (1, 0) ∈
      (↑(Standard.oddTile w) : Set Site) := by
    have e : ((0 : ℤ), (0 : ℤ)) + vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (1, 0) = texV1Odd (fracOdd w) := by
      ext <;> simp [vP]
    rw [e]
    exact Finset.mem_coe.2 (CommonExtWitness.texV1_mem_oddTile w)
  have RS0 := halfTurn_increment_relation _ gS _ _ _ ((fracOdd w).num, -(fracOdd w).den) _ eS1 eS2
    (dotZ_odd_kernel w) hS1 hS2 hhS (0, 0) (Finset.mem_coe.2 (CommonExtWitness.zero_mem_oddTile w)) (1, 0) hxp
  simp only [zero_mul, one_mul, add_zero] at RS0
  have RS : 2 * eS1 - dotZ ((fracOdd w).num, -(fracOdd w).den) (texV1Odd (fracOdd w)) = 0 := RS0
  rw [dotZ_odd_kernel w] at RS
  -- the alternate relation
  obtain ⟨eA1, eA2, hA1, hA2⟩ := plane_generators (fracOdd w) hint _ hker gA hperA
  have hhA := halfTurn_plane (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
    (f w).aOdd (fun x => by rw [Finset.mem_coe, hdomA]) _ (JointFamily.altE w) hhalfA gA cA hcA
  obtain ⟨hp1, hp2, hp3, hp4⟩ := altD_odd_parity w
  have hy1 : ∃ y : Site, JointFamily.altD w true =
      y + y + vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (0, 1) := exists_half _ _ hp1 hp2
  have hy2 : ∃ y : Site, JointFamily.altD w true =
      y + y + vP (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (1, 1) := exists_half _ _ hp3 hp4
  obtain ⟨RA, -⟩ : 2 * eA1 - dotZ (JointFamily.altE w) (texV1Odd (fracOdd w)) = 0 ∧
      2 * eA2 + dotZ ((fracOdd w).num, -(fracOdd w).den) (JointFamily.altD w true) -
        dotZ ((fracOdd w).num, -(fracOdd w).den) (texV2 (fracOdd w)) -
        dotZ (JointFamily.altE w) (texV2 (fracOdd w)) = 0 := alt_two_relations _ gA _ _ _ _ _ eA1 eA2
    (dotZ_odd_kernel w) hA1 hA2 hhA (fun x => altOdd_dom_cover w x) (0, 1) (1, 1) hy1 hy2 (by norm_num)
  rw [dot_altE_odd w] at RA
  -- the difference
  have hodd : (eA1 - eS1) % 2 = 1 := by
    rcases hdet with h | h <;> rw [h] at RA <;> omega
  refine not_integerAffine_of_odd_increment _ (texV1Odd (fracOdd w)) (0, 0) ?_ ?_ ?_ haff
  · simp only [texV1Odd]
    omega
  · simp only [texV1Odd]
    omega
  · show (gA ((0, 0) + texV1Odd (fracOdd w)) - gS ((0, 0) + texV1Odd (fracOdd w)) -
      (gA (0, 0) - gS (0, 0))) % 2 = 1
    rw [hA1, hS1]
    omega

/-- The odometer theorem from the per-word target alone. -/
theorem odometersTheorem_of_wordTargets_family (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f)
    (htarget : ∀ w : Word, ¬ Standard.IsBase w → WordTarget f w) : OdometersTheorem :=
  odometersTheorem_of_wordTargets f htarget (fun w _ => evenPairDistinct f hf w)

end FLatticePaper.Section9
