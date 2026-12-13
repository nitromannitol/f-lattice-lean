import FLatticePaper.Section9.Rotation
import FLatticePaper.Construction.PropBaseCases
import FLatticePaper.Tiles.ConnectedL

/-! # The four plane fields of a word

For a family of the joint data of the text, each of the four tile odometers of a word (standard and alternate, odd and
even child) is the restriction, up to an additive constant, of a field on the plane with `eq:periodicity` and quadratic
growth. At the base words the alternate odometers are the printed values of the base cases; their unique extensions with
the generator periods give the fields. At the other words the even alternate field is `alternate_extension_even` and the
odd one is its quarter turn. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

/-- `g` is a plane field of the partial odometer `O` on `T` for the fraction `F`: it agrees with `O` on `T` up to a
constant, satisfies the periodicity relation of `F` and has the quadratic growth of `F`. -/
def IsPlaneField (F : Fraction) (T : Set Site) (O : PartialOdometer) (g : Field) : Prop :=
  (∃ c : ℤ, ∀ x ∈ T, g x = O.val x + c) ∧ SatisfiesPeriodicity F g ∧ HasQuadraticGrowth g F.matrix

/-- A tile odometer `O` on the tile `T` has a plane field for the fraction `F`: a field with `eq:periodicity` and quadratic
growth that agrees with `O` on `T` up to an additive constant. -/
def PlaneField (F : Fraction) (T : Set Site) (O : PartialOdometer) : Prop :=
  ∃ g : Field, IsPlaneField F T O g

/-- A field with the generator periods, read at a shifted point, is a plane field of any odometer it matches on the tile. -/
theorem planeField_of_generatorPeriods {F : Fraction} (hint : F.InUnitInterval) {G : Field} {c1 c2 : ℤ}
    (hgp : HasGeneratorPeriods F G c1 c2) (s : Site) (T : Set Site) (O : PartialOdometer)
    (h : ∀ x ∈ T, G (x + s) = O.val x) : PlaneField F T O :=
  ⟨fun y => G (y + s), ⟨0, fun x hx => by simp only [h x hx, add_zero]⟩,
    satisfiesPeriodicity_translate (satisfiesPeriodicity_of_generatorPeriods hint hgp) s,
    hasQuadraticGrowth_translate (generator_periods_growth hint hgp) s⟩

private theorem planeField_of_recurrent {F : Fraction} (hint : F.InUnitInterval) {Tt : Set Site} {value : Site → ℤ}
    (hU : UniqueRecurrentExtension F Tt value) (s : Site) (T : Set Site) (O : PartialOdometer)
    (hT : ∀ x ∈ T, x + s ∈ Tt) (hv : ∀ x ∈ T, O.val x = value (x + s)) : PlaneField F T O := by
  obtain ⟨c1, c2, G, hG, hgp, -⟩ := hU
  exact planeField_of_generatorPeriods hint hgp s T O fun x hx => by rw [hG _ (hT x hx), hv x hx]

private theorem planeField_of_nearOne {F : Fraction} (hint : F.InUnitInterval) {Tt : Set Site} {value : Site → ℤ}
    (hU : UniqueNearOneExtension F Tt value) (s : Site) (T : Set Site) (O : PartialOdometer)
    (hT : ∀ x ∈ T, x + s ∈ Tt) (hv : ∀ x ∈ T, O.val x = value (x + s)) : PlaneField F T O := by
  obtain ⟨c1, c2, G, hG, hgp, -⟩ := hU
  exact planeField_of_generatorPeriods hint hgp s T O fun x hx => by rw [hG _ (hT x hx), hv x hx]

private theorem fracEven_interval (w : Word) : (fracEven w).InUnitInterval :=
  (recursion_unique w).2.2.2.2.2.2.2.2.2

private theorem fracOdd_interval (w : Word) : (fracOdd w).InUnitInterval :=
  (recursion_unique w).2.2.2.2.2.2.2.2.1

/-! ### The base words -/

/-- The even child of `3^k` (and of `[]` for `k = 0`) carries the stair alternate odometer. -/
private theorem even_case_stair (k : ℕ) (w : Word) (h : w = List.replicate k Digit.three) (E : PartialOdometer)
    (T : Set Site) (hT : ∀ x, x ∈ T ↔ x ∈ E.dom)
    (hdom : ∀ x : Site, x ∈ E.dom ↔ x ∈ paperStairAltTile (2 * (k : ℤ) + 3))
    (hval : ∀ x ∈ E.dom, E.val x = paperStairAltValue (2 * (k : ℤ) + 3) x) : PlaneField (fracEven w) T E := by
  subst h
  have e : fracEven (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 3⟩ := (baseChildren_threes k).1
  have hint := fracEven_interval (List.replicate k Digit.three)
  rw [e] at hint ⊢
  exact planeField_of_recurrent hint (prop_base_cases_reciprocal_stair k).2.2.1.2.2 0 T E
    (fun x hx => by rw [add_zero]; exact (hdom x).1 ((hT x).1 hx))
    (fun x hx => by rw [add_zero]; exact hval x ((hT x).1 hx))

/-- The odd child of `3^k`, `k ≥ 1`, carries the doubled stair alternate odometer. -/
private theorem odd_case_ladder (k : ℕ) (hk : 1 ≤ k) (w : Word) (h : w = List.replicate k Digit.three)
    (O : PartialOdometer) (T : Set Site) (hT : ∀ x, x ∈ T ↔ x ∈ O.dom)
    (hdom : ∀ x : Site, x ∈ O.dom ↔ x - (1, 1) ∈ paperLadderAltTile (2 * (k : ℤ) + 2))
    (hval : ∀ x ∈ O.dom, O.val x = paperLadderAltValue (2 * (k : ℤ) + 2) (x - (1, 1))) :
    PlaneField (fracOdd w) T O := by
  subst h
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hd : 2 * ((m + 1 : ℕ) : ℤ) + 2 = 2 * (m : ℤ) + 4 := by push_cast; ring
  rw [hd] at hdom hval
  have e : fracOdd (List.replicate (m + 1) Digit.three) = ⟨1, 2 * (m : ℤ) + 4⟩ := by
    refine (baseChildren_threes (m + 1)).2.trans ?_
    congr 1
  have hint := fracOdd_interval (List.replicate (m + 1) Digit.three)
  rw [e] at hint ⊢
  exact planeField_of_recurrent hint (prop_base_cases_doubled_stair m).2.2.1.2.2 (-((1 : ℤ), (1 : ℤ))) T O
    (fun x hx => by rw [← sub_eq_add_neg]; exact (hdom x).1 ((hT x).1 hx))
    (fun x hx => by rw [← sub_eq_add_neg]; exact hval x ((hT x).1 hx))

/-- The odd child of `2^k` (and of `[]` for `k = 0`) carries the near stair alternate odometer. -/
private theorem odd_case_near_stair (k : ℕ) (w : Word) (h : w = List.replicate k Digit.two) (O : PartialOdometer)
    (T : Set Site) (hT : ∀ x, x ∈ T ↔ x ∈ O.dom)
    (hdom : ∀ x : Site, x ∈ O.dom ↔ x + (0, 1) ∈ paperNearStairAltTile (2 * (k : ℤ) + 3))
    (hval : ∀ x ∈ O.dom, O.val x = paperNearStairAltValue (2 * (k : ℤ) + 3) (x + (0, 1))) :
    PlaneField (fracOdd w) T O := by
  subst h
  have e : fracOdd (List.replicate k Digit.two) = Fraction.rotate ⟨1, 2 * (k : ℤ) + 3⟩ := (baseChildren_twos k).1
  have hint := fracOdd_interval (List.replicate k Digit.two)
  rw [e] at hint ⊢
  exact planeField_of_nearOne hint (prop_base_cases_near_stair k).2.2.1.2.2 (0, 1) T O
    (fun x hx => (hdom x).1 ((hT x).1 hx)) (fun x hx => hval x ((hT x).1 hx))

/-- The even child of `2^k`, `k ≥ 1`, carries the near doubled stair alternate odometer. -/
private theorem even_case_near_ladder (k : ℕ) (hk : 1 ≤ k) (w : Word) (h : w = List.replicate k Digit.two)
    (E : PartialOdometer) (T : Set Site) (hT : ∀ x, x ∈ T ↔ x ∈ E.dom)
    (hdom : ∀ x : Site, x ∈ E.dom ↔ x + (0, 1) ∈ paperNearLadderAltTile (2 * (k : ℤ) + 2))
    (hval : ∀ x ∈ E.dom, E.val x = paperNearLadderAltValue (2 * (k : ℤ) + 2) (x + (0, 1))) :
    PlaneField (fracEven w) T E := by
  subst h
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hd : 2 * ((m + 1 : ℕ) : ℤ) + 2 = 2 * (m : ℤ) + 4 := by push_cast; ring
  rw [hd] at hdom hval
  have e : fracEven (List.replicate (m + 1) Digit.two) = Fraction.rotate ⟨1, 2 * (m : ℤ) + 4⟩ := by
    refine (baseChildren_twos (m + 1)).2.trans ?_
    congr 2
  have hint := fracEven_interval (List.replicate (m + 1) Digit.two)
  rw [e] at hint ⊢
  exact planeField_of_nearOne hint (prop_base_cases_near_doubled_stair m).2.2.1.2.2 (0, 1) T E
    (fun x hx => (hdom x).1 ((hT x).1 hx)) (fun x hx => hval x ((hT x).1 hx))

private theorem family_alt_doms (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hdao, hdae⟩ := hT
  exact ⟨hdao.trans (JointFamilyPaper.paper_altBdry w).1, hdae.trans (JointFamilyPaper.paper_altBdry w).2⟩

private theorem family_base_cond (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    SurgicalAlt.PaperAltBaseCond w (f w).aOdd (f w).aEven :=
  ConnectedL.base_alt_cond JointFamilyPaper.paperJointData JointFamilyPaper.paper_altBase f w (hf w).1 hw

/-- The even alternate tile odometer of a base word extends to the plane with `eq:periodicity` and quadratic growth. -/
theorem alternate_extension_even_base (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    PlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aEven := by
  obtain ⟨-, hdE⟩ := family_alt_doms f hf w
  have hT : ∀ x, x ∈ (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site) ↔
      x ∈ (f w).aEven.dom := fun x => by rw [Finset.mem_coe, hdE]
  obtain ⟨hc0, hc3, hc2⟩ := family_base_cond f hf w hw
  rcases hw with h0 | h3 | h2
  · obtain ⟨-, -, hdom, hval⟩ := hc0 h0
    refine even_case_stair 0 w (by rw [h0]; rfl) _ _ hT (fun x => by simpa using hdom x)
      (fun x hx => by simpa using hval x hx)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.three :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨-, -, hdom, hval⟩ := hc0 rfl
      exact even_case_stair 0 _ rfl _ _ hT (fun x => by simpa using hdom x) (fun x hx => by simpa using hval x hx)
    · obtain ⟨-, -, hdom, hval⟩ := hc3 n hn rfl
      exact even_case_stair n _ rfl _ _ hT (by simpa using hdom) (by simpa using hval)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.two :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h2⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨-, -, hdom, hval⟩ := hc0 rfl
      exact even_case_stair 0 _ rfl _ _ hT (fun x => by simpa using hdom x) (fun x hx => by simpa using hval x hx)
    · obtain ⟨-, -, hdom, hval⟩ := hc2 n hn rfl
      exact even_case_near_ladder n hn _ rfl _ _ hT hdom hval

/-- The odd alternate tile odometer of a base word extends to the plane with `eq:periodicity` and quadratic growth. -/
theorem alternate_extension_odd_base (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    PlaneField (fracOdd w) (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aOdd := by
  obtain ⟨hdO, -⟩ := family_alt_doms f hf w
  have hT : ∀ x, x ∈ (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site) ↔
      x ∈ (f w).aOdd.dom := fun x => by rw [Finset.mem_coe, hdO]
  obtain ⟨hc0, hc3, hc2⟩ := family_base_cond f hf w hw
  rcases hw with h0 | h3 | h2
  · obtain ⟨hdom, hval, -, -⟩ := hc0 h0
    exact odd_case_near_stair 0 w (by rw [h0]; rfl) _ _ hT (fun x => by simpa using hdom x)
      (fun x hx => by simpa using hval x hx)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.three :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨hdom, hval, -, -⟩ := hc0 rfl
      exact odd_case_near_stair 0 _ rfl _ _ hT (fun x => by simpa using hdom x) (fun x hx => by simpa using hval x hx)
    · obtain ⟨hdom, hval, -, -⟩ := hc3 n hn rfl
      exact odd_case_ladder n hn _ rfl _ _ hT hdom hval
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = List.replicate n Digit.two :=
      ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, h2⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨hdom, hval, -, -⟩ := hc0 rfl
      exact odd_case_near_stair 0 _ rfl _ _ hT (fun x => by simpa using hdom x) (fun x hx => by simpa using hval x hx)
    · obtain ⟨hdom, hval, -, -⟩ := hc2 n hn rfl
      exact odd_case_near_stair n _ rfl _ _ hT hdom hval

/-- The even alternate tile odometer of every word extends to the plane with `eq:periodicity` and quadratic growth. -/
theorem alternate_extension_even_all (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    PlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aEven := by
  by_cases hw : Standard.IsBase w
  · exact alternate_extension_even_base f hf w hw
  · exact alternate_extension_even f hf w hw

/-- The odd alternate tile odometer of every word extends to the plane with `eq:periodicity` and quadratic growth. -/
theorem alternate_extension_odd_all (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    PlaneField (fracOdd w) (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aOdd := by
  by_cases hw : Standard.IsBase w
  · exact alternate_extension_odd_base f hf w hw
  · have hnb : ¬ Standard.IsBase (Standard.swapW w) := Standard.nonbase_swap hw
    obtain ⟨A, hA, hp, hg⟩ := alternate_extension_even f hf (Standard.swapW w) hnb
    obtain ⟨h1, h2, h3⟩ := alternate_rotation f hf (Standard.swapW w) A hA hp hg
    rw [StandardHalfTurn.swapW_swapW] at h1 h2 h3
    exact ⟨_, h1, h2, h3⟩

/-- All four plane fields of a word: both children, standard and alternate. -/
theorem plane_fields (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    PlaneField (fracOdd w) (↑(Standard.oddTile w) : Set Site) (f w).tOdd ∧
      PlaneField (fracEven w) (↑(Standard.evenTile w) : Set Site) (f w).tEven ∧
      PlaneField (fracOdd w) (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
        (f w).aOdd ∧
      PlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
        (f w).aEven := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, hRo, hRe, -, -, hdo, hde, -, -⟩ := hT
  exact ⟨standard_extension_odd w (f w).tOdd hdo hRo, standard_extension_even w (f w).tEven hde hRe,
    alternate_extension_odd_all f hf w, alternate_extension_even_all f hf w⟩

end FLatticePaper.Section9
