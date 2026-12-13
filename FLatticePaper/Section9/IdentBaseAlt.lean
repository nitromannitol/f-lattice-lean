import FLatticePaper.Section9.IdentBaseAltCore
import FLatticePaper.Section9.IdentBaseStd
import FLatticePaper.Section9.SlopeGrid.ChartBase
import FLatticePaper.Section9.SlopeGrid.PhysicalMixed

/-! # Base readings of the alternate tiles (fl-a 824–850, 970–975)

Lemma "Base readings" and the base case of the identification for the alternate tile types `H`
and `J` at the base words `3^k`, the extra rectangle of `H`, and the conjunction
`baseReadingsStatement` with the standard tiles. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily

/-! ### The numbers, parts and grids at `3^k` -/

private theorem parents_threes (k : ℕ) :
    parentsAt (List.replicate k Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * k + 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', parentsAt_append_singleton, ih]
    simp [Parents.step, Parents.current, Parents.combine]; ring

private theorem tileNums_threes (k : ℕ) :
    tileNums 1 (List.replicate k Digit.three) = ⟨0, 1, 1, 2 * k + 2, 1⟩ := by
  simp only [tileNums, chartPair, chartSign, parents_threes, Fraction.det, if_true]
  congr 1; ring

private theorem mem_physPart_H (k : ℕ) (p : ℤ × ℤ) :
    p ∈ physPart (List.replicate k Digit.three) .H ↔
      -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [physPart, tileNums_threes, normPart, partRegionH, xyBox, TileNums.a, TileNums.h]
  omega

private theorem mem_physPart_J (k : ℕ) (p : ℤ × ℤ) :
    p ∈ physPart (List.replicate k Digit.three) .J ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [physPart, tileNums_threes, normPart, partRegionJ, xyBox, TileNums.a]
  omega

private theorem physical_threes (k : ℕ) : Physical (List.replicate k Digit.three) := by
  rcases k with _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

private theorem isBase_threes (k : ℕ) : Standard.IsBase (List.replicate k Digit.three) :=
  Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)

private theorem fracOdd_threes (k : ℕ) :
    StandardClause.fracOdd (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 2⟩ :=
  (Construction.baseChildren_threes k).2

private theorem fracEven_threes (k : ℕ) :
    StandardClause.fracEven (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 3⟩ :=
  (Construction.baseChildren_threes k).1

/-- The physical grid of a physical word is ambient. -/
private theorem ambient_physGrid {w : Word} (hw : Physical w) (t : TileType) :
    Ambient (physGrid w t) :=
  ⟨⟨_, (gridFun_spec (admissible_physProfile_of w t)).1⟩, physicalC_physGrid' hw t⟩

/-- The rows of `H` and `J` on the physical grids at `3^k` (`baseStatement`). -/
private theorem native_rows (k : ℕ) :
    Base.HRows (physGrid (List.replicate k Digit.three) .H) (2 * k + 4) 0 0 ∧
      Base.JRows (physGrid (List.replicate k Digit.three) .J) (2 * k + 3) := by
  have h := (baseStatement k).1
  have hmo : ((parentsAt (List.replicate k Digit.three)).current .odd).den + 1 =
      2 * (k : ℤ) + 3 := by
    rw [(Construction.baseChildren_threes k).2]; ring
  have hme : ((parentsAt (List.replicate k Digit.three)).current .even).den + 1 =
      2 * (k : ℤ) + 4 := by
    rw [(Construction.baseChildren_threes k).1]; ring
  simp only [BaseRows, hmo, hme] at h
  obtain ⟨-, -, ⟨j1, j2, j3, j4, j5, j6⟩, ⟨k1, k2, k3, k4, k5, k6⟩⟩ := h
  rw [physGrid_eq_chartGrid, physGrid_eq_chartGrid]
  simp only [nativeOf]
  exact ⟨⟨k1, k2, k3, k4, k5, by rw [k6]; ring⟩, ⟨j1, j2, j3, j4, j5, j6⟩⟩

/-! ### The rows on an ambient grid agreeing with a variant -/

private theorem rowsH (k : ℕ) {V U : ℤ → ℤ → ℤ}
    (hV : PartVariant (List.replicate k Digit.three) .H V)
    (hag : ∀ p ∈ physPart (List.replicate k Digit.three) .H, U p.1 p.2 = V p.1 p.2) :
    ∃ A B : ℤ, (A = 0 ∨ A = 1) ∧ (B = 0 ∨ B = 1) ∧ Base.HRows U (2 * k + 4) A B := by
  have g : ∀ j i : ℤ, -1 ≤ j → j ≤ 1 → 0 ≤ i → i ≤ 1 → U j i = V j i :=
    fun j i a b c d => hag (j, i) ((mem_physPart_H k _).2 ⟨a, b, c, d⟩)
  have e : ∀ A B, Base.HRows U (2 * k + 4) A B ↔ Base.HRows V (2 * k + 4) A B := by
    intro A B
    unfold Base.HRows
    rw [g (-1) 0 le_rfl (by norm_num) le_rfl (by norm_num), g 0 0 (by norm_num) (by norm_num)
      le_rfl (by norm_num), g 1 0 (by norm_num) le_rfl le_rfl (by norm_num),
      g (-1) 1 le_rfl (by norm_num) (by norm_num) le_rfl,
      g 0 1 (by norm_num) (by norm_num) (by norm_num) le_rfl,
      g 1 1 (by norm_num) le_rfl (by norm_num) le_rfl]
  simp only [e]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := (native_rows k).1
  rcases hV with rfl | ⟨-, c, hc, rfl⟩
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, n1, n2, n3, n4, n5, n6⟩
  · simp only [baseCorners, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨1, 0, Or.inr rfl, Or.inl rfl, ?_⟩
      unfold Base.HRows bump
      simp only [n1, n2, n3, n4, n5, n6, Prod.mk.injEq]
      norm_num
    · refine ⟨0, 1, Or.inl rfl, Or.inr rfl, ?_⟩
      unfold Base.HRows bump
      simp only [n1, n2, n3, n4, n5, n6, Prod.mk.injEq]
      norm_num

private theorem rowsJ (k : ℕ) {V U : ℤ → ℤ → ℤ}
    (hV : PartVariant (List.replicate k Digit.three) .J V)
    (hag : ∀ p ∈ physPart (List.replicate k Digit.three) .J, U p.1 p.2 = V p.1 p.2) :
    Base.JRows U (2 * k + 3) := by
  have g : ∀ j i : ℤ, 0 ≤ j → j ≤ 2 → 0 ≤ i → i ≤ 1 → U j i = V j i :=
    fun j i a b c d => hag (j, i) ((mem_physPart_J k _).2 ⟨a, b, c, d⟩)
  have hV' : V = physGrid (List.replicate k Digit.three) .J := by
    rcases hV with h | ⟨-, c, hc, -⟩
    · exact h
    · simp [baseCorners] at hc
  subst hV'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := (native_rows k).2
  unfold Base.JRows
  rw [g 0 0 le_rfl (by norm_num) le_rfl (by norm_num), g 1 0 (by norm_num) (by norm_num) le_rfl
    (by norm_num), g 2 0 (by norm_num) le_rfl le_rfl (by norm_num),
    g 0 1 le_rfl (by norm_num) (by norm_num) le_rfl,
    g 1 1 (by norm_num) (by norm_num) (by norm_num) le_rfl,
    g 2 1 (by norm_num) le_rfl (by norm_num) le_rfl]
  exact ⟨n1, n2, n3, n4, n5, n6⟩

/-! ### The printed base values of the alternates -/

private theorem family_doms_alt (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
      (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hdao, hdae⟩ := hT
  exact ⟨hdao.trans (JointFamilyPaper.paper_altBdry w).1,
    hdae.trans (JointFamilyPaper.paper_altBdry w).2⟩

private theorem family_alt_base_cond (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    SurgicalAlt.PaperAltBaseCond w (f w).aOdd (f w).aEven :=
  ConnectedL.base_alt_cond JointFamilyPaper.paperJointData JointFamilyPaper.paper_altBase f w
    (hf w).1 hw

/-- The even alternate tile at `3^k` with its printed values (Lemma 6.4). -/
private theorem evenAlt_threes (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (z : Site)
    (hz : z ∈ TileType.H.tile (List.replicate k Digit.three)) :
    z ∈ Construction.paperStairAltTile (2 * (k : ℤ) + 3) ∧
      (TileType.H.odometer f (List.replicate k Digit.three)).val z =
        Construction.paperStairAltValue (2 * (k : ℤ) + 3) z := by
  have hbase := family_alt_base_cond f hf _ (isBase_threes k)
  have hz' : z ∈ (f (List.replicate k Digit.three)).aEven.dom := by
    rw [(family_doms_alt f hf _).2]; exact_mod_cast hz
  have hc : (∀ x : Site, x ∈ (f (List.replicate k Digit.three)).aEven.dom ↔
        x ∈ Construction.paperStairAltTile (2 * (k : ℤ) + 3)) ∧
      ∀ x ∈ (f (List.replicate k Digit.three)).aEven.dom,
        (f (List.replicate k Digit.three)).aEven.val x =
          Construction.paperStairAltValue (2 * (k : ℤ) + 3) x := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨-, -, hd, hv⟩ := hbase.1 rfl
      exact ⟨fun x => by simpa using hd x, fun x hx => by simpa using hv x hx⟩
    · obtain ⟨-, -, hd, hv⟩ := hbase.2.1 k hk rfl
      exact ⟨hd, hv⟩
  exact ⟨(hc.1 z).1 hz', hc.2 z hz'⟩

/-- The odd alternate tile at `3^k`, `k ≥ 1`, with its printed values (Lemma 6.9, read at the
site minus `(1,1)`). -/
private theorem oddAlt_threes (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) (z : Site)
    (hz : z ∈ TileType.J.tile (List.replicate k Digit.three)) :
    z - (1, 1) ∈ Construction.paperLadderAltTile (2 * (k : ℤ) + 2) ∧
      (TileType.J.odometer f (List.replicate k Digit.three)).val z =
        Construction.paperLadderAltValue (2 * (k : ℤ) + 2) (z - (1, 1)) := by
  obtain ⟨hd, hv, -, -⟩ := (family_alt_base_cond f hf _ (isBase_threes k)).2.1 k hk rfl
  have hz' : z ∈ (f (List.replicate k Digit.three)).aOdd.dom := by
    rw [(family_doms_alt f hf _).1]; exact_mod_cast hz
  exact ⟨(hd z).1 hz', hv z hz'⟩

/-- The odd alternate tile at the empty word with its printed values (Lemma 6.5 with parameter
three, read at the site plus `(0,1)`). -/
private theorem oddAlt_nil (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (z : Site)
    (hz : z ∈ TileType.J.tile []) :
    z + (0, 1) ∈ Construction.paperNearStairAltTile 3 ∧
      (TileType.J.odometer f []).val z = Construction.paperNearStairAltValue 3 (z + (0, 1)) := by
  obtain ⟨hd, hv, -, -⟩ := (family_alt_base_cond f hf [] (Or.inl rfl)).1 rfl
  have hz' : z ∈ (f []).aOdd.dom := by
    rw [(family_doms_alt f hf _).1]; exact_mod_cast hz
  exact ⟨(hd z).1 hz', hv z hz'⟩

/-! ### The printed tiles against the readings -/

/-- The alternate staircase of `3^k` (Lemma 6.4, `d = m - 1`) off the four omitted sites is read
by `Base.hF`. -/
private theorem stairAlt_reading {m x y : ℤ} (hm : 4 ≤ m)
    (h : (x, y) ∈ Construction.paperStairAltTile (m - 1))
    (hne : ¬ (x = 3 ∧ (y = m - 1 ∨ y = m)) ∧ ¬ (x = 2 - m ∧ (y = 0 ∨ y = -1))) :
    Base.hDom m x y ∧
      Construction.paperStairAltValue (m - 1) (x, y) = Base.hF m x y - y * (y + 1) / 2 := by
  simp only [Construction.paperStairAltTile, Construction.paperStairAltA,
    Construction.paperStairAltB, Construction.paperStairAltC, Construction.paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq] at h
  refine ⟨by unfold Base.hDom Base.hRange; omega, ?_⟩
  simp only [Construction.paperStairAltValue, Construction.paperStairAltA,
    Construction.paperStairAltB, Set.indicator_apply, Set.mem_union, Set.mem_setOf_eq, Base.hF]
  generalize y * (y + 1) / 2 = t
  split_ifs <;> omega

/-- The alternate doubled staircase of `3^k`, `k ≥ 1` (Lemma 6.9, `d = m - 1`, read at the site
minus `(1,1)`), is read by `Base.jF`. -/
private theorem ladderAlt_reading {m x y : ℤ} (hm : 5 ≤ m)
    (h : (x - 1, y - 1) ∈ Construction.paperLadderAltTile (m - 1)) :
    Base.jDom m x y ∧ Construction.paperLadderAltValue (m - 1) (x - 1, y - 1) =
      Base.jF m x y - y * (y + 1) / 2 := by
  simp only [Construction.paperLadderAltTile, Construction.paperLadderAltA,
    Construction.paperLadderAltB, Construction.paperLadderAltC, Construction.paperLadderAltD,
    Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
    Prod.ext_iff] at h
  refine ⟨by unfold Base.jDom Base.jHalf; omega, ?_⟩
  unfold Construction.paperLadderAltValue
  dsimp only
  rw [tri_pred]
  simp only [Construction.paperLadderAltA, Construction.paperLadderAltB, Set.indicator_apply,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.ext_iff,
    Base.jF, Base.jHalfF]
  generalize y * (y + 1) / 2 = t
  split_ifs <;> omega

/-- The omitted sites of `J` at the empty word: `(3,0), (3,1), (4,0), (4,1), (4,2)` and their
half-turns about `(3, 5)`. -/
private def jNilOmit (x y : ℤ) : Prop :=
  (x = 3 ∧ (y = 0 ∨ y = 1)) ∨ (x = 4 ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨
    (x = 0 ∧ (y = 5 ∨ y = 4)) ∨ (x = -1 ∧ (y = 5 ∨ y = 4 ∨ y = 3))

/-- The alternate near-one staircase of the empty word (Lemma 6.5 with parameter three, read at
the site plus `(0,1)`) off the omitted sites is read by `Base.jF` with `m = 3`. -/
private theorem nearStairAlt_reading {x y : ℤ}
    (h : (x, y + 1) ∈ Construction.paperNearStairAltTile 3) (hne : ¬ jNilOmit x y) :
    Base.jDom 3 x y ∧
      Construction.paperNearStairAltValue 3 (x, y + 1) = Base.jF 3 x y - y * (y + 1) / 2 := by
  simp only [Construction.paperNearStairAltTile, Construction.paperNearStairAltA,
    Construction.paperNearStairAltB, Construction.paperNearStairAltC,
    Construction.paperNearStairAltD, Set.mem_union, Set.mem_setOf_eq] at h
  have hx1 : -1 ≤ x := by omega
  have hx2 : x ≤ 4 := by omega
  have hy1 : 0 ≤ y := by omega
  have hy2 : y ≤ 5 := by omega
  unfold jNilOmit at hne
  interval_cases x <;> interval_cases y <;>
    simp_all [Base.jDom, Base.jHalf, Base.jF, Base.jHalfF, Construction.paperNearStairAltValue,
      Construction.paperNearStairAltA, Construction.paperNearStairAltB]

/-! ### The omissions -/

private theorem physCentre_H_threes (k : ℕ) :
    physCentre (List.replicate k Digit.three) .H = (1 - 2 * (k : ℤ), 2 * (k : ℤ) + 3) := by
  simp [physCentre, physD, physV, parents_threes, wordSign, List.count_replicate,
    Construction.texV1Odd, Construction.texV1Even, Construction.texV2]
  constructor <;> ring

private theorem physCentre_J_nil : physCentre [] .J = (3, 5) := by
  have e := parents_threes 0
  simp only [List.replicate_zero] at e
  simp [physCentre, physD, physV, wordSign, e, Construction.texV1Odd,
    Construction.texV1Even, Construction.texV2]

/-- Off the omissions of `H` at `3^k` the four sites `(3, d), (3, d + 1), (1 - d, 0),
`(1 - d, -1)` do not occur. -/
private theorem not_special_H (k : ℕ) {x y : ℤ}
    (h : (x, y) ∉ baseOmit (List.replicate k Digit.three) .H) :
    ¬ (x = 3 ∧ (y = 2 * k + 4 - 1 ∨ y = 2 * k + 4)) ∧
      ¬ (x = 2 - (2 * k + 4) ∧ (y = 0 ∨ y = -1)) := by
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq, physCentre_H_threes,
    fracEven_threes, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, not_or, not_and] at h
  have hb := isBase_threes k
  obtain ⟨h1, h2⟩ := h
  have h1' := h1 hb
  have h2' := h2 hb
  refine ⟨fun ⟨hx, hy⟩ => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · rcases hy with hy | hy
    · exact h1'.1 hx (by omega)
    · exact h1'.2 hx (by omega)
  · rcases hy with hy | hy
    · exact h2'.1 (by omega) (by omega)
    · exact h2'.2 (by omega) (by omega)

private theorem not_special_J_nil {x y : ℤ} (h : (x, y) ∉ baseOmit [] .J) :
    ¬ jNilOmit x y := by
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq, physCentre_J_nil,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, true_and, not_or] at h
  unfold jNilOmit
  omega

/-! ### The periods of the native grids -/

/-- A shift fixing the physical profile is a period of the physical `F`
(`Ffun_shiftGrid`). -/
private theorem Ffun_period {w : Word} (hw : Physical w) {t : TileType} {n b α β K : ℤ}
    (hP : (physProfile w t).shift n b α β K = physProfile w t) (hα : (2 : ℤ) ∣ α) (z : Site) :
    Ffun (physGrid w t) (z + (α + 2 * b - β - n, β + n)) =
      Ffun (physGrid w t) z + b * z.1 + (b + n) * z.2 +
        (b * α + b ^ 2 + n * β + n * (n + 1) / 2 - K) := by
  have hs : shiftGrid (physGrid w t) n b α β K = physGrid w t := by
    unfold physGrid
    rw [← gridFun_shift (admissible_physProfile_of w t) (by exact_mod_cast hα)
      (by exact_mod_cast one_dvd β), hP]
  have := Ffun_shiftGrid (physGrid w t) n b α β K
    (Base.extrema_of_ambient (ambient_physGrid hw t)) (even_iff_two_dvd.2 hα) z
  rwa [hs] at this

/-- The period `X = (d, 1)` of `H` at `3^k`, with `c_X = 0` (fl-a 970–972), read on `F`. -/
private theorem Ffun_period_H (k : ℕ) (z : Site) :
    Ffun (physGrid (List.replicate k Digit.three) .H) (z + (2 * (k : ℤ) + 3, 1)) =
      Ffun (physGrid (List.replicate k Digit.three) .H) z + z.2 + 1 := by
  have hP : (physProfile (List.replicate k Digit.three) .H).shift 1 0 (2 * k + 4) 0 0 =
      physProfile (List.replicate k Digit.three) .H := by
    simp only [physProfile, Profile.shift, numProfile, TileType.frac, fracEven_threes, sigNum,
      tauNum, kapNum, Profile.mk.injEq]
    push_cast
    refine ⟨trivial, by ring, by ring, by ring⟩
  have := Ffun_period (physical_threes k) hP ⟨k + 2, by ring⟩ z
  rw [show ((2 * (k : ℤ) + 4 + 2 * 0 - 0 - 1, 0 + 1) : Site) = (2 * (k : ℤ) + 3, 1) by
    ext <;> simp only <;> ring] at this
  rw [this]
  ring

/-- The period `Y = (-1, 3)` of `J` at the empty word (fl-a 973–975), read on `F`. -/
private theorem Ffun_period_J_nil (z : Site) :
    Ffun (physGrid [] .J) (z + (-1, 3)) = Ffun (physGrid [] .J) z + z.1 + z.2 + 1 := by
  have hP : (physProfile [] .J).shift 0 1 0 3 0 = physProfile [] .J := by
    have e := fracOdd_threes 0
    simp only [List.replicate_zero] at e
    simp only [physProfile, Profile.shift, numProfile, TileType.frac, e, sigNum, tauNum,
      kapNum, Profile.mk.injEq]
    simp only [wordSign, List.count_nil, pow_zero, if_true]
    push_cast
    refine ⟨trivial, by ring, by ring, by ring⟩
  have := Ffun_period (Or.inl rfl) hP ⟨0, by ring⟩ z
  rw [show ((0 + 2 * 1 - 3 - 0, 3 + 0) : Site) = (-1, 3) by ext <;> simp] at this
  rw [this]
  ring

/-! ### Lemma "Base readings" and the identification for `H` and `J` -/

/-- **Lemma "Base readings"** for the even alternate `H` at `3^k` (fl-a 824–850): the base part,
also with a unit increase at its lower left or upper right corner, determines the tile odometer
off the omitted sites `(3, d), (3, d + 1)` and their half-turns. -/
theorem baseDetAt_H_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    BaseDetAt f (List.replicate k Digit.three) .H := by
  refine ⟨0, fun V hV U hU hag z hz => ?_⟩
  obtain ⟨A, B, hA, hB, hr⟩ := rowsH k hV hag
  obtain ⟨ht, hv⟩ := evenAlt_threes f hf k z hz.1
  obtain ⟨x, y⟩ := z
  have hne := not_special_H k hz.2
  obtain ⟨hd, he⟩ := stairAlt_reading (m := 2 * (k : ℤ) + 4) (by omega)
    (by rw [show 2 * (k : ℤ) + 4 - 1 = 2 * k + 3 by ring]; exact ht) hne
  rw [show 2 * (k : ℤ) + 4 - 1 = 2 * k + 3 by ring] at he
  show invField U (x, y) = _ + 0
  unfold invField
  rw [Base.coreH hU (by omega) (by omega) hA hB hr x y hd, hv, he]
  ring

/-- The base case of the identification for `H` at `3^k` (fl-a 970–972): the physical inverse
is the tile odometer on the whole tile; the omitted sites are read through the period
`X = (d, 1)` with `c_X = 0`. -/
theorem identAt_H_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    IdentAt f (List.replicate k Digit.three) .H := by
  refine ⟨0, fun z hz => ?_⟩
  set U := physGrid (List.replicate k Digit.three) .H with hUdef
  have hU : Ambient U := ambient_physGrid (physical_threes k) .H
  have core := Base.coreH hU (m := 2 * (k : ℤ) + 4) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
    (native_rows k).1
  have per : ∀ a b : ℤ, Ffun U (a + (2 * k + 3), b + 1) = Ffun U (a, b) + b + 1 := by
    intro a b
    have := Ffun_period_H k (a, b)
    simpa only [Prod.mk_add_mk] using this
  obtain ⟨ht, hv⟩ := evenAlt_threes f hf k z hz
  rw [hv, add_zero]
  obtain ⟨x, y⟩ := z
  by_cases hs : (x = 3 ∧ (y = 2 * k + 3 ∨ y = 2 * k + 4)) ∨
      (x = 2 - (2 * k + 4) ∧ (y = 0 ∨ y = -1))
  · unfold invField Construction.paperStairAltValue
    dsimp only
    simp only [Set.indicator_apply, Construction.paperStairAltA, Construction.paperStairAltB,
      Set.mem_union, Set.mem_setOf_eq]
    rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have h1 := per (-2 * k) (2 * k + 2)
      have h2 := core (-2 * k) (2 * k + 2) (by unfold Base.hDom Base.hRange; omega)
      rw [show -2 * (k : ℤ) + (2 * k + 3) = 3 by ring,
        show 2 * (k : ℤ) + 2 + 1 = 2 * k + 3 by ring] at h1
      unfold Base.hF at h2
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at h2
      split_ifs <;> omega
    · have h1 := per (-2 * k) (2 * k + 3)
      have h2 := core (-2 * k) (2 * k + 3) (by unfold Base.hDom Base.hRange; omega)
      rw [show -2 * (k : ℤ) + (2 * k + 3) = 3 by ring,
        show 2 * (k : ℤ) + 3 + 1 = 2 * k + 4 by ring] at h1
      unfold Base.hF at h2
      rw [if_pos (by omega)] at h2
      split_ifs <;> omega
    · have h1 := per (2 - (2 * k + 4)) 0
      have h2 := core 1 1 (by unfold Base.hDom Base.hRange; omega)
      rw [show 2 - (2 * (k : ℤ) + 4) + (2 * k + 3) = 1 by ring,
        show (0 : ℤ) + 1 = 1 by norm_num] at h1
      unfold Base.hF at h2
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at h2
      split_ifs <;> omega
    · have h1 := per (2 - (2 * k + 4)) (-1)
      have h2 := core 1 0 (by unfold Base.hDom Base.hRange; omega)
      rw [show 2 - (2 * (k : ℤ) + 4) + (2 * k + 3) = 1 by ring] at h1
      norm_num at h1
      unfold Base.hF at h2
      rw [if_neg (by omega), if_neg (by omega)] at h2
      split_ifs <;> omega
  · obtain ⟨hd, he⟩ := stairAlt_reading (m := 2 * (k : ℤ) + 4) (x := x) (y := y) (by omega)
      (by rw [show 2 * (k : ℤ) + 4 - 1 = 2 * k + 3 by ring]; exact ht)
      ⟨fun h => hs (Or.inl ⟨h.1, by omega⟩), fun h => hs (Or.inr h)⟩
    rw [show 2 * (k : ℤ) + 4 - 1 = 2 * k + 3 by ring] at he
    unfold invField
    rw [core x y hd, he]

/-- **Lemma "Base readings"** for the odd alternate `J` at `3^k`, `k ≥ 1` (fl-a 824–837): the
base part determines the tile odometer on the whole tile. -/
theorem baseDetAt_J_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) :
    BaseDetAt f (List.replicate k Digit.three) .J := by
  refine ⟨0, fun V hV U hU hag z hz => ?_⟩
  have hr := rowsJ k hV hag
  obtain ⟨ht, hv⟩ := oddAlt_threes f hf k hk z hz.1
  obtain ⟨x, y⟩ := z
  obtain ⟨hd, he⟩ := ladderAlt_reading (m := 2 * (k : ℤ) + 3) (x := x) (y := y) (by omega)
    (by rw [show 2 * (k : ℤ) + 3 - 1 = 2 * k + 2 by ring]; simpa using ht)
  rw [show 2 * (k : ℤ) + 3 - 1 = 2 * k + 2 by ring] at he
  show invField U (x, y) = _ + 0
  unfold invField
  rw [Base.coreJ hU (by omega) (by omega) hr x y hd, hv,
    show ((x, y) : Site) - (1, 1) = (x - 1, y - 1) from rfl, he]
  ring

/-- **Lemma "Base readings"** for the odd alternate `J` at the empty word (fl-a 838–841, the
table for parameter three): the base part determines the tile odometer off the omitted sites
`(3,0), (3,1), (4,0), (4,1), (4,2)` and their half-turns. -/
theorem baseDetAt_J_nil {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) : BaseDetAt f [] .J := by
  refine ⟨0, fun V hV U hU hag z hz => ?_⟩
  have hr : Base.JRows U 3 := by simpa using rowsJ 0 hV hag
  obtain ⟨ht, hv⟩ := oddAlt_nil f hf z hz.1
  obtain ⟨x, y⟩ := z
  obtain ⟨hd, he⟩ := nearStairAlt_reading (x := x) (y := y) (by simpa using ht)
    (not_special_J_nil hz.2)
  show invField U (x, y) = _ + 0
  unfold invField
  rw [Base.coreJ hU (by norm_num) (by norm_num) hr x y hd, hv,
    show ((x, y) : Site) + (0, 1) = (x, y + 1) by ext <;> simp, he]
  ring

/-- **Lemma "Base readings"** for the odd alternate `J` at every base word `3^k`. -/
theorem baseDetAt_J_base {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    BaseDetAt f (List.replicate k Digit.three) .J := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact baseDetAt_J_nil hf
  · exact baseDetAt_J_threes hf k hk

/-- The base case of the identification for `J` at `3^k`, `k ≥ 1`: the physical inverse is the
tile odometer on the whole tile. -/
theorem identAt_J_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) :
    IdentAt f (List.replicate k Digit.three) .J := by
  obtain ⟨c, h⟩ := baseDetAt_J_threes hf k hk
  refine ⟨c, fun x hx => h _ (Or.inl rfl) _ (ambient_physGrid (physical_threes k) .J)
    (fun _ _ => rfl) x ⟨hx, ?_⟩⟩
  simp [baseOmit, baseOmitListed, show List.replicate k Digit.three ≠ [] by
    rcases k with _ | k
    · omega
    · simp]

/-- The base case of the identification for `J` at the empty word (fl-a 973–975): the physical
inverse is the tile odometer on the whole tile; the omitted sites are read through the period
`Y = (-1, 3)`, which adds `x - 2y - 5`. -/
theorem identAt_J_nil {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) : IdentAt f [] .J := by
  refine ⟨0, fun z hz => ?_⟩
  set U := physGrid [] .J with hUdef
  have hU : Ambient U := ambient_physGrid (Or.inl rfl) .J
  have core := Base.coreJ hU (m := 3) (by norm_num) (by norm_num) (by simpa using (native_rows 0).2)
  have p1 : ∀ a b : ℤ, Ffun U (a - 1, b + 3) = Ffun U (a, b) + a + b + 1 := by
    intro a b
    have := Ffun_period_J_nil (a, b)
    simpa only [Prod.mk_add_mk, ← sub_eq_add_neg] using this
  obtain ⟨ht, hv⟩ := oddAlt_nil f hf z hz
  rw [hv, add_zero]
  obtain ⟨x, y⟩ := z
  rw [show ((x, y) : Site) + (0, 1) = (x, y + 1) by ext <;> simp] at ht ⊢
  unfold invField
  dsimp only
  by_cases hs : jNilOmit x y
  · unfold jNilOmit at hs
    have fin : ∀ a b : ℤ, Base.jDom 3 a b → Ffun U (a, b) = Base.jF 3 a b := core
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have e := fin 2 (y + 3) (by unfold Base.jDom Base.jHalf; omega)
      have h1 := p1 3 y
      rcases h with rfl | rfl <;>
        norm_num [Base.jF, Base.jHalfF, Construction.paperNearStairAltValue,
          Construction.paperNearStairAltA, Construction.paperNearStairAltB] at e h1 ⊢ <;> omega
    · have e := fin 3 (y + 3) (by unfold Base.jDom Base.jHalf; omega)
      have h1 := p1 4 y
      rcases h with rfl | rfl | rfl <;>
        norm_num [Base.jF, Base.jHalfF, Construction.paperNearStairAltValue,
          Construction.paperNearStairAltA, Construction.paperNearStairAltB] at e h1 ⊢ <;> omega
    · have e := fin 1 (y - 3) (by unfold Base.jDom Base.jHalf; omega)
      have h1 := p1 1 (y - 3)
      rcases h with rfl | rfl <;>
        norm_num [Base.jF, Base.jHalfF, Construction.paperNearStairAltValue,
          Construction.paperNearStairAltA, Construction.paperNearStairAltB] at e h1 ⊢ <;> omega
    · have e := fin 0 (y - 3) (by unfold Base.jDom Base.jHalf; omega)
      have h1 := p1 0 (y - 3)
      rcases h with rfl | rfl | rfl <;>
        norm_num [Base.jF, Base.jHalfF, Construction.paperNearStairAltValue,
          Construction.paperNearStairAltA, Construction.paperNearStairAltB] at e h1 ⊢ <;> omega
  · obtain ⟨hd, he⟩ := nearStairAlt_reading ht hs
    rw [core x y hd, he]

/-- The base case of the identification for `J` at every base word `3^k`. -/
theorem identAt_J_base {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    IdentAt f (List.replicate k Digit.three) .J := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact identAt_J_nil hf
  · exact identAt_J_threes hf k hk

/-! ### The extra rectangle of `H` -/

/-- The extra rectangle of `H` at `3^k` (fl-a 797–798, 848–849): with the upper right increase
the base part determines `F = y` on `[d, d + 2] × [0, 2]`, by the square with `B = 1`. -/
theorem baseExtraH_threes (k : ℕ) : BaseExtraH (List.replicate k Digit.three) := by
  intro U hU hag z hz
  have hV : PartVariant (List.replicate k Digit.three) .H
      (bump (1, 1) (physGrid (List.replicate k Digit.three) .H)) :=
    Or.inr ⟨isBase_threes k, (1, 1), by simp [baseCorners], rfl⟩
  have g : ∀ j i : ℤ, -1 ≤ j → j ≤ 1 → 0 ≤ i → i ≤ 1 →
      U j i = bump (1, 1) (physGrid (List.replicate k Digit.three) .H) j i :=
    fun j i a b c d => hag (j, i) ((mem_physPart_H k _).2 ⟨a, b, c, d⟩)
  obtain ⟨-, n2, n3, -, n5, n6⟩ := (native_rows k).1
  have h00 : U 0 0 = 0 := by
    rw [g 0 0 (by norm_num) (by norm_num) le_rfl (by norm_num)]; simp [bump, n2]
  have h10 : U 1 0 = 0 := by
    rw [g 1 0 (by norm_num) le_rfl le_rfl (by norm_num)]; simp [bump, n3]
  have h01 : U 0 1 = 1 := by
    rw [g 0 1 (by norm_num) (by norm_num) (by norm_num) le_rfl]; simp [bump, n5]
  have h11 : U 1 1 = 2 * k + 4 + 1 + 1 := by
    rw [g 1 1 (by norm_num) le_rfl (by norm_num) le_rfl]; simp [bump, n6]; ring
  obtain ⟨x, y⟩ := z
  simp only [fracEven_threes, Set.mem_setOf_eq] at hz
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hz
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  have hA0 : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
  have hB1 : (1 : ℤ) = 0 ∨ (1 : ℤ) = 1 := Or.inr rfl
  unfold invField
  dsimp only
  have Base.hF : Ffun U (x, y) = y := by
    by_cases he : EvenSite (x, y)
    · rw [square_F hL hC (m := 2 * (k : ℤ) + 4) (by omega) hA0 hB1 h00 h10 h01 h11 x y
        (by omega) (by omega) hy1 (by omega) he (by omega)
        (by unfold EvenSite at he; simp only at he; omega)]
      omega
    · rw [Ffun_of_not_even he, square_W hL hC (m := 2 * (k : ℤ) + 4) hA0 hB1 h00 h10 h01 h11
        x y (by omega) (by omega) hy1 (by omega) (by omega) (by omega)]
      omega
  rw [Base.hF]

/-! ### Lemma "Base readings" -/

/-- **Lemma "Base readings"** and the base case of the identification (fl-a 786–850,
966–975): at every base word `3^k` and tile type, the base part determines the tile odometer
off the omissions (also with a corner increase), the physical inverse agrees with the tile
odometer on the whole tile, and with the upper right increase the base part of `H` determines
`F = y` on the extra rectangle. -/
theorem baseReadingsStatement : BaseReadingsStatement := by
  intro f hf k t
  refine ⟨?_, ?_, baseExtraH_threes k⟩
  · cases t
    · exact baseDetAt_P_base hf k
    · exact baseDetAt_Q_threes hf k
    · exact baseDetAt_J_base hf k
    · exact baseDetAt_H_threes hf k
  · cases t
    · exact identAt_P_base hf k
    · exact identAt_Q_threes hf k
    · exact identAt_J_base hf k
    · exact identAt_H_threes hf k

end FLatticePaper.Section9.Ident
