import FLatticePaper.Tiles.LStepBaseMinus
import FLatticePaper.Tiles.LPairBase

/-! # The separations of the new pieces of the even L-corrections at the double prefix

At `w = 2^(t+1) 3^K` the side vectors of `2^(t+1)` are `v_{p,1} = (2t+4, 2t+2)` and `v_{p,2} = (-1, 2t+3)`, with
`Δ = [v_{p,1}, v_{p,2}] = 4t² + 16t + 14`. Read from the definition (`LStepDouble.evenPs_double`), every piece of the even
L-correction of either sign is placed at `c + a v_{p,2} + b v_{p,1}` for an explicit `c` and integers `a`, `b` (`entry_m`,
`entry_p`): for `-` the stems at `(0,2) + (2K+1) v_{p,2} + j v_{p,1}`, the enlarged piece at `(1,1) + (2K+2) v_{p,2} +
(K+1) v_{p,1}` and the heads at `(1,3) + (2K-i) v_{p,2} + K v_{p,1}`; for `+` the stems at `(1,1) + (K-j) v_{p,1}`, the bridge at
`0`, the enlarged piece at `(1,1)` and the heads at `(0,2) + i v_{p,2}`. In the coordinates `λ = [v_{p,1}, z]` and
`μ = [z, v_{p,2}]` such a piece fills the box of its tile moved by `a Δ` in `λ` and by `b Δ` in `μ` (`box`); the boxes of the odd
tile of `2^t`, the one tile, the enlarged one tile and the alternate odd tile of `2^t` are exact (`box_stem`, `box_one`,
`box_enl`, `box_head`, from the `λ`-ranges of `LPairBase`). So the new first stem is apart in `μ` from every piece of index
`≥ 2`, and the two new heads are apart in `λ` from the stems, the bridge and the enlarged piece; two heads two or more steps
apart are disjoint (`LBaseHeads.heads_apart`). The only meeting left is the first new head with the second stem at `K = 1` and
the short length, in one point of the first head outside its exceptional set (`meet_m`, `meet_p`). This is
`LStepDouble.BaseStepSepInput` (`baseStepSep`). -/

namespace FLatticePaper.Tiles.LStepSepEven

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open FLatticePaper.Tiles.SurgicalAlt (AltCoeff)
open FLatticePaper.Tiles.CorrectedCellsBands (cross)
open FLatticePaper.Tiles.LCorrecProps (altOddT)
open FLatticePaper.Tiles.LBaseHeads (twos step)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.LSidesEvenK (wk)
open FLatticePaper.Tiles.LSidesEvenV (lv_p1DPlus lv_p1DMinus lv_vP2)
open FLatticePaper.Tiles.LStepDouble
open FLatticePaper.Tiles.EvenPlusPairs (mem_nstairF_explicit mem_altTile_explicit)
open FLatticePaper.Tiles.EvenPlusBase (placed_iff pbc_two_stem pal_two_head mem_nstairN_iff)
open FLatticePaper.Tiles.LStepBaseMinus (vP1_two vP2_two vQ1_two vQ2_two)

/-! ### The strip coordinates at `2^(t+1)` -/

/-- The first side vector `v_{p,1}` of `2^(t+1)`. -/
def vA (t : ℕ) : Site := (2 * (t : ℤ) + 4, 2 * (t : ℤ) + 2)

/-- The second side vector `v_{p,2}` of `2^(t+1)`. -/
def vB (t : ℕ) : Site := (-1, 2 * (t : ℤ) + 3)

/-- `Δ = [v_{p,1}, v_{p,2}]`. -/
def dl (t : ℕ) : ℤ := 4 * (t : ℤ) ^ 2 + 16 * t + 14

/-- `z` lies in the box `[l, h] × [l', h']` of the coordinates `λ = [v_{p,1}, z]` and `μ = [z, v_{p,2}]`. -/
def InBox (t : ℕ) (l h l' h' : ℤ) (z : Site) : Prop :=
  l ≤ cross (vA t) z ∧ cross (vA t) z ≤ h ∧ l' ≤ cross z (vB t) ∧ cross z (vB t) ≤ h'

/-- **A placed piece fills the box of its tile moved by its offset**: by `a Δ` in `λ` and `b Δ` in `μ` for the offset
`c + a v_{p,2} + b v_{p,1}`. -/
theorem box (t : ℕ) {q : Piece} {c : Site} {a b l h l' h' : ℤ} (hoff : q.off = c + a • vB t + b • vA t)
    (hT : ∀ y ∈ q.odo.dom, InBox t l h l' h' y) {x : Site} (hx : x ∈ q.placed) :
    InBox t (l + cross (vA t) c + a * dl t) (h + cross (vA t) c + a * dl t) (l' + cross c (vB t) + b * dl t)
      (h' + cross c (vB t) + b * dl t) x := by
  obtain ⟨h1, h2, h3, h4⟩ := hT _ ((placed_iff q x).1 hx)
  have e1 : cross (vA t) (x - q.off) = cross (vA t) x - (cross (vA t) c + a * dl t) := by
    rw [hoff]
    simp only [cross, vA, vB, dl, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have e2 : cross (x - q.off) (vB t) = cross x (vB t) - (cross c (vB t) + b * dl t) := by
    rw [hoff]
    simp only [cross, vA, vB, dl, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The boxes of the four tiles -/

theorem box_stem (t : ℕ) (y : Site) (hy : y ∈ nstairN (2 * (t : ℤ) + 3)) :
    InBox t (-(4 * (t : ℤ) + 4)) (4 * (t : ℤ) ^ 2 + 16 * t + 12) 0 (4 * (t : ℤ) ^ 2 + 18 * t + 16) y := by
  have hy' : y ∈ oddTile (twos t) := by
    show y ∈ oddTile (List.replicate t Digit.two)
    rw [SiteBase.oddTile_rep_two]
    exact hy
  obtain ⟨l1, l2⟩ := LPairBase.lam_odd_twos t y hy'
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  rw [mem_nstairN_iff] at hy
  obtain ⟨a, b⟩ := y
  rw [Prod.mk_add_mk, add_zero, mem_nstairF_explicit _ _ _ ht] at hy
  refine ⟨l1, l2, ?_⟩
  simp only [cross, vB]
  rcases hy with h | h | h <;> constructor <;> nlinarith

theorem alt_of (t : ℕ) (y : Site)
    (hy : y + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (t : ℤ) + 3)) : y ∈ altOddT (twos t) := by
  rw [LBaseHeads.head_shape, mem_shift]
  have e : y - ((0 : ℤ), (-1 : ℤ)) = y + ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  rw [e, PaperAltDomains.nearStairAltF_iff (2 * (t : ℤ) + 3) (by omega)]
  exact hy

theorem box_head (t : ℕ) (y : Site) (hy : y ∈ altOddT (twos t)) :
    InBox t (-(4 * (t : ℤ) + 8)) (8 * (t : ℤ) ^ 2 + 28 * t + 22) 0 (4 * (t : ℤ) ^ 2 + 18 * t + 14) y := by
  obtain ⟨l1, l2⟩ := LPairBase.lam_alt_twos t y hy
  obtain ⟨s1, s2⟩ := LDisjointBase.head_s_twos t y hy
  rw [LDisjointBase.bO_twos] at s1 s2
  exact ⟨l1, l2, s1, s2⟩

theorem box_one (t : ℕ) (y : Site) (hy : y ∈ oneTile) :
    InBox t (-(2 * (t : ℤ) + 2)) (2 * (t : ℤ) + 4) 0 (2 * (t : ℤ) + 4) y := by
  obtain ⟨l1, l2⟩ := LPairBase.lam_one t y hy
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  refine ⟨l1, l2, ?_⟩
  simp only [oneTile, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> simp only [cross, vB] <;> constructor <;> linarith

theorem box_enl (t : ℕ) (y : Site) (hy : y ∈ enlOdo.dom) :
    InBox t (-(4 * (t : ℤ) + 6)) (4 * (t : ℤ) + 6) (-(2 * (t : ℤ) + 2)) (2 * (t : ℤ) + 4) y := by
  obtain ⟨l1, l2⟩ := LPairBase.lam_enl t y hy
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  refine ⟨l1, l2, ?_⟩
  simp only [enlOdo, tileShape, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cross, vB] <;> constructor <;> linarith

/-- **Two heads two or more steps apart do not meet.** -/
theorem heads_disj (t : ℕ) (H : PartialOdometer)
    (hH : ∀ y, y ∈ H.dom ↔ y + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (t : ℤ) + 3))
    {p q : Piece} (hp : p.odo = H) (hq : q.odo = H) (n : ℤ) (hn : 2 ≤ n) (hoff : p.off = q.off + n • vB t)
    {x : Site} (hxp : x ∈ p.placed) (hxq : x ∈ q.placed) : False := by
  have h1 : x - p.off ∈ H.dom := by rw [← hp]; exact (placed_iff p x).1 hxp
  have h2 : x - q.off ∈ H.dom := by rw [← hq]; exact (placed_iff q x).1 hxq
  have e : x - q.off = x - p.off + n • step t := by
    rw [hoff, show step t = vB t from rfl]
    abel
  rw [e] at h2
  exact LBaseHeads.heads_apart t n hn _ (alt_of t _ ((hH _).1 h1)) (alt_of t _ ((hH _).1 h2))

/-! ### The offsets -/

theorem altOff_two (t : ℕ) (c : AltCoeff) :
    altOff (List.replicate (t + 1) Digit.two) c =
      ((2 * (t : ℤ) + 4) * c.1 - c.2.1 + c.2.2.1,
        (2 * (t : ℤ) + 2) * c.1 + (2 * (t : ℤ) + 3) * c.2.1 + c.2.2.1 + 2 * c.2.2.2) := by
  ext <;> simp [altOff, SurgicalAlt.coeffOff, vP1_two, vP2_two, vQ1_two, vQ2_two] <;> ring

theorem off_init (t K : ℕ) (plus : Bool) :
    evenLInitOff (wk (List.replicate (t + 1) Digit.two) K) plus =
      if plus then ((1 : ℤ), (1 : ℤ)) + (K : ℤ) • vA t else ((0 : ℤ), (2 : ℤ)) + (2 * (K : ℤ) + 1) • vB t := by
  have h0 := trail0 t
  have hW := w1_two t
  cases plus
  · show q0Off (wk (List.replicate (t + 1) Digit.two) K) .p1DMinus + vP2 (wk (List.replicate (t + 1) Digit.two) K) = _
    rw [lv_p1DMinus _ h0, lv_vP2 _ h0, hW]
    show (0 : Site) + vQ2 (List.replicate (t + 1) Digit.two) +
      ((2 * K : ℕ) : ℤ) • vP2 (List.replicate (t + 1) Digit.two) + vP2 (List.replicate (t + 1) Digit.two) = _
    rw [vQ2_two, vP2_two]
    ext <;> simp [vB] <;> ring
  · show q0Off (wk (List.replicate (t + 1) Digit.two) K) .p1DPlus = _
    rw [lv_p1DPlus _ h0, hW]
    show vQ1 (List.replicate (t + 1) Digit.two) + (K : ℤ) • vP1 (List.replicate (t + 1) Digit.two) = _
    rw [vQ1_two, vP1_two]
    ext <;> simp [vA]

theorem nhf_f (k : ℕ) : nhf k false = 2 * k + 1 := by
  simp only [nhf, Bool.false_eq_true, ↓reduceIte]
  omega

theorem nhf_t (k : ℕ) : nhf k true = 2 * k + 2 := by
  simp only [nhf, ↓reduceIte]
  omega

/-! ### The entries -/

theorem get_map_range (g : ℕ → Piece) (n j : ℕ) (q : Piece) (h : ((List.range n).map g)[j]? = some q) :
    j < n ∧ g j = q := by
  rw [List.getElem?_map] at h
  by_cases hj : j < n
  · rw [List.getElem?_range hj, Option.map_some, Option.some.injEq] at h
    exact ⟨hj, h⟩
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at h
    simp at h

theorem get_split (X Y : List Piece) (j : ℕ) (q : Piece) (h : (X ++ Y)[j]? = some q) :
    (j < X.length ∧ X[j]? = some q) ∨ (X.length ≤ j ∧ Y[j - X.length]? = some q) := by
  by_cases hj : j < X.length
  · exact Or.inl ⟨hj, by rwa [List.getElem?_append_left hj] at h⟩
  · exact Or.inr ⟨by omega, by rwa [List.getElem?_append_right (by omega)] at h⟩

theorem bridge_m (B : PartialOdometer) (P : Word) (K : ℕ) (o0 a0 : Site) : bridgeL B P K o0 a0 false = [] := rfl

theorem bridge_p (B : PartialOdometer) (P : Word) (K : ℕ) (o0 a0 : Site) :
    bridgeL B P K o0 a0 true = [stdPiece B (o0 + altOff P (cBf true K)) (a0 + altAff P (cBf true K))] := rfl

theorem enl_eq (P : Word) (K : ℕ) (o0 a0 : Site) (plus : Bool) :
    enlL P K o0 a0 plus =
      [stdPiece enlOdo (o0 + altOff P (cBf plus K) + ((1 : ℤ), (1 : ℤ))) (a0 + altAff P (cBf plus K))] := rfl

/-- The exceptional points of a head lie in `A` read from the head. -/
theorem head_exc (R H : PartialOdometer) (t K : ℕ) (o0 a0 : Site) (plus : Bool) (m : ℕ) :
    ∀ y ∈ (headF R H (List.replicate (t + 1) Digit.two) K o0 a0 plus m).exc,
      y - (headF R H (List.replicate (t + 1) Digit.two) K o0 a0 plus m).off + ((0 : ℤ), (1 : ℤ)) ∈
        paperNearStairAltA (2 * (t : ℤ) + 3) := by
  intro y hy
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [headF, beq_self_eq_true, Bool.and_self, ↓reduceIte, Set.mem_setOf_eq] at hy
    obtain ⟨hy1, -⟩ := hy
    have e : 2 * ((List.replicate (t + 1) Digit.two).length : ℤ) + 1 = 2 * (t : ℤ) + 3 := by
      rw [List.length_replicate]
      push_cast
      ring
    rw [e] at hy1
    exact hy1
  · simp [headF, hm.ne'] at hy

/-- **The entries of the minus even L-correction at `2^(t+1) 3^K`.** -/
theorem entry_m (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) (i : ℕ) (q : Piece)
    (h : (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) false elong)[i]? = some q) :
    (i ≤ K ∧ q.odo = (f (List.replicate t Digit.two)).tOdd ∧
        q.off = ((0 : ℤ), (2 : ℤ)) + (2 * (K : ℤ) + 1) • vB t + (i : ℤ) • vA t) ∨
      (i = K + 1 ∧ q.odo = enlOdo ∧ q.off = ((1 : ℤ), (1 : ℤ)) + (2 * (K : ℤ) + 2) • vB t + ((K : ℤ) + 1) • vA t) ∨
      (∃ m : ℕ, i = K + 2 + m ∧ m < nhf K elong ∧ q.odo = (f (List.replicate t Digit.two)).aOdd ∧
        q.off = ((1 : ℤ), (3 : ℤ)) + (2 * (K : ℤ) - m) • vB t + (K : ℤ) • vA t ∧
        ∀ y ∈ q.exc, y - q.off + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (t : ℤ) + 3)) := by
  rw [evenPs_double] at h
  unfold shapeL at h
  rw [bridge_m, enl_eq, List.append_nil] at h
  rcases get_split _ _ i q h with ⟨hi, h1⟩ | ⟨hi, h1⟩
  · rcases get_split _ _ i q h1 with ⟨hi', h2⟩ | ⟨hi', h2⟩
    · obtain ⟨hi'', rfl⟩ := get_map_range _ _ _ _ h2
      refine Or.inl ⟨by omega, rfl, ?_⟩
      show evenLInitOff _ false + altOff _ ((i : ℤ) • (evenKCoeff false false true).1) = _
      rw [off_init, altOff_two]
      ext <;> simp [evenKCoeff, vA, vB] <;> ring
    · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi hi' h2
      rw [show i - (K + 1) = 0 by omega, List.getElem?_cons_zero, Option.some.injEq] at h2
      subst h2
      refine Or.inr (Or.inl ⟨by omega, rfl, ?_⟩)
      show evenLInitOff _ false + altOff _ (cBf false K) + ((1 : ℤ), (1 : ℤ)) = _
      rw [off_init, altOff_two]
      ext <;> simp [cBf, evenKCoeff, vA, vB] <;> ring
  · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi h1
    obtain ⟨m, rfl⟩ : ∃ m, i = K + 2 + m := ⟨i - (K + 2), by omega⟩
    rw [show K + 2 + m - (K + 1 + 1) = m by omega] at h1
    obtain ⟨hm, rfl⟩ := get_map_range _ _ _ _ h1
    refine Or.inr (Or.inr ⟨m, rfl, hm, rfl, ?_, head_exc _ _ t K _ _ false m⟩)
    show evenLInitOff _ false + altOff _ (hcf false K m) = _
    rw [off_init, altOff_two]
    ext <;> simp [hcf, cBf, evenKCoeff, vA, vB] <;> ring

/-- **The entries of the plus even L-correction at `2^(t+1) 3^K`.** -/
theorem entry_p (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) (i : ℕ) (q : Piece)
    (h : (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) true elong)[i]? = some q) :
    (i ≤ K ∧ q.odo = (f (List.replicate t Digit.two)).tOdd ∧
        q.off = ((1 : ℤ), (1 : ℤ)) + (0 : ℤ) • vB t + ((K : ℤ) - i) • vA t) ∨
      (i = K + 1 ∧ q.odo = D.S.oneO ∧ q.off = ((0 : ℤ), (0 : ℤ)) + (0 : ℤ) • vB t + (0 : ℤ) • vA t) ∨
      (i = K + 2 ∧ q.odo = enlOdo ∧ q.off = ((1 : ℤ), (1 : ℤ)) + (0 : ℤ) • vB t + (0 : ℤ) • vA t) ∨
      (∃ m : ℕ, i = K + 3 + m ∧ m < nhf K elong ∧ q.odo = (f (List.replicate t Digit.two)).aOdd ∧
        q.off = ((0 : ℤ), (2 : ℤ)) + (m : ℤ) • vB t + (0 : ℤ) • vA t ∧
        ∀ y ∈ q.exc, y - q.off + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (t : ℤ) + 3)) := by
  rw [evenPs_double] at h
  unfold shapeL at h
  rw [bridge_p, enl_eq] at h
  rcases get_split _ _ i q h with ⟨hi, h1⟩ | ⟨hi, h1⟩
  · rcases get_split _ _ i q h1 with ⟨hi', h2⟩ | ⟨hi', h2⟩
    · rcases get_split _ _ i q h2 with ⟨hi'', h3⟩ | ⟨hi'', h3⟩
      · obtain ⟨-, rfl⟩ := get_map_range _ _ _ _ h3
        simp only [List.length_map, List.length_range] at hi''
        refine Or.inl ⟨by omega, rfl, ?_⟩
        show evenLInitOff _ true + altOff _ ((i : ℤ) • (evenKCoeff false true true).1) = _
        rw [off_init, altOff_two]
        ext <;> simp [evenKCoeff, vA, vB] <;> ring
      · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi' hi'' h3
        rw [show i - (K + 1) = 0 by omega, List.getElem?_cons_zero, Option.some.injEq] at h3
        subst h3
        refine Or.inr (Or.inl ⟨by omega, rfl, ?_⟩)
        show evenLInitOff _ true + altOff _ (cBf true K) = _
        rw [off_init, altOff_two]
        ext <;> simp [cBf, evenKCoeff, vA, vB] <;> ring
    · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi hi' h2
      rw [show i - (K + 1 + 1) = 0 by omega, List.getElem?_cons_zero, Option.some.injEq] at h2
      subst h2
      refine Or.inr (Or.inr (Or.inl ⟨by omega, rfl, ?_⟩))
      show evenLInitOff _ true + altOff _ (cBf true K) + ((1 : ℤ), (1 : ℤ)) = _
      rw [off_init, altOff_two]
      ext <;> simp [cBf, evenKCoeff, vA, vB] <;> ring
  · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi h1
    obtain ⟨m, rfl⟩ : ∃ m, i = K + 3 + m := ⟨i - (K + 3), by omega⟩
    rw [show K + 3 + m - (K + 1 + 1 + 1) = m by omega] at h1
    obtain ⟨hm, rfl⟩ := get_map_range _ _ _ _ h1
    refine Or.inr (Or.inr (Or.inr ⟨m, rfl, hm, rfl, ?_, head_exc _ _ t K _ _ true m⟩))
    show evenLInitOff _ true + altOff _ (hcf true K m) = _
    rw [off_init, altOff_two]
    ext <;> simp [hcf, cBf, evenKCoeff, vA, vB] <;> ring


theorem length_m (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) :
    (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) false elong).length = K + 2 + nhf K elong := by
  rw [evenPs_double]
  unfold shapeL
  rw [bridge_m, enl_eq, List.append_nil]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]

theorem length_p (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) :
    (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) true elong).length = K + 3 + nhf K elong := by
  rw [evenPs_double]
  unfold shapeL
  rw [bridge_p, enl_eq]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]

theorem first_m (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) (p : Piece)
    (h : (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) false elong)[0]? = some p) :
    p.odo = (f (List.replicate t Digit.two)).tOdd ∧
      p.off = ((0 : ℤ), (2 : ℤ)) + (2 * (K : ℤ) + 1) • vB t + ((0 : ℕ) : ℤ) • vA t := by
  rcases entry_m D f t K elong 0 p h with ⟨-, h1, h2⟩ | ⟨h0, -⟩ | ⟨m, h0, -⟩
  · exact ⟨h1, h2⟩
  · omega
  · omega

theorem first_p (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) (p : Piece)
    (h : (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) true elong)[0]? = some p) :
    p.odo = (f (List.replicate t Digit.two)).tOdd ∧
      p.off = ((1 : ℤ), (1 : ℤ)) + (0 : ℤ) • vB t + ((K : ℤ) - ((0 : ℕ) : ℤ)) • vA t := by
  rcases entry_p D f t K elong 0 p h with ⟨-, h1, h2⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨m, h0, -⟩
  · exact ⟨h1, h2⟩
  · omega
  · omega
  · omega

theorem head_at_m (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) (m : ℕ) (p : Piece)
    (h : (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) false elong)[K + 2 + m]? = some p) :
    p.odo = (f (List.replicate t Digit.two)).aOdd ∧
      p.off = ((1 : ℤ), (3 : ℤ)) + (2 * (K : ℤ) - m) • vB t + (K : ℤ) • vA t ∧
      ∀ y ∈ p.exc, y - p.off + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (t : ℤ) + 3) := by
  rcases entry_m D f t K elong _ p h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨m', h0, -, h2, h3, h4⟩
  · omega
  · omega
  · obtain rfl : m' = m := by omega
    exact ⟨h2, h3, h4⟩

theorem head_at_p (D : JointData) (f : Word → JSlice) (t K : ℕ) (elong : Bool) (m : ℕ) (p : Piece)
    (h : (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) K) true elong)[K + 3 + m]? = some p) :
    p.odo = (f (List.replicate t Digit.two)).aOdd ∧
      p.off = ((0 : ℤ), (2 : ℤ)) + (m : ℤ) • vB t + (0 : ℤ) • vA t ∧
      ∀ y ∈ p.exc, y - p.off + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (t : ℤ) + 3) := by
  rcases entry_p D f t K elong _ p h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨m', h0, -, h2, h3, h4⟩
  · omega
  · omega
  · omega
  · obtain rfl : m' = m := by omega
    exact ⟨h2, h3, h4⟩

/-! ### The one meeting -/

/-- **`-`, `K = 1`, short**: the first new head meets the second stem only at `(2t+3, 8t+13)`, a point of the first head outside
its exceptional set. -/
theorem meet_m (t : ℕ) (R H : PartialOdometer) (hR : R.dom = nstairN (2 * (t : ℤ) + 3))
    (hH : ∀ y, y ∈ H.dom ↔ y + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (t : ℤ) + 3))
    {p q r : Piece} (hpo : p.odo = H) (hpf : p.off = (2 * (t : ℤ) + 4, 4 * (t : ℤ) + 8))
    (hqo : q.odo = R) (hqf : q.off = (2 * (t : ℤ) + 1, 8 * (t : ℤ) + 13))
    (hro : r.odo = H) (hrf : r.off = (2 * (t : ℤ) + 3, 6 * (t : ℤ) + 11))
    (hre : ∀ y ∈ r.exc, y - r.off + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (t : ℤ) + 3))
    {x : Site} (hxp : x ∈ p.placed) (hxq : x ∈ q.placed) : x ∈ r.placed ∧ x ∉ r.exc := by
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  rw [placed_iff, hpo, hH, hpf] at hxp
  rw [placed_iff, hqo, hR, mem_nstairN_iff, hqf] at hxq
  obtain ⟨a, b⟩ := x
  simp only [Prod.mk_sub_mk, Prod.mk_add_mk] at hxp hxq
  rw [mem_altTile_explicit] at hxp
  rw [mem_nstairF_explicit _ _ _ ht] at hxq
  have hab : a = 2 * t + 3 ∧ b = 8 * t + 13 := by
    rcases hxq with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hxp with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
        ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨?_, fun hx => ?_⟩
  · rw [placed_iff, hro, hH, hrf]
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk]
    rw [mem_altTile_explicit]
    omega
  · have h := hre _ hx
    rw [hrf] at h
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk, paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq] at h
    omega

/-- **`+`, `K = 1`, short**: the first new head meets the second stem only at `(2t+3, 4t+5)`, a point of the first head outside
its exceptional set. -/
theorem meet_p (t : ℕ) (R H : PartialOdometer) (hR : R.dom = nstairN (2 * (t : ℤ) + 3))
    (hH : ∀ y, y ∈ H.dom ↔ y + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (t : ℤ) + 3))
    {p q r : Piece} (hpo : p.odo = H) (hpf : p.off = (-1, 2 * (t : ℤ) + 5))
    (hqo : q.odo = R) (hqf : q.off = (1, 1)) (hro : r.odo = H) (hrf : r.off = (0, 2))
    (hre : ∀ y ∈ r.exc, y - r.off + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (t : ℤ) + 3))
    {x : Site} (hxp : x ∈ p.placed) (hxq : x ∈ q.placed) : x ∈ r.placed ∧ x ∉ r.exc := by
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  rw [placed_iff, hpo, hH, hpf] at hxp
  rw [placed_iff, hqo, hR, mem_nstairN_iff, hqf] at hxq
  obtain ⟨a, b⟩ := x
  simp only [Prod.mk_sub_mk, Prod.mk_add_mk] at hxp hxq
  rw [mem_altTile_explicit] at hxp
  rw [mem_nstairF_explicit _ _ _ ht] at hxq
  have hab : a = 2 * t + 3 ∧ b = 4 * t + 5 := by
    rcases hxq with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hxp with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
        ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨?_, fun hx => ?_⟩
  · rw [placed_iff, hro, hH, hrf]
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk]
    rw [mem_altTile_explicit]
    omega
  · have h := hre _ hx
    rw [hrf] at h
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk, paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq] at h
    omega

/-! ### The separations -/

set_option hygiene false in
/-- Two boxes of one point that are apart: linear arithmetic in `t`, `t²`, `Δ` and the products of `Δ` with the indices. -/
macro "boxfin" : tactic => `(tactic| (
  simp only [InBox] at ba bb
  generalize cross (vA t) x = X at ba bb
  generalize cross x (vB t) = Y at ba bb
  simp only [cross, vA, vB] at ba bb
  try push_cast at ba bb
  obtain ⟨a1, a2, a3, a4⟩ := ba
  obtain ⟨b1, b2, b3, b4⟩ := bb
  linarith))

/-- **The separations of the new pieces of the minus even L-correction at `2^(t+1) 3^(k+1)`.** -/
theorem seps_m (D : JointData) (f : Word → JSlice) (t k : ℕ) (elong : Bool)
    (hR : (f (List.replicate t Digit.two)).tOdd.dom = nstairN (2 * (t : ℤ) + 3))
    (hH : ∀ y, y ∈ (f (List.replicate t Digit.two)).aOdd.dom ↔
      y + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (t : ℤ) + 3)) :
    (∀ (i : ℕ) (p q : Piece) (x : Site), 2 ≤ i →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[0]? = some p →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[i]? = some q →
        x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → False) ∧
      (∀ (i : ℕ) (p q r : Piece) (x : Site), 1 ≤ i → i ≤ k + 2 + nhf k elong →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[
          k + 2 + nhf k elong + 1]? = some p →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[i]? = some q →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[
          k + 2 + nhf k elong]? = some r →
        x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → x ∈ r.placed ∧ x ∉ r.exc) ∧
      (∀ (i : ℕ) (p q : Piece) (x : Site), i ≤ k + 2 + nhf k elong →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[
          k + 2 + nhf k elong + 2]? = some p →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) false elong)[i]? = some q →
        x ∈ p.placed → x ∉ q.placed) := by
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have hDe : dl t = 4 * (t : ℤ) ^ 2 + 16 * t + 14 := rfl
  have ht2 : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
  have hD0 : 0 ≤ dl t := by rw [hDe]; positivity
  have hkD : 0 ≤ (k : ℤ) * dl t := mul_nonneg (Int.natCast_nonneg k) hD0
  have bS : ∀ y ∈ (f (List.replicate t Digit.two)).tOdd.dom, InBox t (-(4 * (t : ℤ) + 4))
      (4 * (t : ℤ) ^ 2 + 16 * t + 12) 0 (4 * (t : ℤ) ^ 2 + 18 * t + 16) y :=
    fun y hy => box_stem t y (hR ▸ hy)
  have bH : ∀ y ∈ (f (List.replicate t Digit.two)).aOdd.dom, InBox t (-(4 * (t : ℤ) + 8))
      (8 * (t : ℤ) ^ 2 + 28 * t + 22) 0 (4 * (t : ℤ) ^ 2 + 18 * t + 14) y :=
    fun y hy => box_head t y (alt_of t y ((hH y).1 hy))
  have hn := nhf_pos k elong
  refine ⟨fun i p q x hi hp hq hxp hxq _ => ?_, fun i p q r x hi1 hiN hp hq hr hxp hxq hxq' => ?_,
    fun i p q x hiN hp hq hxp hxq => ?_⟩
  · -- the new first stem, apart in `μ`
    obtain ⟨hpo, hpf⟩ := first_m D f t (k + 1) elong p hp
    have ba := box t hpf (by rw [hpo]; exact bS) hxp
    rcases entry_m D f t (k + 1) elong i q hq with ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ | ⟨m, -, -, hqo, hqf, -⟩
    · have bb := box t hqf (by rw [hqo]; exact bS) hxq
      have hiD : 2 * dl t ≤ (i : ℤ) * dl t := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hD0
      boxfin
    · have bb := box t hqf (by rw [hqo]; exact box_enl t) hxq
      boxfin
    · have bb := box t hqf (by rw [hqo]; exact bH) hxq
      boxfin
  · -- the first new head: apart in `λ`, except at the one meeting
    rw [show k + 2 + nhf k elong + 1 = k + 1 + 2 + nhf k elong by omega] at hp
    obtain ⟨hpo, hpf, -⟩ := head_at_m D f t (k + 1) elong _ p hp
    rcases entry_m D f t (k + 1) elong i q hq with ⟨hiK, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ | ⟨m, rfl, -, hqo, hqf, -⟩
    · by_cases hg : k = 0 ∧ elong = false
      · obtain ⟨rfl, rfl⟩ := hg
        obtain rfl : i = 1 := by omega
        rw [show 0 + 2 + nhf 0 false = 0 + 1 + 2 + 0 by rw [nhf_f]] at hr
        obtain ⟨hro, hrf, hre⟩ := head_at_m D f t (0 + 1) false 0 r hr
        exact meet_m t _ _ hR hH hpo (by rw [hpf, nhf_f]; ext <;> simp [vA, vB]; ring) hqo
          (by rw [hqf]; ext <;> simp [vA, vB] <;> ring) hro (by rw [hrf]; ext <;> simp [vA, vB] <;> ring) hre hxp hxq
      · exfalso
        have ba := box t hpf (by rw [hpo]; exact bH) hxp
        have bb := box t hqf (by rw [hqo]; exact bS) hxq
        cases elong
        · have hk : 1 ≤ k := by simp only [and_true] at hg; omega
          have hkD1 : dl t ≤ (k : ℤ) * dl t := le_mul_of_one_le_left hD0 (by exact_mod_cast hk)
          rw [nhf_f] at ba
          boxfin
        · rw [nhf_t] at ba
          boxfin
    · exfalso
      have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact box_enl t) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · by_cases hmN : m + 1 = nhf k elong
      · rw [show k + 1 + 2 + m = k + 2 + nhf k elong by omega, hr] at hq
        obtain rfl := Option.some.inj hq
        exact ⟨hxq, hxq'⟩
      · exfalso
        exact heads_disj t _ hH hqo hpo ((nhf k elong : ℤ) - m) (by omega)
          (by rw [hqf, hpf]; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring) hxq hxp
  · -- the second new head: apart in `λ`
    rw [show k + 2 + nhf k elong + 2 = k + 1 + 2 + (nhf k elong + 1) by omega] at hp
    obtain ⟨hpo, hpf, -⟩ := head_at_m D f t (k + 1) elong _ p hp
    rcases entry_m D f t (k + 1) elong i q hq with ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ | ⟨m, rfl, -, hqo, hqf, -⟩
    · have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact bS) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact box_enl t) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · exact heads_disj t _ hH hqo hpo (((nhf k elong + 1 : ℕ) : ℤ) - m) (by omega)
        (by rw [hqf, hpf]; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring) hxq hxp

/-- **The separations of the new pieces of the plus even L-correction at `2^(t+1) 3^(k+1)`.** -/
theorem seps_p (D : JointData) (f : Word → JSlice) (t k : ℕ) (elong : Bool)
    (hR : (f (List.replicate t Digit.two)).tOdd.dom = nstairN (2 * (t : ℤ) + 3)) (hone : D.S.oneO.dom = oneTile)
    (hH : ∀ y, y ∈ (f (List.replicate t Digit.two)).aOdd.dom ↔
      y + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (t : ℤ) + 3)) :
    (∀ (i : ℕ) (p q : Piece) (x : Site), 2 ≤ i →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[0]? = some p →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[i]? = some q →
        x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → False) ∧
      (∀ (i : ℕ) (p q r : Piece) (x : Site), 1 ≤ i → i ≤ k + 3 + nhf k elong →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[
          k + 3 + nhf k elong + 1]? = some p →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[i]? = some q →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[
          k + 3 + nhf k elong]? = some r →
        x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → x ∈ r.placed ∧ x ∉ r.exc) ∧
      (∀ (i : ℕ) (p q : Piece) (x : Site), i ≤ k + 3 + nhf k elong →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[
          k + 3 + nhf k elong + 2]? = some p →
        (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) true elong)[i]? = some q →
        x ∈ p.placed → x ∉ q.placed) := by
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have hDe : dl t = 4 * (t : ℤ) ^ 2 + 16 * t + 14 := rfl
  have ht2 : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
  have hD0 : 0 ≤ dl t := by rw [hDe]; positivity
  have hkD : 0 ≤ (k : ℤ) * dl t := mul_nonneg (Int.natCast_nonneg k) hD0
  have bS : ∀ y ∈ (f (List.replicate t Digit.two)).tOdd.dom, InBox t (-(4 * (t : ℤ) + 4))
      (4 * (t : ℤ) ^ 2 + 16 * t + 12) 0 (4 * (t : ℤ) ^ 2 + 18 * t + 16) y :=
    fun y hy => box_stem t y (hR ▸ hy)
  have bH : ∀ y ∈ (f (List.replicate t Digit.two)).aOdd.dom, InBox t (-(4 * (t : ℤ) + 8))
      (8 * (t : ℤ) ^ 2 + 28 * t + 22) 0 (4 * (t : ℤ) ^ 2 + 18 * t + 14) y :=
    fun y hy => box_head t y (alt_of t y ((hH y).1 hy))
  have bO : ∀ y ∈ D.S.oneO.dom, InBox t (-(2 * (t : ℤ) + 2)) (2 * (t : ℤ) + 4) 0 (2 * (t : ℤ) + 4) y :=
    fun y hy => box_one t y (hone ▸ hy)
  have hn := nhf_pos k elong
  refine ⟨fun i p q x hi hp hq hxp hxq _ => ?_, fun i p q r x hi1 hiN hp hq hr hxp hxq hxq' => ?_,
    fun i p q x hiN hp hq hxp hxq => ?_⟩
  · -- the new first stem, apart in `μ`
    obtain ⟨hpo, hpf⟩ := first_p D f t (k + 1) elong p hp
    have ba := box t hpf (by rw [hpo]; exact bS) hxp
    rcases entry_p D f t (k + 1) elong i q hq with ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ |
      ⟨m, -, -, hqo, hqf, -⟩
    · have bb := box t hqf (by rw [hqo]; exact bS) hxq
      have hiD : 2 * dl t ≤ (i : ℤ) * dl t := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hD0
      boxfin
    · have bb := box t hqf (by rw [hqo]; exact bO) hxq
      boxfin
    · have bb := box t hqf (by rw [hqo]; exact box_enl t) hxq
      boxfin
    · have bb := box t hqf (by rw [hqo]; exact bH) hxq
      boxfin
  · -- the first new head: apart in `λ`, except at the one meeting
    rw [show k + 3 + nhf k elong + 1 = k + 1 + 3 + nhf k elong by omega] at hp
    obtain ⟨hpo, hpf, -⟩ := head_at_p D f t (k + 1) elong _ p hp
    rcases entry_p D f t (k + 1) elong i q hq with ⟨hiK, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ |
      ⟨m, rfl, -, hqo, hqf, -⟩
    · by_cases hg : k = 0 ∧ elong = false
      · obtain ⟨rfl, rfl⟩ := hg
        obtain rfl : i = 1 := by omega
        rw [show 0 + 3 + nhf 0 false = 0 + 1 + 3 + 0 by rw [nhf_f]] at hr
        obtain ⟨hro, hrf, hre⟩ := head_at_p D f t (0 + 1) false 0 r hr
        exact meet_p t _ _ hR hH hpo (by rw [hpf, nhf_f]; ext <;> simp [vA, vB]; ring) hqo
          (by rw [hqf]; ext <;> simp [vA, vB]) hro (by rw [hrf]; ext <;> simp [vA, vB]) hre hxp hxq
      · exfalso
        have ba := box t hpf (by rw [hpo]; exact bH) hxp
        have bb := box t hqf (by rw [hqo]; exact bS) hxq
        cases elong
        · have hk : 1 ≤ k := by simp only [and_true] at hg; omega
          have hkD1 : dl t ≤ (k : ℤ) * dl t := le_mul_of_one_le_left hD0 (by exact_mod_cast hk)
          rw [nhf_f] at ba
          boxfin
        · rw [nhf_t] at ba
          boxfin
    · exfalso
      have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact bO) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · exfalso
      have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact box_enl t) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · by_cases hmN : m + 1 = nhf k elong
      · rw [show k + 1 + 3 + m = k + 3 + nhf k elong by omega, hr] at hq
        obtain rfl := Option.some.inj hq
        exact ⟨hxq, hxq'⟩
      · exfalso
        exact heads_disj t _ hH hpo hqo ((nhf k elong : ℤ) - m) (by omega)
          (by rw [hqf, hpf]; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring) hxp hxq
  · -- the second new head: apart in `λ`
    rw [show k + 3 + nhf k elong + 2 = k + 1 + 3 + (nhf k elong + 1) by omega] at hp
    obtain ⟨hpo, hpf, -⟩ := head_at_p D f t (k + 1) elong _ p hp
    rcases entry_p D f t (k + 1) elong i q hq with ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ | ⟨-, hqo, hqf⟩ |
      ⟨m, rfl, -, hqo, hqf, -⟩
    · have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact bS) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact bO) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · have ba := box t hpf (by rw [hpo]; exact bH) hxp
      have bb := box t hqf (by rw [hqo]; exact box_enl t) hxq
      cases elong
      · rw [nhf_f] at ba
        boxfin
      · rw [nhf_t] at ba
        boxfin
    · exact heads_disj t _ hH hpo hqo (((nhf k elong + 1 : ℕ) : ℤ) - m) (by omega)
        (by rw [hqf, hpf]; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring) hxp hxq

/-- **`BaseStepSepInput`**: the separations of the new pieces of the even L-corrections at `2^(t+1) 3^(k+1)`. -/
theorem baseStepSep (D : JointData) : BaseStepSepInput D := by
  intro hS hA f t k plus elong hg
  have hu : (List.replicate t Digit.two).length < (wk (List.replicate (t + 1) Digit.two) (k + 1)).length := by
    simp only [wk, List.length_append, List.length_replicate]
    omega
  have hb : IsBase (List.replicate t Digit.two) := Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hR := (pbc_two_stem t _ _ (SwapBaseTiles.base_tiles_paper D hS f _ hg _ hu hb)).1
  have hH := (pal_two_head t _ _ (ConnectedL.base_alt_cond D hA f _ (hg _ hu).1 hb)).1
  cases plus
  · rw [length_m]
    exact seps_m D f t k elong hR hH
  · have hone : D.S.oneO.dom = oneTile := by rw [hS]; rfl
    rw [length_p]
    exact seps_p D f t k elong hR hone hH

end FLatticePaper.Tiles.LStepSepEven
