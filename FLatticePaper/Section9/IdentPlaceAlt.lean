import FLatticePaper.Section9.IdentPlaceAltPieces

/-! # Placements in chart one with alternate sources (fl-a 869–874, 950–964)

Lemma "Placements" for the tiles `P`, `H` (read in chart one) and the leaves whose source is an
alternate tile: every such leaf is the placed part of the physical `J` of `v` inside the physical
grid of the child `w = v δ 3^N`, and the placed cells lie in the part of the child
(`placementPart_one_alt_in`).

The leaves with an alternate source are the heads of the even L-corrections (`N ≥ 1`) and the
alternate parent of `H` (`N = 0`). By Lemma "Placements" the heads of the positive correction are
`J_0, …, J_{t-2}` and those of the opposite correction `J_{t-1}, …, J_1`; the alternate parent of
`H` at `N = 0` is `J_0`. Each is a translation of the physical `J` of `v` (`Place.wJ`), whose plane
vector and gradient are the offset and the affine factor of the leaf. The placed cells are cells
of the strip part `J_k` of the rectangle rule, whose bounds lie in the part of `P` (`k < 2N`) and of
`H` (`k ≤ 2N`) of the child (`Place.partIn_P`, `Place.partIn_H`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altQ0Coeff)

/-! ### Words and sources -/

private theorem regSrc_some {r : Option Word} {t t' : TileType} {u : Word}
    (h : regSrc r t = some (u, t')) : r = some u ∧ t' = t := by
  cases r <;> simp only [regSrc, Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨by rw [h.1], h.2.symm⟩

private theorem w1Odd_of_one {w : Word} (he : chartSign w = 1) : W1Odd w = false := by
  cases h : W1Odd w
  · rfl
  · rw [(Place.w1Odd_iff w).1 h] at he; norm_num at he

private theorem w1Odd_of_neg {w : Word} (he : chartSign w = -1) : W1Odd w = true :=
  (Place.w1Odd_iff w).2 he

/-- The sign of `v` from the sign of `v δ 3^N`. -/
private theorem sign_v {v : Word} {one : Bool} {N : ℕ} {e : ℤ}
    (he : chartSign (donorWord v one N) = e) : chartSign v = if one then -e else e := by
  have h := chartSign_donorWord v one N
  have hs := chartSign_sq v
  rw [he] at h
  cases one <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

private theorem regsAt_dl (v : Word) (one : Bool) :
    regsAt (v ++ [Place.dl one]) = (some v, if one then some v else (regsAt v).2) := by
  rw [JointRot.regsAt_append_singleton]
  cases one <;> rfl

private theorem trailing_donor (v : Word) (one : Bool) (M : ℕ) :
    trailingCount Digit.three (donorWord v one M) = M := by
  induction M with
  | zero => rw [Place.donorWord_zero, JointRot.trailingCount_snoc]; cases one <;> rfl
  | succ M ih => rw [Place.donorWord_succ, JointRot.trailingCount_snoc, if_pos rfl, ih]

private theorem strip_donor (v : Word) (one : Bool) (M : ℕ) :
    stripTrailing Digit.three (donorWord v one M) = v ++ [Place.dl one] := by
  induction M with
  | zero => rw [Place.donorWord_zero, JointRot.stripTrailing_snoc]; cases one <;> rfl
  | succ M ih => rw [Place.donorWord_succ, JointRot.stripTrailing_snoc, if_pos rfl, ih]

private theorem not_all_two_of_physical {v : Word} {N : ℕ}
    (hw : Physical (donorWord v false N)) :
    ¬ (!(v ++ [Place.dl false]).isEmpty &&
        (v ++ [Place.dl false]).all (fun d => decide (d = Digit.two))) =
      true := by
  intro h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases v with _ | ⟨d, v'⟩
  · rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0
  · have hd := h.2 d (by simp)
    subst hd
    rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0

private theorem mem_zipWith_replicate {α β γ : Type*} {f : α → β → γ} {L : List α} {b : β}
    {n : ℕ} {x : γ} (hx : x ∈ List.zipWith f L (List.replicate n b)) : ∃ a ∈ L, x = f a b := by
  induction L generalizing n with
  | nil => simp at hx
  | cons a L ih =>
    cases n with
    | zero => simp at hx
    | succ n =>
      simp only [List.replicate_succ, List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨a', ha', rfl⟩ := ih hx
        exact ⟨a', by simp [ha'], rfl⟩

/-! ### The heads of the even L-corrections -/

/-- The leaves of the even L-correction `T^{L,±}(q_0)` at `v δ 3^M` whose source is an alternate:
the heads, copies of `J` of `v` at `k K₁ + K₂ + K₃ + (i + 1) K₄`, `i < 2(M + 1) - z`. -/
private theorem mem_evenLLeaves_head {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one M)) {plus elong : Bool} {l : Leaf}
    (hl : l ∈ evenLLeaves f (donorWord v one M) plus elong) {u : Word} {t' : TileType}
    (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    ∃ i : ℕ, i < 2 * (M + 1) - (if elong then 0 else 1) ∧
      l.piece.off = evenLInitOff (donorWord v one M) plus +
        altOff (v ++ [Place.dl one])
          ((M : ℤ) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).1 +
            (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.1 +
            (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.2.1 +
            ((i : ℤ) + 1) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.2.2) ∧
      l.piece.aff = evenLInitAff (donorWord v one M) plus +
        altAff (v ++ [Place.dl one])
          ((M : ℤ) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).1 +
            (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.1 +
            (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.2.1 +
            ((i : ℤ) + 1) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.2.2) ∧
      u = v ∧ t' = .J := by
  have hd : (!(v ++ [Place.dl one]).isEmpty &&
      (v ++ [Place.dl one]).all (fun d => decide (d = Digit.two))) = false := by
    cases one
    · simpa using not_all_two_of_physical hw
    · simp [Place.dl]
  have hs2 : decide ((v ++ [Place.dl one]).getLast? = some Digit.two) = !one := by
    cases one <;> simp [Place.dl]
  simp only [evenLLeaves, evenLPieces, evenLSrcs, strip_donor, trailing_donor, hd, hs2,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hl
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)] at hl
  simp only [List.mem_append, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.mem_singleton] at hl
  rcases hl with (hl | hl) | hl
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_replicate hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    exact absurd (Or.inl rfl) hs
  · subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    exact absurd (Or.inr rfl) hs
  · obtain ⟨p, hp, rfl⟩ := mem_zipWith_replicate hl
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [regsAt_dl, Option.some.injEq] at hu
    exact ⟨i, hi, rfl, rfl, hu.symm, rfl⟩

/-! ### The offset identities -/

set_option hygiene false in
/-- The offset identities: everything in the parents of `v`, by the signs and `δ`. -/
local macro "offset_tac" : tactic => `(tactic| (
  simp only [Place.rho, Place.sOff, he, hev, hW, Place.w1Odd_donor_succ, tileNums_e, ↓reduceIte,
    RectData.uP, RectData.a, RectData.b, RectData.f, RectData.g, RectData.c, RectData.d,
    RectData.h, RectData.ell, RectData.t, rectData, chartPair, p0Off, p0Aff, offsetP0, q0Off,
    q0Aff, offsetQ0, vP1, vP2, vQ1, vQ2, aP2, pairAffine, offsetA, Construction.texV1Odd,
    Construction.texV1Even, Construction.texV2, fracOdd, fracEven, TileNums.a, TileNums.wa,
    TileNums.h, TileNums.wh, tileNums, lZeroJ, reflJ, parentsAt_donorWord_odd,
    donorWord_even_eq_combine, Parents.current, Parents.combine, evenLInitOff, evenLInitAff,
    altOff, altAff, coeffOff, coeffAffine, evenKCoeff, altShifts, altQ0Coeff, Place.parentsAt_dl,
    Parents.step, Place.dl, Prod.smul_mk, smul_eq_mul, show ¬ ((-1 : ℤ) = 1) by decide,
    Bool.not_true, Bool.not_false]
  try cases one
  all_goals simp only [Prod.mk.injEq, Prod.ext_iff]
  all_goals repeat' apply And.intro
  all_goals simp [parentsAt_append_singleton, Parents.step, Parents.combine, Parents.current]
  all_goals ring))

/-! ### The leaves of `P` -/

private theorem even_κP (v : Word) (one : Bool) (N : ℕ) :
    Even (if (tileNums 1 (donorWord v one N)).e = 1 then (rectData 1 v one N 0).d
      else (rectData 1 v one N 0).d + 2 * (tileNums 1 (donorWord v one N)).wa) := by
  have hd : (2 : ℤ) ∣ (rectData 1 v one N 0).d := by
    simpa [vUnit_one] using rectData_s_dvd_d v one N (Or.inl rfl) 0
  split_ifs
  · exact even_iff_two_dvd.mpr hd
  · exact (even_iff_two_dvd.mpr hd).add (even_two_mul _)

/-- At `N = 0` every source of `P` is a standard. -/
private theorem place_P_zero {f : Word → JSlice} {v : Word} {one : Bool}
    {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one 0) .P u t' l.piece.off l.piece.aff := by
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  simp only [leaves, expand, tileOddPieces, hc3, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  exfalso
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])

private theorem place_P_succ_pos {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one (M + 1)) .P u t' l.piece.off l.piece.aff := by
  have hG := Place.child_P v one (M + 1)
  have hκ := even_κP v one (M + 1)
  have hev := sign_v he
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hWs := Place.w1Odd_donor_succ v one M
  simp only [leaves, expand, tileOddPieces, hc3, Bool.true_and, Place.dropLast_donor_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW1 := w1Odd_of_one he
  have hW : W1Odd (donorWord v one M) = false := hWs ▸ hW1
  simp only [hW1, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.mem_map,
    List.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    rw [hoff, haff]
    exact Place.wJ hw (eps := 0) (by norm_num) hG hκ (k := i) (by omega)
      (Place.partIn_P (by omega)) (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 1 := ⟨2 * M + 1 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 1 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wJ hw (eps := 0) (by norm_num) hG hκ (k := j) (by omega)
      (Place.partIn_P (by omega)) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_P_succ_neg {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one (M + 1)) .P u t' l.piece.off l.piece.aff := by
  have hG := Place.child_P v one (M + 1)
  have hκ := even_κP v one (M + 1)
  have hev := sign_v he
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hWs := Place.w1Odd_donor_succ v one M
  simp only [leaves, expand, tileOddPieces, hc3, Bool.true_and, Place.dropLast_donor_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW1 := w1Odd_of_neg he
  have hW : W1Odd (donorWord v one M) = true := hWs ▸ hW1
  simp only [hW1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_map,
    List.mem_singleton, Bool.and_true, Bool.and_false] at hl
  rcases hl with rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    rw [hoff, haff]
    exact Place.wJ hw (eps := 0) (by norm_num) hG hκ (k := i) (by omega)
      (Place.partIn_P (by omega)) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 1 := ⟨2 * M + 1 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 1 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wJ hw (eps := 0) (by norm_num) hG hκ (k := j) (by omega)
      (Place.partIn_P (by omega)) (by offset_tac)

/-! ### The leaves of `H` -/

private theorem even_κH (v : Word) (one : Bool) (N : ℕ) :
    Even (if (tileNums 1 (donorWord v one N)).e = 1 then 0
      else (tileNums 1 (donorWord v one N)).wh) := by
  split_ifs
  · exact ⟨0, by ring⟩
  · rw [tileNums_one_wh]
    exact Int.even_iff.mpr (by have := fracEven_parity (donorWord v one N); omega)

/-- At `N = 0` the only alternate source of `H` is its alternate parent, the part `J_0`. -/
private theorem place_H_zero_pos {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0))
    (he : chartSign (donorWord v one 0) = 1) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one 0) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one 0
  have hκ := even_κH v one 0
  have hev := sign_v he
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  have hsP := Place.regsAt_donor_fst v one 0
  have hW := w1Odd_of_one he
  simp only [leaves, expand, tileAltEvenPieces, hc3, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
    exfalso
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])
  · simp only [SurgicalAlt.altTypeOf, Place.getLast_donor_zero, Option.bind_some, hW] at hl
    cases one <;>
      simp [SurgicalAlt.altP1Coeff, Place.dl, stdPiece] at hl <;> subst hl <;>
      obtain ⟨hu, rfl⟩ := regSrc_some hsrc <;> rw [hsP, Option.some.injEq] at hu <;> subst hu
    · exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := 0) (by norm_num)
        (Place.partIn_H (by norm_num)) (by offset_tac)
    · exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := 0) (by norm_num)
        (Place.partIn_H (by norm_num)) (by offset_tac)

private theorem place_H_zero_neg {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0))
    (he : chartSign (donorWord v one 0) = -1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one 0) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one 0) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one 0
  have hκ := even_κH v one 0
  have hev := sign_v he
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  have hsP := Place.regsAt_donor_fst v one 0
  have hW := w1Odd_of_neg he
  simp only [leaves, expand, tileAltEvenPieces, hc3, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
    exfalso
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])
  · simp only [SurgicalAlt.altTypeOf, Place.getLast_donor_zero, Option.bind_some, hW] at hl
    cases one <;>
      simp [SurgicalAlt.altP1Coeff, Place.dl, stdPiece] at hl <;> subst hl <;>
      obtain ⟨hu, rfl⟩ := regSrc_some hsrc <;> rw [hsP, Option.some.injEq] at hu <;> subst hu
    · exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := 0) (by norm_num)
        (Place.partIn_H (by norm_num)) (by offset_tac)
    · exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := 0) (by norm_num)
        (Place.partIn_H (by norm_num)) (by offset_tac)

private theorem place_H_succ_pos {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one (M + 1)) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one (M + 1)
  have hκ := even_κH v one (M + 1)
  have hev := sign_v he
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hW1 := w1Odd_of_one he
  have hW : W1Odd (donorWord v one M) = false :=
    (Place.w1Odd_donor_succ v one M) ▸ hW1
  simp only [leaves, expand, tileAltEvenPieces, hc3, ↓reduceIte, Place.dropLast_donor_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · simp [SurgicalAlt.altTypeOf, Place.getLast_donor_succ, SurgicalAlt.altP1Coeff] at hl
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [↓reduceIte, Nat.sub_zero] at hi
    rw [hoff, haff]
    exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := i) (by omega)
      (Place.partIn_H (by omega)) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [↓reduceIte, Nat.sub_zero] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 2 := ⟨2 * M + 2 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 2 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := j) (by omega)
      (Place.partIn_H (by omega)) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs

private theorem place_H_succ_neg {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (donorWord v one (M + 1)) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one (M + 1)
  have hκ := even_κH v one (M + 1)
  have hev := sign_v he
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hW1 := w1Odd_of_neg he
  have hW : W1Odd (donorWord v one M) = true :=
    (Place.w1Odd_donor_succ v one M) ▸ hW1
  simp only [leaves, expand, tileAltEvenPieces, hc3, ↓reduceIte, Place.dropLast_donor_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · simp [SurgicalAlt.altTypeOf, Place.getLast_donor_succ, SurgicalAlt.altP1Coeff] at hl
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [↓reduceIte, Nat.sub_zero] at hi
    rw [hoff, haff]
    exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := i) (by omega)
      (Place.partIn_H (by omega)) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, rfl, rfl⟩ := mem_evenLLeaves_head hwM ha hsrc hs
    simp only [↓reduceIte, Nat.sub_zero] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 2 := ⟨2 * M + 2 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 2 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wJ hw (eps := 1) (by norm_num) hG hκ (k := j) (by omega)
      (Place.partIn_H (by omega)) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs

/-! ### The placements of chart one with alternate sources -/

private theorem eq_donorWord {w : Word} (h : ¬ Standard.IsBase w) :
    ∃ v one N, w = donorWord v one N := by
  rcases Word.eq_threes_or_eq_donorWord w with ⟨k, rfl⟩ | h'
  · exact absurd (Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)) h
  · exact h'

/-- **Lemma "Placements"** for the tiles `P`, `H` read in chart one and the alternate sources,
with the placed parts inside the part of the child: every such leaf (a head `J_i` of an even
L-correction, or the alternate parent `J_0` of `H`) is a placed grid part, a translation of the
native physical `J` of `v` at `w = v δ 3^N` that carries the part of `J` at `v` onto cells of the
strip part `J_i` of the rectangle rule, inside the part of the child. -/
theorem placementPart_one_alt_in : PlacementPart ChartOneType (fun t => ¬ StdType t) := by
  intro f _ w hw hb t ht l hl u t' hsrc hs
  obtain ⟨v, one, N, rfl⟩ := eq_donorWord hb
  cases N with
  | zero =>
    rcases ht with rfl | rfl
    · exact place_P_zero hl hsrc hs
    · rcases chartSign_eq_one_or (donorWord v one 0) with he | he
      · exact place_H_zero_pos hw he hl hsrc hs
      · exact place_H_zero_neg hw he hl hsrc hs
  | succ M =>
    rcases chartSign_eq_one_or (donorWord v one (M + 1)) with he | he <;>
      rcases ht with rfl | rfl
    · exact place_P_succ_pos hw he hl hsrc hs
    · exact place_H_succ_pos hw he hl hsrc hs
    · exact place_P_succ_neg hw he hl hsrc hs
    · exact place_H_succ_neg hw he hl hsrc hs

end FLatticePaper.Section9.Ident
