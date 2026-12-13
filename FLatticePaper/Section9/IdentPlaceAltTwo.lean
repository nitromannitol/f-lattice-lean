import FLatticePaper.Section9.IdentPlaceAltTwoPieces

/-! # Placements in chart two with alternate sources (fl-a 869–874, 950–964)

Lemma "Placements" for the tiles `Q`, `J` (read in chart two at the turn of `w`) and the leaves
whose source is an alternate tile: every such leaf is a placed part of the physical `H` of `v`
inside the part of the child `w = v δ̃ 2^N` (`placementInPart_two_alt`).

The leaves with an alternate source are the heads of the odd L-corrections (`N ≥ 1`) and the
alternate parent of `J` (`N = 0`). By Lemma "Placements" the heads of the positive correction are
the strip parts `J_0, J_1, …` and those of the opposite correction `J_{t-1}, J_{t-2}, …` of the
rectangle rule of chart two; the alternate parent of `J` at `N = 0` is `J_0`. Each is a
translation of the physical `H` of `v` for `δ̃ = 3` (with a raised corner of the base part when
`v` is a base word) and a reversal for `δ̃ = 1`, whose plane vector and gradient are the offset
and the affine factor of the leaf (`offset_tac`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (swapW)
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.LCorrections (oddBridgeShift)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altP0Coeff altQ1Coeff)

private theorem regSrc_some {r : Option Word} {t t' : TileType} {u : Word}
    (h : regSrc r t = some (u, t')) : r = some u ∧ t' = t := by
  cases r <;> simp only [regSrc, Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨by rw [h.1], h.2.symm⟩

private theorem even_κQ (v : Word) (one : Bool) (N : ℕ) :
    Even (-Place.rho (tileNums 1 (Place.pw v one N)).e
      (1 * (tileNums 1 (Place.pw v one N)).wh)) := by
  refine (Place.even_rho2 _ ?_).neg
  rw [one_mul, tileNums_one_wh]
  exact Int.even_iff.mpr (by have := fracEven_parity (Place.pw v one N); omega)

private theorem even_κJ (v : Word) (one : Bool) (N : ℕ) :
    Even (-Place.rho (tileNums 1 (Place.pw v one N)).e
      (reflJ (tileNums 1 (Place.pw v one N)))) := by
  refine (Place.even_rho2 _ ?_).neg
  obtain ⟨m, hm⟩ := tileNums_one_wq_even (w := Place.pw v one N)
  exact ⟨(tileNums 1 (Place.pw v one N)).wa - m, by rw [reflJ, hm]; ring⟩

private theorem w1Odd_of_one {w : Word} (he : chartSign w = 1) : W1Odd w = false := by
  cases h : W1Odd w
  · rfl
  · rw [(Place.w1Odd_iff _).1 h] at he; norm_num at he

set_option hygiene false in
/-- The offset identities: everything in the parents of `v`, by the signs and `δ̃`. -/
local macro "offset_tac" : tactic => `(tactic| (
  simp only [Place.ix_c, Place.physCentre_H, Place.physSlope_H]
  simp only [Place.rho, Place.sOff, tileNums_e, he, hev, hW, ↓reduceIte, RectData.a, RectData.b,
    RectData.f, RectData.g, RectData.c, RectData.d, RectData.h, RectData.ell, RectData.t,
    rectData_one, rectData_N, rectData_eps, rectData_r, hz, hq, hγ, hφ, RectData.ix,
    q0Off, q0Aff, offsetQ0, p0Off, p0Aff, offsetP0, oddBridgeShift, Place.w1Odd_pw_succ, altOff,
    altAff, coeffOff, coeffAffine, altShifts, altP0Coeff, altQ1Coeff, oddKCoeff, oddLInitOff,
    oddLInitAff, vP1, vP2, vQ1, vQ2, aP2, pairAffine, offsetA,
    Construction.texV1Odd, Construction.texV1Even, Construction.texV2,
    fracOdd, fracEven, TileNums.a, TileNums.wa, TileNums.h, TileNums.wh, TileNums.wq, tileNums,
    chartPair, Place.parentsAt_pw, Place.parentsAt_dt, Parents.current, Parents.combine,
    Prod.smul_mk, smul_eq_mul, show ¬ ((-1 : ℤ) = 1) by decide, Bool.not_true, Bool.not_false]
  (try cases one) <;> simp only [Prod.mk.injEq, Prod.ext_iff] <;> repeat' apply And.intro
  all_goals simp [Place.dt, Parents.step, Parents.current, Parents.combine, hd, hz, hq, hγ, hφ,
    Int.add_mul_ediv_right, RectData.h, RectData.a, RectData.ell, RectData.t, reflJ, lZeroJ,
    TileNums.a, TileNums.wa, TileNums.h, TileNums.wh, Int.mul_ediv_cancel_left,
    Int.mul_ediv_cancel]
  all_goals first | ring1 | omega))


private theorem place_Q_succ_f_pos {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v false (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v false (M + 1)))
    (he : chartSign (Place.pw v false (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v false (M + 1)) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v false (M + 1)) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v false (M + 1)
  have hκ := even_κQ v false (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v false (M + 1) 0
  have hev : chartSign v = 1 := by
    have := Place.sign_pw v false (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v false (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v false M) = false :=
    (Place.w1Odd_pw_succ v false M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 1 := ⟨2 * M + 1 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 1 - j := by omega
    rw [hoff, haff, hi']
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 0 j (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inQ v false (M + 1)) (k := j)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    rw [hoff, haff]
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 0 i (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inQ v false (M + 1)) (k := i)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_Q_succ_f_neg {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v false (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v false (M + 1)))
    (he : chartSign (Place.pw v false (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v false (M + 1)) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v false (M + 1)) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v false (M + 1)
  have hκ := even_κQ v false (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v false (M + 1) 0
  have hev : chartSign v = -1 := by
    have := Place.sign_pw v false (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v false (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v false M) = true :=
    (Place.w1Odd_pw_succ v false M) ▸ (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 1 := ⟨2 * M + 1 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 1 - j := by omega
    rw [hoff, haff, hi']
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 0 j (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inQ v false (M + 1)) (k := j)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    rw [hoff, haff]
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 0 i (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inQ v false (M + 1)) (k := i)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_Q_succ_t_pos {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v true (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v true (M + 1)))
    (he : chartSign (Place.pw v true (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v true (M + 1)) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v true (M + 1)) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v true (M + 1)
  have hκ := even_κQ v true (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v true (M + 1) 0
  have hev : chartSign v = -1 := by
    have := Place.sign_pw v true (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v true (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v true M) = false :=
    (Place.w1Odd_pw_succ v true M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 1 := ⟨2 * M + 1 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 1 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inQ v true (M + 1)) (k := j)
      (by simp [RectData.t]; omega) (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    rw [hoff, haff]
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inQ v true (M + 1)) (k := i)
      (by simp [RectData.t]; omega) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_Q_succ_t_neg {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v true (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v true (M + 1)))
    (he : chartSign (Place.pw v true (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v true (M + 1)) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v true (M + 1)) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v true (M + 1)
  have hκ := even_κQ v true (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v true (M + 1) 0
  have hev : chartSign v = 1 := by
    have := Place.sign_pw v true (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v true (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v true M) = true :=
    (Place.w1Odd_pw_succ v true M) ▸ (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 1 := ⟨2 * M + 1 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 1 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inQ v true (M + 1)) (k := j)
      (by simp [RectData.t]; omega) (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    rw [hoff, haff]
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inQ v true (M + 1)) (k := i)
      (by simp [RectData.t]; omega) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_J_succ_f_pos {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v false (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v false (M + 1)))
    (he : chartSign (Place.pw v false (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v false (M + 1)) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v false (M + 1)) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v false (M + 1)
  have hκ := even_κJ v false (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v false (M + 1) 1
  have hev : chartSign v = 1 := by
    have := Place.sign_pw v false (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v false (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v false M) = false :=
    (Place.w1Odd_pw_succ v false M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileAltOddPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · simp [SurgicalAlt.altTypeOf, Place.getLast_pw_succ, SurgicalAlt.altQ1Coeff] at hl
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 2 := ⟨2 * M + 2 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 2 - j := by omega
    rw [hoff, haff, hi']
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 1 j (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inJ v false (M + 1)) (k := j)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    rw [hoff, haff]
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 1 i (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inJ v false (M + 1)) (k := i)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_J_succ_f_neg {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v false (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v false (M + 1)))
    (he : chartSign (Place.pw v false (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v false (M + 1)) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v false (M + 1)) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v false (M + 1)
  have hκ := even_κJ v false (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v false (M + 1) 1
  have hev : chartSign v = -1 := by
    have := Place.sign_pw v false (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v false (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v false M) = true :=
    (Place.w1Odd_pw_succ v false M) ▸ (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileAltOddPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · simp [SurgicalAlt.altTypeOf, Place.getLast_pw_succ, SurgicalAlt.altQ1Coeff] at hl
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 2 := ⟨2 * M + 2 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 2 - j := by omega
    rw [hoff, haff, hi']
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 1 j (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inJ v false (M + 1)) (k := j)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    rw [hoff, haff]
    obtain ⟨V, hV, hadj⟩ := Place.variant v (M + 1) 1 i (by simp [RectData.t]; omega)
      (fun _ => by simp only [RectData.t, rectData_N, rectData_eps]; omega)
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inJ v false (M + 1)) (k := i)
      (by simp [RectData.t]; omega) hV hadj (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_J_succ_t_pos {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v true (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v true (M + 1)))
    (he : chartSign (Place.pw v true (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v true (M + 1)) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v true (M + 1)) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v true (M + 1)
  have hκ := even_κJ v true (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v true (M + 1) 1
  have hev : chartSign v = -1 := by
    have := Place.sign_pw v true (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v true (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v true M) = false :=
    (Place.w1Odd_pw_succ v true M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileAltOddPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · simp [SurgicalAlt.altTypeOf, Place.getLast_pw_succ, SurgicalAlt.altQ1Coeff] at hl
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 2 := ⟨2 * M + 2 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 2 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inJ v true (M + 1)) (k := j)
      (by simp [RectData.t]; omega) (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    rw [hoff, haff]
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inJ v true (M + 1)) (k := i)
      (by simp [RectData.t]; omega) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs

private theorem place_J_succ_t_neg {f : Word → JSlice} {v : Word} {M : ℕ}
    (hw : Physical (Place.pw v true (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v true (M + 1)))
    (he : chartSign (Place.pw v true (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v true (M + 1)) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v true (M + 1)) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v true (M + 1)
  have hκ := even_κJ v true (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v true (M + 1) 1
  have hev : chartSign v = 1 := by
    have := Place.sign_pw v true (M + 1)
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v true (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hW : W1Odd (Place.pw v true M) = true :=
    (Place.w1Odd_pw_succ v true M) ▸ (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileAltOddPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · simp [SurgicalAlt.altTypeOf, Place.getLast_pw_succ, SurgicalAlt.altQ1Coeff] at hl
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i + j = 2 * M + 2 := ⟨2 * M + 2 - i, by omega⟩
    have hi' : (i : ℤ) = 2 * M + 2 - j := by omega
    rw [hoff, haff, hi']
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inJ v true (M + 1)) (k := j)
      (by simp [RectData.t]; omega) (by offset_tac)
  · simp only [composePiece]
    obtain ⟨i, hi, hoff, haff, hu, rfl⟩ := Place.mem_oddLLeaves_head ha hsrc hs
    rw [hu]
    simp only [↓reduceIte, Nat.sub_zero] at hi
    rw [hoff, haff]
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inJ v true (M + 1)) (k := i)
      (by simp [RectData.t]; omega) (by offset_tac)
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inl rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs
  · obtain ⟨-, rfl⟩ := regSrc_some hsrc; exact absurd (Or.inr rfl) hs


/-- At `N = 0` every source of `Q` is a standard. -/
private theorem place_Q_zero {f : Word → JSlice} {v : Word} {one : Bool}
    {l : Leaf} (hl : l ∈ leaves f (Place.pw v one 0) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v one 0) .Q u t' l.piece.off l.piece.aff := by
  have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; cases one <;> rfl
  simp only [leaves, expand, tileEvenPieces, hc2, Bool.false_eq_true, ↓reduceIte,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons, List.flatten_nil,
    List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  exfalso
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])

/-- At `N = 0` the only alternate source of `J` is its alternate parent, the part `J_0`. -/
private theorem place_J_zero_f_pos {f : Word → JSlice} {v : Word}
    (hw : Physical (Place.pw v false 0)) (hb : ¬ Standard.IsBase (Place.pw v false 0))
    (he : chartSign (Place.pw v false 0) = 1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v false 0) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v false 0) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v false 0
  have hκ := even_κJ v false 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v false 0 1
  have hev : chartSign v = 1 := by
    have := Place.sign_pw v false 0
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v false 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; rfl
  have hsQ := Place.regsAt_pw_snd v false 0
  have hW := w1Odd_of_one he
  simp only [leaves, expand, tileAltOddPieces, hc2, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
    exfalso
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])
  · simp only [SurgicalAlt.altTypeOf, Place.getLast_pw_zero, Option.bind_some, hW] at hl
    simp [SurgicalAlt.altQ1Coeff, Place.dt, stdPiece] at hl
    subst hl
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ, Option.some.injEq] at hu
    rw [← hu]
    have hq0 : (rectData 2 (swapW v) false 0 1).q = 0 → 2 ≤ (rectData 2 (swapW v) false 0 1).t :=
      fun h0 => absurd (Or.inr (Or.inl fun x hx => by
        have h3 := Place.three_of_odd_zero (by omega : (parentsAt v).odd.num = 0)
        simp only [Place.pw, Place.dt, List.replicate_zero, List.append_nil, List.mem_append,
          List.mem_singleton, Bool.false_eq_true, ↓reduceIte] at hx
        rcases hx with hx | hx
        · exact h3 x hx
        · exact hx)) hb
    obtain ⟨V, hV, hadj⟩ := Place.variant v 0 1 0 (by simp [RectData.t]) hq0
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inJ v false 0) (k := 0)
      (by simp [RectData.t]) hV hadj (by offset_tac)

/-- At `N = 0` the only alternate source of `J` is its alternate parent, the part `J_0`. -/
private theorem place_J_zero_f_neg {f : Word → JSlice} {v : Word}
    (hw : Physical (Place.pw v false 0)) (hb : ¬ Standard.IsBase (Place.pw v false 0))
    (he : chartSign (Place.pw v false 0) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v false 0) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v false 0) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v false 0
  have hκ := even_κJ v false 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v false 0 1
  have hev : chartSign v = -1 := by
    have := Place.sign_pw v false 0
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v false 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; rfl
  have hsQ := Place.regsAt_pw_snd v false 0
  have hW := (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileAltOddPieces, hc2, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
    exfalso
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])
  · simp only [SurgicalAlt.altTypeOf, Place.getLast_pw_zero, Option.bind_some, hW] at hl
    simp [SurgicalAlt.altQ1Coeff, Place.dt, stdPiece] at hl
    subst hl
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ, Option.some.injEq] at hu
    rw [← hu]
    have hq0 : (rectData 2 (swapW v) false 0 1).q = 0 → 2 ≤ (rectData 2 (swapW v) false 0 1).t :=
      fun h0 => absurd (Or.inr (Or.inl fun x hx => by
        have h3 := Place.three_of_odd_zero (by omega : (parentsAt v).odd.num = 0)
        simp only [Place.pw, Place.dt, List.replicate_zero, List.append_nil, List.mem_append,
          List.mem_singleton, Bool.false_eq_true, ↓reduceIte] at hx
        rcases hx with hx | hx
        · exact h3 x hx
        · exact hx)) hb
    obtain ⟨V, hV, hadj⟩ := Place.variant v 0 1 0 (by simp [RectData.t]) hq0
    exact Place.wH2tr hw hb (by norm_num) hG hκ (Place.inJ v false 0) (k := 0)
      (by simp [RectData.t]) hV hadj (by offset_tac)

/-- At `N = 0` the only alternate source of `J` is its alternate parent, the part `J_0`. -/
private theorem place_J_zero_t_pos {f : Word → JSlice} {v : Word}
    (hw : Physical (Place.pw v true 0)) (hb : ¬ Standard.IsBase (Place.pw v true 0))
    (he : chartSign (Place.pw v true 0) = 1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v true 0) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v true 0) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v true 0
  have hκ := even_κJ v true 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v true 0 1
  have hev : chartSign v = -1 := by
    have := Place.sign_pw v true 0
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v true 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; rfl
  have hsQ := Place.regsAt_pw_snd v true 0
  have hW := w1Odd_of_one he
  simp only [leaves, expand, tileAltOddPieces, hc2, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
    exfalso
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])
  · simp only [SurgicalAlt.altTypeOf, Place.getLast_pw_zero, Option.bind_some, hW] at hl
    simp [SurgicalAlt.altQ1Coeff, Place.dt, stdPiece] at hl
    subst hl
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ, Option.some.injEq] at hu
    rw [← hu]
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inJ v true 0) (k := 0)
      (by simp [RectData.t]) (by offset_tac)

/-- At `N = 0` the only alternate source of `J` is its alternate parent, the part `J_0`. -/
private theorem place_J_zero_t_neg {f : Word → JSlice} {v : Word}
    (hw : Physical (Place.pw v true 0)) (hb : ¬ Standard.IsBase (Place.pw v true 0))
    (he : chartSign (Place.pw v true 0) = -1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v true 0) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    GridPlaced (Place.pw v true 0) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v true 0
  have hκ := even_κJ v true 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v true 0 1
  have hev : chartSign v = 1 := by
    have := Place.sign_pw v true 0
    rw [he, tileNums_e] at this; simp at this; linarith
  have hc2 : decide ((Place.pw v true 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; rfl
  have hsQ := Place.regsAt_pw_snd v true 0
  have hW := (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileAltOddPieces, hc2, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
    exfalso
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨-, rfl⟩ := regSrc_some hsrc <;> exact hs (by simp [StdType])
  · simp only [SurgicalAlt.altTypeOf, Place.getLast_pw_zero, Option.bind_some, hW] at hl
    simp [SurgicalAlt.altQ1Coeff, Place.dt, stdPiece] at hl
    subst hl
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ, Option.some.injEq] at hu
    rw [← hu]
    exact Place.wH2rev hw hb (by norm_num) hG hκ (Place.inJ v true 0) (k := 0)
      (by simp [RectData.t]) (by offset_tac)

/-! ### The placements of chart two with alternate sources -/

private theorem eq_pw {w : Word} (h : ¬ Standard.IsBase w) : ∃ v one N, w = Place.pw v one N := by
  rcases Word.eq_threes_or_eq_donorWord (swapW w) with ⟨k, hk⟩ | ⟨v, one, N, hv⟩
  · refine absurd (Or.inr (Or.inr fun d hd => ?_)) h
    have hd' : Digit.swapTwoThree d ∈ swapW w := List.mem_map_of_mem hd
    rw [hk] at hd'
    have := List.eq_of_mem_replicate hd'
    cases d <;> simp_all [Digit.swapTwoThree]
  · refine ⟨swapW v, one, N, ?_⟩
    have h2 := Place.swapW_pw (swapW v) one N
    rw [AltRotStep.swapW_swapW] at h2
    rw [← AltRotStep.swapW_swapW w, hv, ← h2, AltRotStep.swapW_swapW]

/-- **Lemma "Placements"** for the tiles `Q`, `J` read in chart two and the alternate sources,
inside the part of the child: every such leaf (a head of an odd L-correction, or the alternate
parent of `J`) is a placed part of the physical `H` of `v` at `w = v δ̃ 2^N` whose cells lie in
the part of `w`. -/
theorem placementInPart_two_alt :
    PlacementPart (fun t => ¬ ChartOneType t) (fun t => ¬ StdType t) := by
  intro f _ w hw hb t ht l hl u t' hsrc hs
  obtain ⟨v, one, N, rfl⟩ := eq_pw hb
  have ht' : t = .Q ∨ t = .J := by
    cases t <;> simp_all [ChartOneType]
  cases N with
  | zero =>
    rcases ht' with rfl | rfl
    · exact place_Q_zero hl hsrc hs
    · cases one <;> rcases chartSign_eq_one_or (Place.pw v _ 0) with he | he
      · exact place_J_zero_f_pos hw hb he hl hsrc hs
      · exact place_J_zero_f_neg hw hb he hl hsrc hs
      · exact place_J_zero_t_pos hw hb he hl hsrc hs
      · exact place_J_zero_t_neg hw hb he hl hsrc hs
  | succ M =>
    cases one <;> rcases ht' with rfl | rfl <;>
      rcases chartSign_eq_one_or (Place.pw v _ (M + 1)) with he | he
    · exact place_Q_succ_f_pos hw hb he hl hsrc hs
    · exact place_Q_succ_f_neg hw hb he hl hsrc hs
    · exact place_J_succ_f_pos hw hb he hl hsrc hs
    · exact place_J_succ_f_neg hw hb he hl hsrc hs
    · exact place_Q_succ_t_pos hw hb he hl hsrc hs
    · exact place_Q_succ_t_neg hw hb he hl hsrc hs
    · exact place_J_succ_t_pos hw hb he hl hsrc hs
    · exact place_J_succ_t_neg hw hb he hl hsrc hs

end FLatticePaper.Section9.Ident
