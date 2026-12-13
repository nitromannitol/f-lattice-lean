import FLatticePaper.Section9.IdentPlaceStdPieces
import FLatticePaper.Section9.IdentPlaceIn

/-! # Placements in chart one with standard sources (fl-a 852–949)

Lemma "Placements" for the tiles `P`, `H` (read in chart one) and the leaves whose source is a
standard tile `P` or `Q`: every such leaf is the placed part of the physical grid of its source
carried into the part of the child, where it agrees with the physical grid of the child
(`placementPart_one_std_in`).

At a nonbase physical word `w = v δ 3^N` the rectangle rule (`rectangleInduction`) gives the
child's normalized grid on the pieces `F_*`, `P_k`, `S_*` and their opposites. The child's
physical grid is its normalized grid read through `x = j` (`e = 1`) or `x = L₀ - j` (`e = -1`)
(`normLinkP`, `normLinkH`, `childLinkP`, `childLinkH`); a standard piece of signed slope `e w`
is the physical grid of its source, reflected on its width when `e = -1` (`stdReflect`). The
composite is a translation for the lower pieces and a reversal for their opposites; its plane
vector and gradient are the offset and the affine factor of the leaf (the offset tables
`p0Off`, `altOff`, `evenKCoeff` of the family at `w`). The pieces and their opposites lie in the
part of the child (`Place.sub_low`, `Place.sub_opp`), so the placed cells lie in the part of the
tile at `w` (`placementPart_one_std_in`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altQ0Coeff)

/-! ### The part of the child -/

/-- The part of the child of `P` read through `x = e J + m₀` is the part of `P` at
`v δ 3^N`. -/
private theorem in_P (v : Word) (one : Bool) (N : ℕ) :
    Place.InChild v one N 0 .P
      (if (tileNums 1 (donorWord v one N)).e = 1 then -(rectData 1 v one N 0).c
        else 2 * (tileNums 1 (donorWord v one N)).a - (rectData 1 v one N 0).c) := by
  intro J i h
  have hT : (rectData 1 v one N 0).h = (tileNums 1 (donorWord v one N)).a := rectData_h_zero ..
  have hac : (rectData 1 v one N 0).h = (rectData 1 v one N 0).a + (rectData 1 v one N 0).c := by
    simp only [RectData.h, RectData.t, RectData.c, rectData_N, rectData_eps]
    push_cast
    ring
  simp only [Place.childPart, rectData_eps, ↓reduceIte, Set.mem_setOf_eq] at h
  simp only [physPart, normPart, partRegionP, xyBox, lZero, lZeroP, Nat.cast_one, one_mul,
    Set.mem_setOf_eq, tileNums_e]
  simp only [tileNums_e] at h
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
    simp only [he, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] at h ⊢ <;> omega

/-- The part of the child of `H` read through `x = e J + m₀` is the part of `H` at
`v δ 3^N`. -/
private theorem in_H (v : Word) (one : Bool) (N : ℕ) :
    Place.InChild v one N 1 .H
      (if (tileNums 1 (donorWord v one N)).e = 1 then 0
        else (tileNums 1 (donorWord v one N)).h) := by
  intro J i h
  have hT : (rectData 1 v one N 1).h = (tileNums 1 (donorWord v one N)).h := rectData_h_one ..
  have hz : (tileNums 1 (donorWord v one N)).z = (rectData 1 v one N 1).a :=
    tileNums_donorWord_z ..
  have hq : (tileNums 1 (donorWord v one N)).q = (rectData 1 v one N 1).c :=
    tileNums_donorWord_q ..
  simp only [TileNums.h] at hT
  simp only [Place.childPart, rectData_eps, one_ne_zero, ↓reduceIte, Set.mem_setOf_eq] at h
  simp only [physPart, normPart, partRegionH, xyBox, lZero, lZeroQ, Nat.cast_one, one_mul,
    Set.mem_union, Set.mem_setOf_eq, tileNums_e, TileNums.a, TileNums.h]
  simp only [tileNums_e, TileNums.h] at h
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
    simp only [he, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] at h ⊢ <;> omega

/-! ### The leaves of `P` -/

set_option hygiene false in
/-- The offset identities: everything in the parents of `v`, by the sign and `δ`. -/
local macro "offset_tac" : tactic => `(tactic| (
  simp only [Place.rho, Place.sOff, he, hW, Place.w1Odd_donor_succ, tileNums_e, ↓reduceIte,
    RectData.uP, RectData.a, RectData.b,
    RectData.f, RectData.g, RectData.c, RectData.d, RectData.h, RectData.ell, RectData.t, rectData,
    chartPair, p0Off, p0Aff, offsetP0, q0Off, q0Aff, offsetQ0, vP1, vP2, vQ1, vQ2, aP2,
    pairAffine, offsetA, Construction.texV1Odd, Construction.texV1Even, Construction.texV2,
    fracOdd, fracEven, TileNums.a, TileNums.wa, TileNums.h, TileNums.wh, tileNums,
    parentsAt_donorWord_odd, donorWord_even_eq_combine, Parents.current, Parents.combine,
    Place.physCentre_P, Place.physSlope_P, evenLInitOff, evenLInitAff, altOff, altAff, coeffOff,
    coeffAffine, evenKCoeff, altShifts, altQ0Coeff, Place.parentsAt_dl, Parents.step, Place.dl,
    Prod.smul_mk,
    smul_eq_mul,
    show ¬ ((-1 : ℤ) = 1) by decide, Bool.not_true, Bool.not_false]
  cases one <;> simp only [Prod.mk.injEq, Prod.ext_iff] <;> repeat' apply And.intro
  all_goals simp [parentsAt_append_singleton, Parents.step, Parents.combine, Parents.current]
  all_goals ring))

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

private theorem even_κP (v : Word) (one : Bool) (N : ℕ) :
    Even (if (tileNums 1 (donorWord v one N)).e = 1 then (rectData 1 v one N 0).d
      else (rectData 1 v one N 0).d + 2 * (tileNums 1 (donorWord v one N)).wa) := by
  have hd : (2 : ℤ) ∣ (rectData 1 v one N 0).d := by
    simpa [vUnit_one] using rectData_s_dvd_d v one N (Or.inl rfl) 0
  split_ifs
  · exact even_iff_two_dvd.mpr hd
  · exact (even_iff_two_dvd.mpr hd).add (even_two_mul _)

private theorem place_P_zero_pos {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0))
    (he : chartSign (donorWord v one 0) = 1) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one 0) .P u t' l.piece.off l.piece.aff := by
  have hG := Place.child_P v one 0
  have hin := in_P v one 0
  have hκ := even_κP v one 0
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  have hsP := Place.regsAt_donor_fst v one 0
  have hsQ : (regsAt (donorWord v one 0)).2 = (regsAt (v ++ [Place.dl one])).2 := by
    rw [Place.donorWord_zero]
  simp only [leaves, expand, tileOddPieces, hc3, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW := w1Odd_of_one he
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)
  · exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wF hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · exact Place.wFo hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)

private theorem place_P_zero_neg {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0))
    (he : chartSign (donorWord v one 0) = -1) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one 0) .P u t' l.piece.off l.piece.aff := by
  have hG := Place.child_P v one 0
  have hin := in_P v one 0
  have hκ := even_κP v one 0
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  have hsP := Place.regsAt_donor_fst v one 0
  have hsQ : (regsAt (donorWord v one 0)).2 = (regsAt (v ++ [Place.dl one])).2 := by
    rw [Place.donorWord_zero]
  simp only [leaves, expand, tileOddPieces, hc3, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW := w1Odd_of_neg he
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)
  · exact Place.wF hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wFo hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)

private theorem place_P_zero {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0)) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one 0) .P u t' l.piece.off l.piece.aff := by
  rcases chartSign_eq_one_or (donorWord v one 0) with he | he
  · exact place_P_zero_pos hw he hl hsrc hs
  · exact place_P_zero_neg hw he hl hsrc hs

private theorem place_P_succ_pos {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one (M + 1)) .P u t' l.piece.off l.piece.aff := by
  have hG := Place.child_P v one (M + 1)
  have hin := in_P v one (M + 1)
  have hκ := even_κP v one (M + 1)
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hsP := Place.regsAt_donor_fst v one (M + 1)
  have hsQ := Place.regsAt_donor_snd_succ v one M
  have hWs := Place.w1Odd_donor_succ v one M
  simp only [leaves, expand, tileOddPieces, hc3, Bool.true_and, Place.dropLast_donor_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW1 := w1Odd_of_one he
  have hW : W1Odd (donorWord v one M) = false := hWs ▸ hW1
  simp only [hW1, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.mem_map,
    List.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wP hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wF hw (by norm_num) hG hκ hin hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wPo hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wFo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)

private theorem place_P_succ_neg {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one (M + 1)) .P u t' l.piece.off l.piece.aff := by
  have hG := Place.child_P v one (M + 1)
  have hin := in_P v one (M + 1)
  have hκ := even_κP v one (M + 1)
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hsP := Place.regsAt_donor_fst v one (M + 1)
  have hsQ := Place.regsAt_donor_snd_succ v one M
  have hWs := Place.w1Odd_donor_succ v one M
  simp only [leaves, expand, tileOddPieces, hc3, Bool.true_and, Place.dropLast_donor_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW1 := w1Odd_of_neg he
  have hW : W1Odd (donorWord v one M) = true := hWs ▸ hW1
  simp only [hW1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_map,
    List.mem_singleton, Bool.and_true, Bool.and_false] at hl
  rcases hl with rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wP hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wF hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wPo hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wFo hw (by norm_num) hG hκ hin hu (by offset_tac)

private theorem place_P_succ {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1))) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .P)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one (M + 1)) .P u t' l.piece.off l.piece.aff := by
  rcases chartSign_eq_one_or (donorWord v one (M + 1)) with he | he
  · exact place_P_succ_pos hw he hl hsrc hs
  · exact place_P_succ_neg hw he hl hsrc hs

/-! ### The leaves of `H` -/

private theorem even_κH (v : Word) (one : Bool) (N : ℕ) :
    Even (if (tileNums 1 (donorWord v one N)).e = 1 then 0
      else (tileNums 1 (donorWord v one N)).wh) := by
  split_ifs
  · exact ⟨0, by ring⟩
  · rw [tileNums_one_wh]
    exact Int.even_iff.mpr (by have := fracEven_parity (donorWord v one N); omega)

private theorem place_H_zero_pos {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0))
    (he : chartSign (donorWord v one 0) = 1) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one 0) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one 0
  have hin := in_H v one 0
  have hκ := even_κH v one 0
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  have hsP := Place.regsAt_donor_fst v one 0
  have hsQ : (regsAt (donorWord v one 0)).2 = (regsAt (v ++ [Place.dl one])).2 := by
    rw [Place.donorWord_zero]
  simp only [leaves, expand, tileAltEvenPieces, hc3, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (donorWord v one 0)).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW := w1Odd_of_one he
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · exact Place.wF hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wFo hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)

private theorem place_H_zero_neg {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0))
    (he : chartSign (donorWord v one 0) = -1) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one 0) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one 0
  have hin := in_H v one 0
  have hκ := even_κH v one 0
  have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
    rw [Place.getLast_donor_zero]; cases one <;> rfl
  have hsP := Place.regsAt_donor_fst v one 0
  have hsQ : (regsAt (donorWord v one 0)).2 = (regsAt (v ++ [Place.dl one])).2 := by
    rw [Place.donorWord_zero]
  simp only [leaves, expand, tileAltEvenPieces, hc3, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (donorWord v one 0)).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  have hW := w1Odd_of_neg he
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · exact Place.wF hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)
  · exact Place.wFo hw (by norm_num) hG hκ hin (hsQ ▸ hu) (by offset_tac)
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)
  · rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := 0) le_rfl (by offset_tac)

private theorem place_H_zero {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (donorWord v one 0)) {l : Leaf} (hl : l ∈ leaves f (donorWord v one 0) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one 0) .H u t' l.piece.off l.piece.aff := by
  rcases chartSign_eq_one_or (donorWord v one 0) with he | he
  · exact place_H_zero_pos hw he hl hsrc hs
  · exact place_H_zero_neg hw he hl hsrc hs

private theorem place_H_succ_pos {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one (M + 1)) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one (M + 1)
  have hin := in_H v one (M + 1)
  have hκ := even_κH v one (M + 1)
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hsP := Place.regsAt_donor_fst v one (M + 1)
  have hW : W1Odd (donorWord v one M) = false :=
    (Place.w1Odd_donor_succ v one M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileAltEvenPieces, hc3, ↓reduceIte, Place.dropLast_donor_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (donorWord v one (M + 1))).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wP hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wF hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wPo hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wFo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)

private theorem place_H_succ_neg {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one (M + 1)))
    (he : chartSign (donorWord v one (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (donorWord v one (M + 1)) .H)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (donorWord v one (M + 1)) .H u t' l.piece.off l.piece.aff := by
  have hG := Place.child_H v one (M + 1)
  have hin := in_H v one (M + 1)
  have hκ := even_κH v one (M + 1)
  have hwM : Physical (donorWord v one M) :=
    hw.of_prefix ⟨[Digit.three], (Place.donorWord_succ v one M).symm⟩
  have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
    rw [Place.getLast_donor_succ]; rfl
  have hsP := Place.regsAt_donor_fst v one (M + 1)
  have hW : W1Odd (donorWord v one M) = true :=
    (Place.w1Odd_donor_succ v one M) ▸ w1Odd_of_neg he
  simp only [leaves, expand, tileAltEvenPieces, hc3, ↓reduceIte, Place.dropLast_donor_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (donorWord v one (M + 1))).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wP hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wF hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wSo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.wS hw (by norm_num) hG hκ hin hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_evenLLeaves_std hwM ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.wPo hw (by norm_num) hG hκ hin (k := k) (by omega) (by offset_tac)
    · exact Place.wFo hw (by norm_num) hG hκ hin hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wP hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsP, Option.some.injEq] at hu; subst hu
    exact Place.wPo hw (by norm_num) hG hκ hin (k := M + 1) le_rfl (by offset_tac)

/-! ### The placements of chart one with standard sources -/

private theorem eq_donorWord {w : Word} (h : ¬ Standard.IsBase w) :
    ∃ v one N, w = donorWord v one N := by
  rcases Word.eq_threes_or_eq_donorWord w with ⟨k, rfl⟩ | h'
  · exact absurd (Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)) h
  · exact h'

/-- **Lemma "Placements"** for the tiles `P`, `H` read in chart one and the standard sources
`P`, `Q`, with the placed parts inside the part of the child: every such leaf is a placed grid
part inside the part of its tile, of the native variant. -/
theorem placementPart_one_std_in : PlacementPart ChartOneType StdType := by
  intro f _ w hw hb t ht l hl u t' hsrc hs
  obtain ⟨v, one, N, rfl⟩ := eq_donorWord hb
  cases N with
  | zero =>
    rcases ht with rfl | rfl
    · exact place_P_zero hw hl hsrc hs
    · exact place_H_zero hw hl hsrc hs
  | succ M =>
    rcases ht with rfl | rfl
    · exact place_P_succ hw hl hsrc hs
    · rcases chartSign_eq_one_or (donorWord v one (M + 1)) with he | he
      · exact place_H_succ_pos hw he hl hsrc hs
      · exact place_H_succ_neg hw he hl hsrc hs

end FLatticePaper.Section9.Ident
