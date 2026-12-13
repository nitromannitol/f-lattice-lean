import FLatticePaper.Section9.IdentPlaceStdTwoBump
import FLatticePaper.Section9.IdentPlaceIn

/-! # Placements in chart two with standard sources (fl-a 852–949)

Lemma "Placements" for the tiles `Q` and `J`, read in chart two at `swapW w`, and the standard
sources `P`, `Q`. A nonbase physical word is `w = v δ̃ 2^N` (`Place.pw`). The leaves of `Q` and
`J` at `w` are, in order, `S_*` (the odd register of `w`), the copies after a `2` (the stems
`P_{N-1-j}` and the bridge `F_*` of the odd L-corrections, or `F_*` itself when `N = 0`), the
opposite of `S_*`, and `P_N` with its opposite; the heads and the alternate parent have the
source `H`. Each leaf is placed by the pieces of `IdentPlaceStdTwoPieces` and
`IdentPlaceStdTwoBump` once its plane vector and gradient are identified with those of the
decomposition (`offset_tac`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (swapW)
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.LCorrections (oddBridgeShift)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altP0Coeff)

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

/-- After `v ∈ 3^*` the odd register of `v δ̃` is empty unless `δ̃ = 1`. -/
private theorem bridge_one {v u : Word} {one : Bool}
    (hu : (regsAt (v ++ [Place.dt one])).1 = some u) (h : ∀ x ∈ v, x = Digit.three) :
    one = true := by
  have := Place.num_pos_of_reg hu
  cases one
  · rw [Place.parentsAt_dt, Place.parents_of_three h] at this
    simp [Place.dt, Parents.step] at this
  · rfl

private theorem w1Odd_of_one {w : Word} (he : chartSign w = 1) : W1Odd w = false := by
  cases h : W1Odd w
  · rfl
  · rw [(Place.w1Odd_iff _).1 h] at he; norm_num at he

set_option hygiene false in
/-- The offset identities: everything in the parents of `v`, by the sign and `δ̃`. -/
local macro "offset_tac" : tactic => `(tactic| (
  simp only [Place.ix_c]
  simp only [Place.rho, Place.sOff, tileNums_e, he, hW, ↓reduceIte, RectData.a, RectData.b,
    RectData.f, RectData.g, RectData.c, RectData.d, RectData.h, RectData.ell, RectData.t,
    rectData_one, rectData_N, rectData_eps, rectData_r, hz, hq, hγ, hφ, RectData.ix,
    q0Off, q0Aff, offsetQ0, p0Off, p0Aff, offsetP0, oddBridgeShift, Place.w1Odd_pw_succ, altOff,
    altAff, coeffOff, coeffAffine, altShifts, altP0Coeff, oddKCoeff, oddLInitOff, oddLInitAff,
    vP1, vP2, vQ1, vQ2, aP2, pairAffine, offsetA,
    Construction.texV1Odd, Construction.texV1Even, Construction.texV2,
    fracOdd, fracEven, TileNums.a, TileNums.wa, TileNums.h, TileNums.wh, tileNums, chartPair,
    Place.parentsAt_pw, Place.parentsAt_dt, Parents.current, Parents.combine,
    Prod.smul_mk, smul_eq_mul, show ¬ ((-1 : ℤ) = 1) by decide, Bool.not_true, Bool.not_false]
  (try cases one) <;> simp only [Prod.mk.injEq, Prod.ext_iff] <;> repeat' apply And.intro
  all_goals simp [Place.dt, Parents.step, Parents.current, Parents.combine, hd, hz, hq, hγ, hφ,
    Int.add_mul_ediv_right, RectData.h, RectData.a, RectData.ell, RectData.t, reflJ, lZeroJ,
    TileNums.a, TileNums.wa, TileNums.h, TileNums.wh,
    Int.mul_ediv_cancel_left, Int.mul_ediv_cancel]
  all_goals (try simp only [ht', ↓reduceIte, Prod.fst_zero, Prod.snd_zero])
  all_goals first | ring1 | omega))

private theorem place_Q_zero_pos {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (Place.pw v one 0)) (hb : ¬ Standard.IsBase (Place.pw v one 0))
    (he : chartSign (Place.pw v one 0) = 1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v one 0) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one 0) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v one 0
  have hκ := even_κQ v one 0
  have hP := Place.partIn_Q2 v one 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one 0 0
  have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; cases one <;> rfl
  have hsQ := Place.regsAt_pw_snd v one 0
  have hW := w1Odd_of_one he
  simp only [leaves, expand, tileEvenPieces, hc2, Bool.false_eq_true,
    ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_Q_succ_pos {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (Place.pw v one (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v one (M + 1)))
    (he : chartSign (Place.pw v one (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v one (M + 1)) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one (M + 1)) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v one (M + 1)
  have hκ := even_κQ v one (M + 1)
  have hP := Place.partIn_Q2 v one (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one (M + 1) 0
  have hc2 : decide ((Place.pw v one (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hsQ := Place.regsAt_pw_snd v one (M + 1)
  have hW : W1Odd (Place.pw v one M) = false :=
    (Place.w1Odd_pw_succ v one M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Poq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Pq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_Q_zero_neg {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (Place.pw v one 0)) (hb : ¬ Standard.IsBase (Place.pw v one 0))
    (he : chartSign (Place.pw v one 0) = -1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v one 0) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one 0) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v one 0
  have hκ := even_κQ v one 0
  have hP := Place.partIn_Q2 v one 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one 0 0
  have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; cases one <;> rfl
  have hsQ := Place.regsAt_pw_snd v one 0
  have hW := (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileEvenPieces, hc2, Bool.false_eq_true,
    ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_Q_succ_neg {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (Place.pw v one (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v one (M + 1)))
    (he : chartSign (Place.pw v one (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v one (M + 1)) .Q)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one (M + 1)) .Q u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_Q2 v one (M + 1)
  have hκ := even_κQ v one (M + 1)
  have hP := Place.partIn_Q2 v one (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one (M + 1) 0
  have hc2 : decide ((Place.pw v one (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hsQ := Place.regsAt_pw_snd v one (M + 1)
  have hW : W1Odd (Place.pw v one M) = true :=
    (Place.w1Odd_pw_succ v one M) ▸ (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
    List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Poq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Pq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_J_zero_pos {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (Place.pw v one 0)) (hb : ¬ Standard.IsBase (Place.pw v one 0))
    (he : chartSign (Place.pw v one 0) = 1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v one 0) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one 0) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v one 0
  have hκ := even_κJ v one 0
  have hP := Place.partIn_J2 v one 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one 0 1
  have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; cases one <;> rfl
  have hsQ := Place.regsAt_pw_snd v one 0
  have hW := w1Odd_of_one he
  simp only [leaves, expand, tileAltOddPieces, hc2, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (Place.pw v one 0)).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_J_succ_pos {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (Place.pw v one (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v one (M + 1)))
    (he : chartSign (Place.pw v one (M + 1)) = 1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v one (M + 1)) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one (M + 1)) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v one (M + 1)
  have hκ := even_κJ v one (M + 1)
  have hP := Place.partIn_J2 v one (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one (M + 1) 1
  have hc2 : decide ((Place.pw v one (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hsQ := Place.regsAt_pw_snd v one (M + 1)
  have hW : W1Odd (Place.pw v one M) = false :=
    (Place.w1Odd_pw_succ v one M) ▸ w1Odd_of_one he
  simp only [leaves, expand, tileAltOddPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (Place.pw v one (M + 1))).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Poq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Pq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_J_zero_neg {f : Word → JSlice} {v : Word} {one : Bool}
    (hw : Physical (Place.pw v one 0)) (hb : ¬ Standard.IsBase (Place.pw v one 0))
    (he : chartSign (Place.pw v one 0) = -1) {l : Leaf} (hl : l ∈ leaves f (Place.pw v one 0) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one 0) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v one 0
  have hκ := even_κJ v one 0
  have hP := Place.partIn_J2 v one 0
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one 0 1
  have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
    rw [Place.getLast_pw_zero]; cases one <;> rfl
  have hsQ := Place.regsAt_pw_snd v one 0
  have hW := (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileAltOddPieces, hc2, Bool.false_eq_true, ↓reduceIte] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (Place.pw v one 0)).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨hu, rfl⟩ := regSrc_some hsrc
  · exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [Place.pw_zero] at hu
    exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

private theorem place_J_succ_neg {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (Place.pw v one (M + 1))) (hb : ¬ Standard.IsBase (Place.pw v one (M + 1)))
    (he : chartSign (Place.pw v one (M + 1)) = -1) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v one (M + 1)) .J)
    {u : Word} {t' : TileType} (hsrc : l.src = some (u, t')) (hs : StdType t') :
    GridPlaced (Place.pw v one (M + 1)) .J u t' l.piece.off l.piece.aff := by
  obtain ⟨K0, hG⟩ := Place.child_J2 v one (M + 1)
  have hκ := even_κJ v one (M + 1)
  have hP := Place.partIn_J2 v one (M + 1)
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one (M + 1) 1
  have hc2 : decide ((Place.pw v one (M + 1)).getLast? = some Digit.two) = true := by
    rw [Place.getLast_pw_succ]; rfl
  have hsQ := Place.regsAt_pw_snd v one (M + 1)
  have hW : W1Odd (Place.pw v one M) = true :=
    (Place.w1Odd_pw_succ v one M) ▸ (Place.w1Odd_iff _).2 he
  simp only [leaves, expand, tileAltOddPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (Place.pw v one (M + 1))).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    obtain ⟨-, rfl⟩ := regSrc_some hsrc
    rcases hs with h | h <;> cases h
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
    List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
    List.mem_map] at hl
  rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2S hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Poq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Foq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · simp only [composePiece]
    rcases Place.mem_oddLLeaves_std ha hsrc hs with ⟨j, hj, hoff, haff, rfl, rfl⟩ |
      ⟨hoff, haff, hu, rfl⟩ <;> rw [hoff, haff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Place.w2Pq hw hb (by norm_num) hG hκ hP (k := k) (by omega) (by offset_tac)
    · by_cases ht : ∀ x ∈ v, x = Digit.three
      · obtain rfl := bridge_one hu ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
      · have ht' : (∀ x ∈ v, x = Digit.three) ↔ False := iff_false_intro ht
        exact Place.w2Fq hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    exact Place.w2So hw hb (by norm_num) hG hκ hP hu (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Pq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)
  · obtain ⟨hu, rfl⟩ := regSrc_some hsrc
    rw [hsQ] at hu; cases hu
    exact Place.w2Poq hw hb (by norm_num) hG hκ hP le_rfl (by offset_tac)

/-! ### The placements of chart two with standard sources -/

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

/-- **Lemma "Placements"** for the tiles `Q`, `J` read in chart two and the standard sources
`P`, `Q`: every such leaf is a placed grid part inside the part of its tile (with a raised
corner of the base source at `q = 0`). -/
theorem placementPart_two_std_in : PlacementPart (fun t => ¬ ChartOneType t) StdType := by
  intro f _ w hw hb t ht l hl u t' hsrc hs
  obtain ⟨v, one, N, rfl⟩ := eq_pw hb
  have ht' : t = .Q ∨ t = .J := by
    cases t <;> simp_all [ChartOneType]
  cases N with
  | zero =>
    rcases ht' with rfl | rfl <;> rcases chartSign_eq_one_or (Place.pw v one 0) with he | he
    · exact place_Q_zero_pos hw hb he hl hsrc hs
    · exact place_Q_zero_neg hw hb he hl hsrc hs
    · exact place_J_zero_pos hw hb he hl hsrc hs
    · exact place_J_zero_neg hw hb he hl hsrc hs
  | succ M =>
    rcases ht' with rfl | rfl <;> rcases chartSign_eq_one_or (Place.pw v one (M + 1)) with he | he
    · exact place_Q_succ_pos hw hb he hl hsrc hs
    · exact place_Q_succ_neg hw hb he hl hsrc hs
    · exact place_J_succ_pos hw hb he hl hsrc hs
    · exact place_J_succ_neg hw hb he hl hsrc hs

end FLatticePaper.Section9.Ident
