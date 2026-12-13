import FLatticePaper.Section9.IdentMeetAlt
import FLatticePaper.Tiles.PaperAltDomains

/-! # The leaves of a tile decomposition meet: the alternate tiles after a base word
(the proof of Proposition 9.2)

Without correction, the leaves of an alternate tile at `w = v d` are six standard copies and the
alternate parent, the base alternate tile of `v`. At a physical word that is not a base word with
`v` a base word, `v = 3^k` and `d` is `1`, or `2` with `k ≥ 1`. The base alternate tile of `v` is
given by its printed shape (`PaperAltBase`), so it meets the standard copies at sites read off that
shape, chosen away from the omitted sites of Lemma 9.7. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-! ### The base words before the last letter -/

/-- The parents of `3^k` are `0/1` and `1/(2k+1)`. -/
private theorem Meet.parents_threes (k : ℕ) :
    parentsAt (List.replicate k Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * k + 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', parentsAt_append_singleton, ih]
    simp [Parents.step, Parents.current, Parents.combine]; ring

private theorem Meet.W1Odd_threes (k : ℕ) : W1Odd (List.replicate k Digit.three) = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', ConnectedAltL.W1Odd_snoc_three, ih]

/-- A physical word that is not a base word, after a base word `v`: `v = 3^k`, and the last
letter is `1`, or `2` with `k ≥ 1`. -/
private theorem base_shape {w v : Word} {d : Digit} (hw : w = v ++ [d])
    (hv : Standard.IsBase v) (hp : Physical w) (hb : ¬ Standard.IsBase w) :
    ∃ k, v = List.replicate k Digit.three ∧ (d = .one ∨ (d = .two ∧ 1 ≤ k)) := by
  subst hw
  have h3 : ∀ x ∈ v, x = Digit.three := by
    rcases hv with rfl | h3 | h2
    · simp
    · exact h3
    · rcases v with _ | ⟨a, v⟩
      · simp
      · exfalso
        have := h2 a (by simp)
        subst this
        simp [Physical] at hp
  refine ⟨v.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩, ?_⟩
  cases d
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, ?_⟩
    rcases v with _ | ⟨a, v⟩
    · simp [Physical] at hp
    · simp
  · exfalso
    apply hb
    refine Or.inr (Or.inl fun x hx => ?_)
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h3 x hx
    · exact hx

/-! ### The base alternate tiles of `3^k` -/

private theorem Meet.isBase_threes (k : ℕ) : Standard.IsBase (List.replicate k Digit.three) :=
  Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)

private theorem Meet.altEven_threes (k : ℕ) :
    SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three) =
      PaperAltBase.stairAltF (2 * (k : ℤ) + 3) := by
  rw [PaperAltDomains.altEvenTile_base _ (Meet.isBase_threes k)]
  rcases k with _ | k
  · simp [PaperAltBase.paperAltBaseTiles]
  · simp [PaperAltBase.paperAltBaseTiles]

private theorem altOdd_threes (k : ℕ) (hk : 1 ≤ k) :
    SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three) =
      Standard.shift (PaperAltBase.ladderAltF (2 * (k : ℤ) + 2)) (1, 1) := by
  rw [PaperAltDomains.altOddTile_base _ (Meet.isBase_threes k)]
  rcases k with _ | k
  · omega
  · simp [PaperAltBase.paperAltBaseTiles]

private theorem altOdd_nil :
    SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles [] =
      Standard.shift (PaperAltBase.nearStairAltF 3) (0, -1) := by
  rw [PaperAltDomains.altOddTile_base _ (Or.inl rfl)]
  simp [PaperAltBase.paperAltBaseTiles]

/-! ### The omissions of the base sources -/

private theorem Meet.physCentre_H_threes (k : ℕ) :
    physCentre (List.replicate k Digit.three) .H = (1 - 2 * (k : ℤ), 2 * (k : ℤ) + 3) := by
  simp [physCentre, physD, physV, Meet.parents_threes, wordSign, List.count_replicate,
    Construction.texV1Odd, Construction.texV1Even, Construction.texV2]
  constructor <;> ring

private theorem Meet.physCentre_J_nil : physCentre [] .J = (3, 5) := by
  have e := Meet.parents_threes 0
  simp only [List.replicate_zero] at e
  simp [physCentre, physD, physV, wordSign, e, Construction.texV1Odd,
    Construction.texV1Even, Construction.texV2]

private theorem Meet.fracEven_threes (k : ℕ) :
    StandardClause.fracEven (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 3⟩ :=
  (Construction.baseChildren_threes k).1

/-- A site of the even alternate tile of `3^k` off `(3, 2k+3), (3, 2k+4)` and their half-turns
`(-2-2k, 0), (-2-2k, -1)` is not omitted. -/
private theorem omit_H_threes (p : JointFamily.Piece) {r : Option Word} {k : ℕ}
    (hr : r = some (List.replicate k Digit.three)) (c : Site)
    (h1 : c.1 = 3 → c.2 ≠ 2 * k + 3 ∧ c.2 ≠ 2 * k + 4)
    (h2 : c.1 = -2 - 2 * k → c.2 ≠ 0 ∧ c.2 ≠ -1) :
    c ∉ (Leaf.mk p (regSrc r .H)).omit := by
  subst hr
  obtain ⟨x, y⟩ := c
  simp only [Leaf.omit, regSrc, Option.map_some, baseOmit, baseOmitListed, Set.mem_union,
    Set.mem_setOf_eq, Meet.physCentre_H_threes, Meet.fracEven_threes, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub] at h1 h2 ⊢
  omega

/-- The omissions of the odd alternate tile of `3^k` with `k ≥ 1` are empty. -/
private theorem omit_J_threes (p : JointFamily.Piece) {r : Option Word} {k : ℕ} (hk : 1 ≤ k)
    (hr : r = some (List.replicate k Digit.three)) (c : Site) :
    c ∉ (Leaf.mk p (regSrc r .J)).omit := by
  subst hr
  have hne : List.replicate k Digit.three ≠ [] := by
    rcases k with _ | k
    · omega
    · simp
  simp [Leaf.omit, regSrc, baseOmit, baseOmitListed, hne]

/-- A site of the odd alternate tile of the empty word off the five listed sites and their
half-turns about `(3, 5)` is not omitted. -/
private theorem omit_J_nil (p : JointFamily.Piece) {r : Option Word} (hr : r = some [])
    (c : Site) (h : ¬ (c.1 = 3 ∧ (c.2 = 0 ∨ c.2 = 1)) ∧ ¬ (c.1 = 4 ∧ 0 ≤ c.2 ∧ c.2 ≤ 2) ∧
      ¬ (c.1 = 0 ∧ (c.2 = 5 ∨ c.2 = 4)) ∧ ¬ (c.1 = -1 ∧ 3 ≤ c.2 ∧ c.2 ≤ 5)) :
    c ∉ (Leaf.mk p (regSrc r .J)).omit := by
  subst hr
  obtain ⟨x, y⟩ := c
  simp only [Leaf.omit, regSrc, Option.map_some, baseOmit, baseOmitListed, Set.mem_union,
    Set.mem_setOf_eq, Meet.physCentre_J_nil, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    true_and] at h ⊢
  omega

/-- A site of the odd alternate tile of `3^k`: in the shifted `nearStairAltF 3` for `k = 0`, in
the shifted `ladderAltF (2k+2)` for `k ≥ 1`. -/
private theorem mem_altOdd_threes (k : ℕ) (c : Site)
    (h0 : k = 0 → c - (0, -1) ∈ PaperAltBase.nearStairAltF 3)
    (h1 : 1 ≤ k → c - (1, 1) ∈ PaperAltBase.ladderAltF (2 * (k : ℤ) + 2)) :
    c ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles
      (List.replicate k Digit.three) := by
  rcases k with _ | k
  · rw [List.replicate_zero, altOdd_nil, Standard.mem_shift]
    exact h0 rfl
  · rw [altOdd_threes _ (by omega), Standard.mem_shift]
    exact h1 (by omega)

/-- The omissions of the odd alternate tile of `3^k`: none for `k ≥ 1`, the five listed sites and
their half-turns for `k = 0`. -/
private theorem omit_J_threes_any (p : JointFamily.Piece) {r : Option Word} {k : ℕ}
    (hr : r = some (List.replicate k Digit.three)) (c : Site)
    (h : k = 0 → ¬ (c.1 = 3 ∧ (c.2 = 0 ∨ c.2 = 1)) ∧ ¬ (c.1 = 4 ∧ 0 ≤ c.2 ∧ c.2 ≤ 2) ∧
      ¬ (c.1 = 0 ∧ (c.2 = 5 ∨ c.2 = 4)) ∧ ¬ (c.1 = -1 ∧ 3 ≤ c.2 ∧ c.2 ≤ 5)) :
    c ∉ (Leaf.mk p (regSrc r .J)).omit := by
  rcases k with _ | k
  · exact omit_J_nil p (by simpa using hr) c (h rfl)
  · exact omit_J_threes p (by omega) hr c

/-! ### Vector identities -/

/-- The vector identities after one letter at `3^k`: every vector in `k`, both coordinates by
`ring`. -/
local macro "bgeo " h:ident : tactic =>
  `(tactic| (ext <;> simp only [$h:ident, Meet.aoJ, Meet.aoH, Meet.hc, altOff,
    SurgicalAlt.coeffOff, ↓reduceIte, reduceCtorEq, SurgicalAlt.altP0Coeff,
    SurgicalAlt.altQ0Coeff, altShifts, ConnectedAltL.W1Odd_snoc_one,
    ConnectedAltL.W1Odd_snoc_two, Meet.W1Odd_threes, vP1, vP2, vQ1, vQ2,
    parentsAt_append_singleton, Meet.parents_threes, Parents.step, Parents.current,
    Parents.combine, texV1Odd, texV1Even, texV2, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, if_true, if_false] <;> ring))

/-- Membership in a printed base alternate shape, by linear arithmetic. -/
local macro "shape_mem" : tactic =>
  `(tactic| (simp only [PaperAltBase.stairAltF, PaperAltBase.ladderAltF,
    PaperAltBase.nearStairAltF, PaperAltBase.boxF, Standard.mem_shift, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub, Prod.ext_iff]; omega))

/-! ### The odd alternate tile after a base word -/

/-- The leaves of the odd alternate tile without correction meet, when the word before the last
letter is a base word (then `w = 3^k 1`): the base even alternate of `3^k` meets five copies at
sites of its printed shape, off its omitted sites, and the copy of `q_1` at `+` meets the first
copy of `p_1` at the origin of `q_1`. -/
theorem Meet.meet_J_base {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w v : Word} {d : Digit}
    (hw : w = v ++ [d]) (hd : d ≠ Digit.two) (hv : Standard.IsBase v) (hp : Physical w)
    (hb : ¬ Standard.IsBase w) :
    ∀ l ∈ leaves f w .J, ∀ l' ∈ leaves f w .J, Relation.ReflTransGen (LeavesMeet f w .J) l l' := by
  obtain ⟨k, rfl, hd'⟩ := base_shape hw hv hp hb
  obtain rfl : d = .one := by
    rcases hd' with h | ⟨h, -⟩
    · exact h
    · exact absurd h hd
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some w hb
  have h2v : (regsAt w).2 = some (List.replicate k Digit.three) := by
    rw [hw, WeakStepPaper.regsAt_snoc]; rfl
  have hP := Meet.dom_regP hf h1
  have hQ := Meet.dom_regQ hf h2
  have hH := Meet.dom_regH hf h2v
  rw [Meet.altEven_threes] at hH
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  have hL : leaves f w .J = [Meet.jLeaf f w 0, Meet.jLeaf f w 1, Meet.jLeaf f w 2, Meet.jLeaf f w 3,
      Meet.jLeaf f w 4, Meet.jLeaf f w 5, Meet.jLeaf f w 6] := hw ▸ Meet.leaves_J_plain f _ _ hd
  have m : ∀ i, i < 7 → Meet.jLeaf f w i ∈ leaves f w .J := fun i hi => by
    rw [hL]; exact Meet.mem7 (Meet.jLeaf f w) i hi
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have oH := fun p c => omit_H_threes p h2v c
  refine Meet.meet_of_hub (Meet.jLeaf f w 6) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  have e60 := Meet.edge (m 6 (by omega)) (m 0 (by omega))
    (altOff w (1, 1, -1, 0) + (2 * (k : ℤ) + 3, 0))
    (Meet.mem_sites_std (c := (2 * (k : ℤ) + 3, 0)) hH (by shape_mem) (by bgeo hw)
      (oH _ _ (by omega) (by omega)))
    (Meet.mem_sites_std hP (PH _ P1) (by bgeo hw) (oP _ _))
  have e61 := Meet.edge (m 6 (by omega)) (m 1 (by omega))
    (altOff w (1, 1, -1, 0) + (-2 * (k : ℤ), 2 * (k : ℤ) + 2))
    (Meet.mem_sites_std (c := (-2 * (k : ℤ), 2 * (k : ℤ) + 2)) hH (by shape_mem) (by bgeo hw)
      (oH _ _ (by omega) (by omega)))
    (Meet.mem_sites_std hP (PH _ P0) (by bgeo hw) (oP _ _))
  have e62 := Meet.edge (m 6 (by omega)) (m 2 (by omega))
    (altOff w (1, 1, -1, 0) + (1, 1))
    (Meet.mem_sites_std (c := (1, 1)) hH (by shape_mem) (by bgeo hw)
      (oH _ _ (by omega) (by omega)))
    (Meet.mem_sites_std hP P0 (by bgeo hw) (oP _ _))
  have e63 := Meet.edge (m 6 (by omega)) (m 3 (by omega))
    (altOff w (1, 1, -1, 0) + (1, 2 * (k : ℤ) + 4))
    (Meet.mem_sites_std (c := (1, 2 * (k : ℤ) + 4)) hH (by shape_mem) (by bgeo hw)
      (oH _ _ (by omega) (by omega)))
    (Meet.mem_sites_std hP (PH _ PY) (by bgeo hw) (oP _ _))
  have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
    (altOff w (1, 1, -1, 0) + (-2 - 4 * (k : ℤ), 2 * (k : ℤ) + 2))
    (Meet.mem_sites_std (c := (-2 - 4 * (k : ℤ), 2 * (k : ℤ) + 2)) hH (by shape_mem)
      (by bgeo hw) (oH _ _ (by omega) (by omega)))
    (Meet.mem_sites_std hQ QX (by bgeo hw) (oQ _ _))
  have e04 := Meet.edge (m 0 (by omega)) (m 4 (by omega))
    (Meet.aoJ w .q1Plus + (0 : Site))
    (Meet.mem_sites_std hP PX (by bgeo hw) (oP _ _))
    (Meet.mem_sites_std hQ Q0 (by bgeo hw) (oQ _ _))
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e60
  · exact e61
  · exact e62
  · exact e63
  · exact e60.trans e04
  · exact e65
  · exact .refl

/-! ### The even alternate tile after a base word -/

/-- The leaves of the even alternate tile without correction meet, when the word before the last
letter is a base word (then `w = 3^k 1`, or `w = 3^k 2` with `k ≥ 1`): the base odd alternate of
`3^k` meets the copies at sites of its printed shape, off its omitted sites; after the letter `1`
the first copy of `p_1` meets the first copy of `q_1` at the period `X` of `p_1`. -/
theorem Meet.meet_H_base {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w v : Word} {d : Digit}
    (hw : w = v ++ [d]) (hd : d ≠ Digit.three) (hv : Standard.IsBase v) (hp : Physical w)
    (hb : ¬ Standard.IsBase w) :
    ∀ l ∈ leaves f w .H, ∀ l' ∈ leaves f w .H, Relation.ReflTransGen (LeavesMeet f w .H) l l' := by
  obtain ⟨k, rfl, hd'⟩ := base_shape hw hv hp hb
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some w hb
  have h1v : (regsAt w).1 = some (List.replicate k Digit.three) := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    rcases hd' with rfl | ⟨rfl, -⟩ <;> rfl
  have hP := Meet.dom_regP hf h1
  have hQ := Meet.dom_regQ hf h2
  have hJ := Meet.dom_regJ hf h1v
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  have hL : leaves f w .H = [Meet.hLeaf f w d 0, Meet.hLeaf f w d 1, Meet.hLeaf f w d 2,
      Meet.hLeaf f w d 3, Meet.hLeaf f w d 4, Meet.hLeaf f w d 5, Meet.hLeaf f w d 6] :=
    hw ▸ Meet.leaves_H_plain f _ d hd
  have m : ∀ i, i < 7 → Meet.hLeaf f w d i ∈ leaves f w .H := fun i hi => by
    rw [hL]; exact Meet.mem7 (Meet.hLeaf f w d) i hi
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have oJ := fun p c => omit_J_threes_any p h1v c
  refine Meet.meet_of_hub (Meet.hLeaf f w d 6) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hd' with rfl | ⟨rfl, hk⟩
  · -- the last letter `1`
    have e60 := Meet.edge (m 6 (by omega)) (m 0 (by omega))
      (altOff w (0, 1, 1, 0) + (2 * (k : ℤ) + 1, 1))
      (Meet.mem_sites_std (c := (2 * (k : ℤ) + 1, 1)) hJ
        (mem_altOdd_threes k _ (fun hk => by subst hk; shape_mem) (fun _ => by shape_mem))
        (by bgeo hw) (oJ _ _ (fun hk => by subst hk; omega)))
      (Meet.mem_sites_std hQ (QH _ QX) (by bgeo hw) (oQ _ _))
    have e61 := Meet.edge (m 6 (by omega)) (m 1 (by omega))
      (altOff w (0, 1, 1, 0) + (2 * (k : ℤ) + 3, 2 * (k : ℤ) + 5))
      (Meet.mem_sites_std (c := (2 * (k : ℤ) + 3, 2 * (k : ℤ) + 5)) hJ
        (mem_altOdd_threes k _ (fun hk => by subst hk; shape_mem) (fun _ => by shape_mem))
        (by bgeo hw) (oJ _ _ (fun hk => by subst hk; omega)))
      (Meet.mem_sites_std hQ (QH _ QX) (by bgeo hw) (oQ _ _))
    have e62 := Meet.edge (m 6 (by omega)) (m 2 (by omega))
      (altOff w (0, 1, 1, 0) + (0, 0))
      (Meet.mem_sites_std (c := (0, 0)) hJ
        (mem_altOdd_threes k _ (fun hk => by subst hk; shape_mem) (fun _ => by shape_mem))
        (by bgeo hw) (oJ _ _ (fun hk => by subst hk; omega)))
      (Meet.mem_sites_std hQ QX (by bgeo hw) (oQ _ _))
    have e63 := Meet.edge (m 6 (by omega)) (m 3 (by omega))
      (altOff w (0, 1, 1, 0) + (-2 * (k : ℤ), 2 * (k : ℤ) + 3))
      (Meet.mem_sites_std (c := (-2 * (k : ℤ), 2 * (k : ℤ) + 3)) hJ
        (mem_altOdd_threes k _ (fun hk => by subst hk; shape_mem) (fun _ => by shape_mem))
        (by bgeo hw) (oJ _ _ (fun hk => by subst hk; omega)))
      (Meet.mem_sites_std hQ Q1 (by bgeo hw) (oQ _ _))
    have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
      (altOff w (0, 1, 1, 0) + (1, 2 * (k : ℤ) + 5))
      (Meet.mem_sites_std (c := (1, 2 * (k : ℤ) + 5)) hJ
        (mem_altOdd_threes k _ (fun hk => by subst hk; shape_mem) (fun _ => by shape_mem))
        (by bgeo hw) (oJ _ _ (fun hk => by subst hk; omega)))
      (Meet.mem_sites_std hP P0 (by bgeo hw) (oP _ _))
    have e04 := Meet.edge (m 0 (by omega)) (m 4 (by omega))
      (Meet.aoH w .p1Plus + vP1 w)
      (Meet.mem_sites_std hQ Q0 (by bgeo hw) (oQ _ _))
      (Meet.mem_sites_std hP PX (by bgeo hw) (oP _ _))
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e60
    · exact e61
    · exact e62
    · exact e63
    · exact e60.trans e04
    · exact e65
    · exact .refl
  · -- the last letter `2`, after `3^k` with `k ≥ 1`
    have mJ : ∀ c : Site, c - (1, 1) ∈ PaperAltBase.ladderAltF (2 * (k : ℤ) + 2) →
        c ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles
          (List.replicate k Digit.three) := fun c hc =>
      mem_altOdd_threes k c (fun h => by omega) (fun _ => hc)
    have oJ' := fun p c => omit_J_threes p hk h1v c
    have e60 := Meet.edge (m 6 (by omega)) (m 0 (by omega))
      (altOff w (0, 0, 0, 1) + (1, 0))
      (Meet.mem_sites_std (c := (1, 0)) hJ (mJ _ (by shape_mem)) (by bgeo hw) (oJ' _ _))
      (Meet.mem_sites_std hQ QY (by bgeo hw) (oQ _ _))
    have e61 := Meet.edge (m 6 (by omega)) (m 1 (by omega))
      (altOff w (0, 0, 0, 1) + (-2 * (k : ℤ), 2 * (k : ℤ) + 2))
      (Meet.mem_sites_std (c := (-2 * (k : ℤ), 2 * (k : ℤ) + 2)) hJ (mJ _ (by shape_mem))
        (by bgeo hw) (oJ' _ _))
      (Meet.mem_sites_std hQ (QH _ Q0) (by bgeo hw) (oQ _ _))
    have e62 := Meet.edge (m 6 (by omega)) (m 2 (by omega))
      (altOff w (0, 0, 0, 1) + (4 * (k : ℤ) + 3, 3))
      (Meet.mem_sites_std (c := (4 * (k : ℤ) + 3, 3)) hJ (mJ _ (by shape_mem))
        (by bgeo hw) (oJ' _ _))
      (Meet.mem_sites_std hQ Q0 (by bgeo hw) (oQ _ _))
    have e63 := Meet.edge (m 6 (by omega)) (m 3 (by omega))
      (altOff w (0, 0, 0, 1) + (1, 2 * (k : ℤ) + 5))
      (Meet.mem_sites_std (c := (1, 2 * (k : ℤ) + 5)) hJ (mJ _ (by shape_mem))
        (by bgeo hw) (oJ' _ _))
      (Meet.mem_sites_std hQ Q0 (by bgeo hw) (oQ _ _))
    have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
      (altOff w (0, 0, 0, 1) + (2 * (k : ℤ) + 1, 1))
      (Meet.mem_sites_std (c := (2 * (k : ℤ) + 1, 1)) hJ (mJ _ (by shape_mem))
        (by bgeo hw) (oJ' _ _))
      (Meet.mem_sites_std hP (PH _ PX) (by bgeo hw) (oP _ _))
    have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
      (altOff w (0, 0, 0, 1) + (2, 2 * (k : ℤ) + 4))
      (Meet.mem_sites_std (c := (2, 2 * (k : ℤ) + 4)) hJ (mJ _ (by shape_mem))
        (by bgeo hw) (oJ' _ _))
      (Meet.mem_sites_std hP PX (by bgeo hw) (oP _ _))
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e60
    · exact e61
    · exact e62
    · exact e63
    · exact e64
    · exact e65
    · exact .refl

end FLatticePaper.Section9.Ident
