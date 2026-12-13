import FLatticePaper.Section9.IdentMeetCorrCore

/-! # The even L-corrections in explicit form (the proof of Proposition 9.2)

The even L-correction `o^{L,±}` of a word `v = pre 3^k` consists of the stems (copies of the odd
register tile of `pre`), the bridge (a copy of its even register tile) and the heads (copies of
the odd alternate tile of the odd register of `pre`). Inside an L-correction placed in a tile,
the stems and the bridge are joined to the first stem and the heads to the first head. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-- The prefix of `v` before its trailing `3`s. -/
abbrev Meet.ePre (v : Word) : Word := stripTrailing Digit.three v

/-- The number of trailing `3`s of `v`. -/
abbrev Meet.eK (v : Word) : ℕ := trailingCount Digit.three v

/-- The prefix ends in `2`. -/
abbrev Meet.eS2 (v : Word) : Bool := decide ((Meet.ePre v).getLast? = some Digit.two)

/-- The prefix is a nonempty power of `2`. -/
abbrev Meet.eDouble (v : Word) : Bool :=
  !(Meet.ePre v).isEmpty && (Meet.ePre v).all (fun d => decide (d = Digit.two))

/-- The coefficients `K_1, ..., K_4` of the even L-correction at `v`. -/
abbrev Meet.eKC (v : Word) (plus : Bool) :
    SurgicalAlt.AltCoeff × SurgicalAlt.AltCoeff × SurgicalAlt.AltCoeff × SurgicalAlt.AltCoeff :=
  evenKCoeff (W1Odd v) plus (Meet.eS2 v)

/-- The stem odometer of the even L-correction at `v`: the odd register of the prefix. -/
private abbrev Meet.eStem (f : Word → JSlice) (v : Word) : PartialOdometer :=
  regOdo Meet.pS (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (regsAt (Meet.ePre v)).1
    true

/-- The bridge odometer: the even register of the prefix. -/
private abbrev eBridge (f : Word → JSlice) (v : Word) : PartialOdometer :=
  regOdo Meet.pS (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (regsAt (Meet.ePre v)).2
    false

/-- The head odometer: the odd alternate of the odd register of the prefix. -/
abbrev Meet.eHead (f : Word → JSlice) (v : Word) : PartialOdometer :=
  regOdo Meet.pS (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven)
      (regsAt (Meet.ePre v)).1
    true

/-- The coefficient of the bridge. -/
abbrev Meet.eCB (v : Word) (plus : Bool) : SurgicalAlt.AltCoeff :=
  ((Meet.eK v : ℕ) : ℤ) • (Meet.eKC v plus).1 + (Meet.eKC v plus).2.1

/-- The coefficient of the head `i` (counted from `0`). -/
abbrev Meet.eHC (v : Word) (plus : Bool) (i : ℕ) : SurgicalAlt.AltCoeff :=
  Meet.eCB v plus + (Meet.eKC v plus).2.2.1 + ((i : ℤ) + 1) • (Meet.eKC v plus).2.2.2

/-- The stem `j` of the even L-correction. -/
def Meet.eStemL (f : Word → JSlice) (v : Word) (plus : Bool) (j : ℕ) : Leaf :=
  Leaf.mk (stdPiece (Meet.eStem f v)
      (evenLInitOff v plus + altOff (Meet.ePre v) ((j : ℤ) • (Meet.eKC v plus).1))
      (evenLInitAff v plus + altAff (Meet.ePre v) ((j : ℤ) • (Meet.eKC v plus).1)))
    (regSrc (regsAt (Meet.ePre v)).1 .P)

/-- The bridge of the even L-correction. -/
def Meet.eBridgeL (f : Word → JSlice) (v : Word) (plus : Bool) : Leaf :=
  Leaf.mk (stdPiece (eBridge f v) (evenLInitOff v plus + altOff (Meet.ePre v) (Meet.eCB v plus))
      (evenLInitAff v plus + altAff (Meet.ePre v) (Meet.eCB v plus)))
    (regSrc (regsAt (Meet.ePre v)).2 .Q)

/-- The head `i` of the even L-correction, when the prefix is not a power of `2`. -/
def Meet.eHeadL (f : Word → JSlice) (v : Word) (plus : Bool) (i : ℕ) : Leaf :=
  Leaf.mk
      (stdPiece (Meet.eHead f v) (evenLInitOff v plus + altOff (Meet.ePre v) (Meet.eHC v plus i))
      (evenLInitAff v plus + altAff (Meet.ePre v) (Meet.eHC v plus i)))
    (regSrc (regsAt (Meet.ePre v)).1 .J)

/-- The leaves of the even L-correction of the family at `v` in explicit form: the stems, the
bridge and the heads. -/
def Meet.evenLList (f : Word → JSlice) (v : Word) (plus elong : Bool) : List Leaf :=
  (List.range (Meet.eK v + 1)).map (Meet.eStemL f v plus) ++ [Meet.eBridgeL f v plus] ++
    (List.range (Meet.nh (Meet.eK v) elong)).map (Meet.eHeadL f v plus)

/-- When the prefix is not a power of `2`, the even L-correction consists of the stems, the
bridge and the heads. -/
theorem Meet.evenLLeaves_eq (f : Word → JSlice) (v : Word) (plus elong : Bool)
    (hd : Meet.eDouble v = false) :
    evenLLeaves f v plus elong = Meet.evenLList f v plus elong := by
  simp only [Meet.eDouble, Meet.ePre] at hd
  simp only [evenLLeaves, evenLPieces, evenLSrcs, Meet.evenLList, hd, Bool.false_and,
    Bool.false_eq_true, if_false, List.append_nil]
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp), Meet.zipWith_range_rep,
    Meet.zipWith_range_rep]
  rfl

/-- Membership in the explicit leaves of an even L-correction. -/
theorem Meet.mem_evenLList {f : Word → JSlice} {v : Word} {plus elong : Bool} {l : Leaf} :
    l ∈ Meet.evenLList f v plus elong ↔ (∃ j ≤ Meet.eK v, l = Meet.eStemL f v plus j) ∨
      l = Meet.eBridgeL f v plus ∨ ∃ i < Meet.nh (Meet.eK v) elong, l = Meet.eHeadL f v plus i := by
  simp only [Meet.evenLList, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · rintro ((⟨j, hj, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, by omega, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨i, hi, rfl⟩

theorem Meet.eStem_dom {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.ePre v)).1 = some u) :
    (Meet.eStem f v).dom = Standard.oddTile u := by
  simp only [Meet.eStem, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inl h))]
  exact Meet.dom_tOdd hf u

theorem Meet.eBridge_dom {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.ePre v)).2 = some u) :
    (eBridge f v).dom = Standard.evenTile u := by
  simp only [eBridge, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inr h))]
  exact Meet.dom_tEven hf u

theorem Meet.eHead_dom {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.ePre v)).1 = some u) :
    (Meet.eHead f v).dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u := by
  simp only [Meet.eHead, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inl h))]
  exact Meet.dom_aOdd hf u

theorem Meet.eHead_one {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.ePre v)).1 = some u) : ((1, 0) : Site) ∈
        (Meet.eHead f v).dom := by
  simp only [Meet.eHead, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inl h))]
  exact Meet.first_aOdd hf u (by simp [tileShape])

theorem Meet.eStem_site {f : Word → JSlice} {v : Word} {plus : Bool} {j : ℕ} {s sa x c : Site}
    {T : Finset Site} (hd : (Meet.eStem f v).dom = T) (hc : c ∈ T)
    (hx : x = s + (evenLInitOff v plus + altOff (Meet.ePre v) ((j : ℤ) • (Meet.eKC v plus).1)) +
        c) :
    x ∈ (Meet.cmp s sa (Meet.eStemL f v plus j)).sites :=
  Meet.mem_sites_comp (hd ▸ hc) hx (by simp [Meet.eStemL, stdPiece])
    (Meet.omit_std _ _ _ (Or.inl rfl) c)

theorem Meet.eBridge_site {f : Word → JSlice} {v : Word} {plus : Bool} {s sa x c : Site}
    {T : Finset Site} (hd : (eBridge f v).dom = T) (hc : c ∈ T)
    (hx : x = s + (evenLInitOff v plus + altOff (Meet.ePre v) (Meet.eCB v plus)) + c) :
    x ∈ (Meet.cmp s sa (Meet.eBridgeL f v plus)).sites :=
  Meet.mem_sites_comp (hd ▸ hc) hx (by simp [Meet.eBridgeL, stdPiece])
    (Meet.omit_std _ _ _ (Or.inr rfl) c)

theorem Meet.eHead_site {f : Word → JSlice} {v u : Word} {plus : Bool} {i : ℕ} {s sa x c : Site}
    (h : (regsAt (Meet.ePre v)).1 = some u)
    (hc : c ∈ (Meet.eHead f v).dom) (hom : c ∉ baseOmit u .J)
    (hx : x = s + (evenLInitOff v plus + altOff (Meet.ePre v) (Meet.eHC v plus i)) + c) :
    x ∈ (Meet.cmp s sa (Meet.eHeadL f v plus i)).sites :=
  Meet.mem_sites_comp hc hx (by simp [Meet.eHeadL, stdPiece])
    (by simpa [Leaf.omit, Meet.eHeadL, regSrc, h] using hom)

/-- The vector identities inside an even L-correction. -/
local macro "eblk " hW:ident hs:ident : tactic =>
  `(tactic| (simp only [Meet.eCB, Meet.eHC, Meet.eKC, $hW:ident, $hs:ident]; ext <;>
    simp only [altOff, SurgicalAlt.coeffOff, evenKCoeff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
      Bool.false_eq_true, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero,
      mul_one, zero_add, add_zero] <;> ring1))

/-- Inside an even L-correction placed in a tile, the stems and the bridge are joined to the
first stem and the heads to the first head; the first head is joined to the first stem for the
sign `-` unless `W_1` is even and the prefix ends in `2`, and for the sign `+` in that case. -/
theorem Meet.evenL_block {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} {t : TileType} {v : Word} (plus elong : Bool) (s sa : Site) {u1 u2 : Word}
    (h1 : (regsAt (Meet.ePre v)).1 = some u1) (h2 : (regsAt (Meet.ePre v)).2 = some u2)
    (hB : texV2 (fracOdd u1) + (1, 0) ∈
      SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u1)
    (hO1 : ((1, 0) : Site) ∉ baseOmit u1 .J) (hOB : texV2 (fracOdd u1) + (1, 0) ∉ baseOmit u1 .J)
    (hmem : ∀ l ∈ Meet.evenLList f v plus elong, Meet.cmp s sa l ∈ leaves f w t) :
    (∀ j ≤ Meet.eK v, Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.eStemL f v plus 0)) (Meet.cmp s sa (Meet.eStemL f v plus j))) ∧
      Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.eStemL f v plus 0)) (Meet.cmp s sa (Meet.eBridgeL f v plus)) ∧
      (∀ i < Meet.nh (Meet.eK v) elong, Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.eHeadL f v plus 0)) (Meet.cmp s sa (Meet.eHeadL f v plus i))) ∧
      (plus = false → (W1Odd v = true ∨ Meet.eS2 v = false) → Relation.ReflTransGen
        (LeavesMeet f w t) (Meet.cmp s sa (Meet.eStemL f v plus 0))
        (Meet.cmp s sa (Meet.eHeadL f v plus 0))) ∧
      (plus = true → W1Odd v = false → Meet.eS2 v = true → Relation.ReflTransGen
        (LeavesMeet f w t) (Meet.cmp s sa (Meet.eStemL f v plus 0))
        (Meet.cmp s sa (Meet.eHeadL f v plus 0))) := by
  have dS := Meet.eStem_dom hf h1
  have dB := Meet.eBridge_dom hf h2
  have dH := Meet.eHead_dom hf h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  have H1 := Meet.eHead_one hf h1
  have HB : vP2 (Meet.ePre v) + (1, 0) ∈ (Meet.eHead f v).dom := by rw [dH, ← pb]; exact hB
  rw [pb] at hOB
  have mS : ∀ j ≤ Meet.eK v, Meet.cmp s sa (Meet.eStemL f v plus j) ∈ leaves f w t :=
    fun j hj => hmem _ (Meet.mem_evenLList.2 (Or.inl ⟨j, hj, rfl⟩))
  have mB : Meet.cmp s sa (Meet.eBridgeL f v plus) ∈ leaves f w t :=
    hmem _ (Meet.mem_evenLList.2 (Or.inr (Or.inl rfl)))
  have mH : ∀ i < Meet.nh (Meet.eK v) elong, Meet.cmp s sa (Meet.eHeadL f v plus i) ∈
      leaves f w t :=
    fun i hi => hmem _ (Meet.mem_evenLList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have hk : 0 < Meet.nh (Meet.eK v) elong := by cases elong <;> simp [Meet.nh] <;> omega
  -- the stems
  have es : ∀ j < Meet.eK v, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.eStemL f v plus j)) (Meet.cmp s sa (Meet.eStemL f v plus (j + 1))) := by
    intro j hj
    cases plus <;> cases hW : W1Odd v <;> cases hs : Meet.eS2 v
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS PX rfl) (Meet.eStem_site dS P0 (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS PX rfl) (Meet.eStem_site dS P0 (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS P0 rfl) (Meet.eStem_site dS PX (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS P0 rfl) (Meet.eStem_site dS PX (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS P0 rfl) (Meet.eStem_site dS PX (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS P0 rfl) (Meet.eStem_site dS PX (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS PX rfl) (Meet.eStem_site dS P0 (by eblk hW hs))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.eStem_site dS PX rfl) (Meet.eStem_site dS P0 (by eblk hW hs))
  have hs : ∀ j ≤ Meet.eK v, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.eStemL f v plus 0)) (Meet.cmp s sa (Meet.eStemL f v plus j)) := by
    intro j hj
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (by omega)).trans (es j (by omega))
  -- the last stem and the bridge
  have eb : Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.eStemL f v plus (Meet.eK v)))
          (Meet.cmp s sa (Meet.eBridgeL f v plus)) := by
    cases plus <;> cases hW : W1Odd v <;> cases hs : Meet.eS2 v
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS (PH _ P0) rfl)
        (Meet.eBridge_site dB (QH _ QX) (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS (PH _ P0) rfl)
        (Meet.eBridge_site dB (QH _ QX) (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS (PH _ PX) rfl)
        (Meet.eBridge_site dB (QH _ Q0) (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS (PH _ PX) rfl)
        (Meet.eBridge_site dB (QH _ Q0) (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS P0 rfl)
        (Meet.eBridge_site dB QX (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS P0 rfl)
        (Meet.eBridge_site dB QX (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS PX rfl)
        (Meet.eBridge_site dB Q0 (by eblk hW hs))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.eStem_site dS PX rfl)
        (Meet.eBridge_site dB Q0 (by eblk hW hs))
  -- the heads
  have eh : ∀ i, i + 1 < Meet.nh (Meet.eK v) elong → Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.eHeadL f v plus i)) (Meet.cmp s sa (Meet.eHeadL f v plus (i + 1))) := by
    intro i hi
    cases plus <;> cases hW : W1Odd v <;> cases hs : Meet.eS2 v
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 H1 hO1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 H1 hO1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 H1 hO1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 H1 hO1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 HB hOB rfl)
        (Meet.eHead_site h1 H1 hO1 (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 HB hOB rfl)
        (Meet.eHead_site h1 H1 hO1 (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 HB hOB rfl)
        (Meet.eHead_site h1 H1 hO1 (by eblk hW hs))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.eHead_site h1 HB hOB rfl)
        (Meet.eHead_site h1 H1 hO1 (by eblk hW hs))
  have hh : ∀ i < Meet.nh (Meet.eK v) elong, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.eHeadL f v plus 0)) (Meet.cmp s sa (Meet.eHeadL f v plus i)) := by
    intro i hi
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).trans (eh i hi)
  have sb := (hs _ le_rfl).trans eb
  refine ⟨hs, sb, hh, fun hp ho => ?_, fun hp hW hs2 => ?_⟩
  · subst hp
    cases hW : W1Odd v <;> cases hs2 : Meet.eS2 v
    · refine sb.trans ?_
      exact Meet.edge mB (mH 0 hk) _ (Meet.eBridge_site dB Q1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs2))
    · simp [hW, hs2] at ho
    · refine sb.trans ?_
      exact Meet.edge mB (mH 0 hk) _ (Meet.eBridge_site dB Q1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs2))
    · refine (hs _ le_rfl).trans ?_
      exact Meet.edge (mS _ le_rfl) (mH 0 hk) _ (Meet.eStem_site dS P1 rfl)
        (Meet.eHead_site h1 HB hOB (by eblk hW hs2))
  · subst hp
    refine sb.trans ?_
    exact Meet.edge mB (mH 0 hk) _ (Meet.eBridge_site dB QY rfl)
      (Meet.eHead_site h1 H1 hO1 (by eblk hW hs2))

/-! ### The centre of the odd alternate heads -/

/-- The centre `D̂` of an odd alternate tile in the vectors `p_1, p_2, q_1, q_2` of the word
after its odd register, by the last letter (`2` or not) and the parity of `W_1`. -/
def Meet.oddDform (s2 o : Bool) (p1 p2 q1 q2 : Site) : Site :=
  match s2, o with
  | true, true => p1 + (2 : ℤ) • p2 - (2 : ℤ) • q1 - q2 + (1, -1)
  | true, false => p1 + (2 : ℤ) • p2 - q2 + (1, -1)
  | false, true => p1 + q2 + (1, -1)
  | false, false => (2 : ℤ) • q1 - p1 + q2 + (1, -1)

/-- The centre `D̂` of the odd alternate tile of the odd register `u` of `x`, in the vectors of
`x`. -/
theorem Meet.altD_odd {x u : Word} (h : (regsAt x).1 = some u)
    (hx : x.getLast? ≠ some Digit.three) :
    altD u true = Meet.oddDform (decide (x.getLast? = some Digit.two)) (W1Odd x) (vP1 x) (vP2 x)
      (vQ1 x) (vQ2 x) := by
  obtain ⟨d, hd, rfl⟩ := Meet.snoc_of_reg1 h hx
  cases d with
  | three => exact absurd rfl hd
  | one =>
    cases hW : W1Odd u <;> ext <;>
      simp [altD, Meet.oddDform, hW, ConnectedAltL.W1Odd_snoc_one, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine] <;> ring
  | two =>
    cases hW : W1Odd u <;> ext <;>
      simp [altD, Meet.oddDform, hW, ConnectedAltL.W1Odd_snoc_two, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine] <;> ring

/-- The half-turn of a point of a head of an even L-correction. -/
theorem Meet.eHead_turn {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.ePre v)).1 = some u) {z : Site}
        (hz : z ∈ (Meet.eHead f v).dom) :
    altD u true - z ∈ (Meet.eHead f v).dom := by
  simp only [Meet.eHead, h, regOdo] at hz ⊢
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inl h))] at hz ⊢
  obtain ⟨-, -, -, -, ⟨α, β, -, hH⟩, -⟩ := (hf u).2.2.1
  exact (hH z hz).1

end FLatticePaper.Section9.Ident
