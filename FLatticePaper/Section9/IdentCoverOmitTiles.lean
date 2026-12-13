import FLatticePaper.Section9.IdentCoverOmitEven

/-! # The omitted sites in the tiles of types `Q`, `J` and `P` (the proof of Proposition 9.2)

The leaves of a tile decomposition with omitted sites are the heads of the L-corrected copies and
the alternate parent `T̂(q_1)` of `J` at `3^a 1`, whose omitted sites are sites of the second
and third copies of the odd register.
-/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-! ### Reading the leaves of a decomposition -/

theorem Cover.mem_expand : ∀ {ps : List JointFamily.Piece} {ss : List Slot} {l : Leaf},
    l ∈ expand ps ss → ∃ (i : ℕ) (p : JointFamily.Piece) (s : Slot), ps[i]? = some p ∧
      ss[i]? = some s ∧ ((∃ src, s = .plain src ∧ l = ⟨p, src⟩) ∨
        (∃ ls, s = .corr ls ∧ ∃ l₀ ∈ ls, l = Cover.cmpLeaf p.off p.aff l₀))
  | [], _, _, h => by simp [expand] at h
  | _ :: _, [], _, h => by simp [expand] at h
  | p :: ps, s :: ss, l, h => by
    have e : expand (p :: ps) (s :: ss) =
        (match s with
          | .plain src => [Leaf.mk p src]
          | .corr ls => ls.map fun l => Leaf.mk (composePiece p.off p.aff l.piece) l.src) ++
          expand ps ss := by cases s <;> rfl
    rw [e, List.mem_append] at h
    rcases h with h | h
    · refine ⟨0, p, s, rfl, rfl, ?_⟩
      cases s with
      | plain src => exact Or.inl ⟨src, rfl, by simpa using h⟩
      | corr ls =>
        simp only [List.mem_map] at h
        obtain ⟨l₀, hl₀, rfl⟩ := h
        exact Or.inr ⟨ls, rfl, l₀, hl₀, rfl⟩
    · obtain ⟨i, q, t, hq, ht, hc⟩ := Cover.mem_expand h
      exact ⟨i + 1, q, t, by simpa using hq, by simpa using ht, hc⟩

private theorem expand_plain : ∀ {ps : List JointFamily.Piece} {ss : List Slot} {i : ℕ}
    {p : JointFamily.Piece} {src : Option (Word × TileType)}, ps[i]? = some p →
      ss[i]? = some (.plain src) → Leaf.mk p src ∈ expand ps ss
  | [], _, _, _, _, hp, _ => by simp at hp
  | _ :: _, [], _, _, _, _, hs => by simp at hs
  | q :: ps, s :: ss, 0, p, src, hp, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hs
    subst hp hs
    exact List.mem_append_left _ (List.mem_singleton_self _)
  | q :: ps, s :: ss, i + 1, p, src, hp, hs => by
    simp only [List.getElem?_cons_succ] at hp hs
    have e : expand (q :: ps) (s :: ss) =
        (match s with
          | .plain src => [Leaf.mk q src]
          | .corr ls => ls.map fun l => Leaf.mk (composePiece q.off q.aff l.piece) l.src) ++
          expand ps ss := by cases s <;> rfl
    rw [e]
    exact List.mem_append_right _ (expand_plain hp hs)

private theorem expand_corr : ∀ {ps : List JointFamily.Piece} {ss : List Slot} {i : ℕ}
    {p : JointFamily.Piece} {ls : List Leaf} {l : Leaf}, ps[i]? = some p →
      ss[i]? = some (.corr ls) → l ∈ ls → Cover.cmpLeaf p.off p.aff l ∈ expand ps ss
  | [], _, _, _, _, _, hp, _, _ => by simp at hp
  | _ :: _, [], _, _, _, _, _, hs, _ => by simp at hs
  | q :: ps, s :: ss, 0, p, ls, l, hp, hs, hl => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hs
    subst hp hs
    exact List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  | q :: ps, s :: ss, i + 1, p, ls, l, hp, hs, hl => by
    simp only [List.getElem?_cons_succ] at hp hs
    have e : expand (q :: ps) (s :: ss) =
        (match s with
          | .plain src => [Leaf.mk q src]
          | .corr ls => ls.map fun l => Leaf.mk (composePiece q.off q.aff l.piece) l.src) ++
          expand ps ss := by cases s <;> rfl
    rw [e]
    exact List.mem_append_right _ (expand_corr hp hs hl)

theorem Cover.expand_corr' {ps : List JointFamily.Piece} {ss : List Slot} {i : ℕ}
    {ls : List Leaf} {l : Leaf} (hi : i < ps.length) (hs : ss[i]? = some (.corr ls))
    (hl : l ∈ ls) : Cover.cmpLeaf ps[i].off ps[i].aff l ∈ expand ps ss :=
  expand_corr (List.getElem?_eq_getElem hi) hs hl

theorem Cover.expand_plain' {ps : List JointFamily.Piece} {ss : List Slot} {i : ℕ}
    {src : Option (Word × TileType)} (hi : i < ps.length) (hs : ss[i]? = some (.plain src)) :
    Leaf.mk ps[i] src ∈ expand ps ss :=
  expand_plain (List.getElem?_eq_getElem hi) hs

private theorem src_mem_zipWith : ∀ {ps : List JointFamily.Piece}
    {ss : List (Option (Word × TileType))} {l : Leaf}, l ∈ List.zipWith Leaf.mk ps ss →
      l.src ∈ ss
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, s :: ss, l, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (src_mem_zipWith h)

theorem Cover.omit_P {p : JointFamily.Piece} {u : Option Word} :
    (Leaf.mk p (regSrc u .P)).omit = ∅ := by
  cases u <;> simp [Leaf.omit, regSrc, baseOmit, baseOmitListed]

theorem Cover.omit_Q {p : JointFamily.Piece} {u : Option Word} :
    (Leaf.mk p (regSrc u .Q)).omit = ∅ := by
  cases u <;> simp [Leaf.omit, regSrc, baseOmit, baseOmitListed]

private theorem isBase_of_omit_H {u : Word} {z : Site} (h : z ∈ baseOmit u .H) :
    Standard.IsBase u := by
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq] at h
  rcases h with h | h
  · exact h.1
  · exact h.1

theorem Cover.nil_of_omit_J {u : Word} {z : Site} (h : z ∈ baseOmit u .J) : u = [] := by
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq] at h
  rcases h with h | h
  · exact h.1
  · exact h.1

/-! ### The shape of the words with omissions -/

private theorem getLast_strip (d : Digit) (w : Word) : (stripTrailing d w).getLast? ≠ some d := by
  induction w using List.reverseRecOn with
  | nil => simp [stripTrailing, trailingCount]
  | append_singleton u e ih =>
    rw [JointRot.stripTrailing_snoc]
    split_ifs with h
    · exact ih
    · simpa using h

private theorem threes_of_base {u r : Word} (hu : Standard.IsBase u) (hp : Physical (u ++ r)) :
    u = List.replicate u.length Digit.three := by
  rcases hu with rfl | hu | hu
  · rfl
  · exact List.eq_replicate_iff.2 ⟨rfl, hu⟩
  · rcases u with _ | ⟨d, u⟩
    · rfl
    · have hd := hu d List.mem_cons_self
      subst hd
      rcases hp with hp | hp | hp <;> simp at hp

theorem Cover.one_of_physical {d : Digit} {r : Word} (hd : d = Digit.one ∨ d = Digit.two)
    (hp : Physical ([d] ++ r)) : d = Digit.one := by
  rcases hd with rfl | rfl
  · rfl
  · rcases hp with hp | hp | hp <;> simp at hp

/-- The prefix of a physical word `v 2` whose odd L-heads have omitted sites is `3^a 1` or
`3^(a+1)`. -/
private theorem oddPrefix {v u : Word} (hph : Physical (v ++ [Digit.two]))
    (hu : (regsAt (stripTrailing Digit.two v)).2 = some u) (hb : Standard.IsBase u) :
    ∃ a one, stripTrailing Digit.two v = Cover.preO a one := by
  obtain ⟨d, m, hd, he⟩ := SwapRegsShape.regsAt_snd_shape _ u hu
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    apply getLast_strip Digit.two v
    rw [he, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
  subst hm
  simp only [List.replicate_zero, List.append_nil] at he
  have h0 := JointRot.strip_append_replicate Digit.two v
  rw [he] at h0
  generalize trailingCount Digit.two v = k at h0
  rw [← h0, List.append_assoc, List.append_assoc] at hph
  have hu3 := threes_of_base hb hph
  rcases hd with rfl | rfl
  · exact ⟨u.length, true, by rw [he, hu3]; simp⟩
  · exact ⟨u.length, false, by rw [he, hu3]; simp⟩

/-- The prefix of a physical word `v 3` whose even L-heads have omitted sites is `1`. -/
private theorem evenPrefix {v : Word} (hph : Physical (v ++ [Digit.three]))
    (hu : (regsAt (stripTrailing Digit.three v)).1 = some []) :
    stripTrailing Digit.three v = [Digit.one] := by
  obtain ⟨d, m, hd, he⟩ := SwapRegsShape.regsAt_fst_shape _ [] hu
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    apply getLast_strip Digit.three v
    rw [he, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
  subst hm
  simp only [List.replicate_zero, List.append_nil, List.nil_append] at he
  have h0 := JointRot.strip_append_replicate Digit.three v
  rw [he] at h0
  generalize trailingCount Digit.three v = k at h0
  rw [← h0, List.append_assoc] at hph
  rw [he, Cover.one_of_physical hd hph]

private theorem omit_eq {l : Leaf} {u : Option Word} {t : TileType} (h : l.src = regSrc u t) :
    l.omit = match u with
      | some u => baseOmit u t
      | none => ∅ := by
  cases u <;> simp [Leaf.omit, h, regSrc]

/-- The odd column at any physical word `v 2`. -/
private theorem oddColumnW {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v : Word} (hph : Physical (v ++ [Digit.two])) {long : Bool} {A : Bool → Site}
    {InT : Leaf → Prop} (hIn : ∀ σ : Bool, ∀ l ∈ oddLLeaves f v σ long,
      InT (Cover.cmpLeaf (CorrectedHeadColumn.oddOff v σ long) (A σ) l))
    (σ : Bool) (l : Leaf) (hl : l ∈ oddLLeaves f v σ long) (x : Site)
    (hx : x - CorrectedHeadColumn.oddOff v σ long - l.piece.off ∈ l.omit) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  have hs : l.src ∈ oddLSrcs v long := by
    unfold oddLLeaves at hl
    exact src_mem_zipWith hl
  simp only [oddLSrcs, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
  rcases hs with (⟨-, hs⟩ | hs) | ⟨-, hs⟩
  · rw [omit_eq hs] at hx
    split at hx <;> simp [baseOmit, baseOmitListed] at hx
  · rw [omit_eq hs] at hx
    split at hx <;> simp [baseOmit, baseOmitListed] at hx
  · rcases hu : (regsAt (stripTrailing Digit.two v)).2 with _ | u
    · rw [hu] at hs
      simp [Leaf.omit, hs, regSrc] at hx
    · rw [hu] at hs
      have hx' := hx
      simp only [Leaf.omit, hs, regSrc, Option.map_some] at hx'
      obtain ⟨a, one, hst⟩ := oddPrefix hph hu (isBase_of_omit_H hx')
      exact Cover.oddColumn hf hst hIn σ l hl x hx

/-- The even column at any physical word `v 3`. -/
theorem Cover.evenColumnW {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v : Word} (hph : Physical (v ++ [Digit.three])) {long : Bool} {A : Bool → Site}
    {InT : Leaf → Prop} (hIn : ∀ σ : Bool, ∀ l ∈ evenLLeaves f v σ long,
      InT (Cover.cmpLeaf (CorrectedHeadColumn.evenOff v σ long) (A σ) l))
    (σ : Bool) (l : Leaf) (hl : l ∈ evenLLeaves f v σ long) (x : Site)
    (hx : x - CorrectedHeadColumn.evenOff v σ long - l.piece.off ∈ l.omit) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  have hs : l.src ∈ evenLSrcs v σ long := by
    unfold evenLLeaves at hl
    exact src_mem_zipWith hl
  simp only [evenLSrcs, List.mem_append, List.mem_replicate] at hs
  have hJ : ∃ u, l.src = some (u, .J) ∧ (regsAt (stripTrailing Digit.three v)).1 = some u := by
    rcases hs with ((⟨-, hs⟩ | hs) | hs) | ⟨-, hs⟩
    · rw [omit_eq hs] at hx
      split at hx <;> simp [baseOmit, baseOmitListed] at hx
    · split at hs
      · simp at hs
      · simp only [List.mem_singleton] at hs
        rw [omit_eq hs] at hx
        split at hx <;> simp [baseOmit, baseOmitListed] at hx
    · split at hs
      · simp only [List.mem_singleton] at hs
        simp [Leaf.omit, hs] at hx
      · simp at hs
    · rcases hu : (regsAt (stripTrailing Digit.three v)).1 with _ | u
      · rw [hu] at hs
        simp [Leaf.omit, hs, regSrc] at hx
      · rw [hu] at hs
        exact ⟨u, hs, rfl⟩
  obtain ⟨u, hs, hu⟩ := hJ
  have hx' := hx
  simp only [Leaf.omit, hs] at hx'
  have hu0 := Cover.nil_of_omit_J hx'
  subst hu0
  exact Cover.evenColumn hf (evenPrefix hph hu) hIn σ l hl x hx

/-! ### The tiles -/

private theorem plain_ite {c : Prop} [Decidable c] {L : List Leaf}
    {src s0 : Option (Word × TileType)}
    (h : (if c then Slot.corr L else Slot.plain s0) = Slot.plain src) : src = s0 := by
  split at h <;> simp_all

private theorem corr_ite {c : Prop} [Decidable c] {L ls : List Leaf} {s0 : Option (Word × TileType)}
    (h : (if c then Slot.corr L else Slot.plain s0) = Slot.corr ls) : c ∧ ls = L := by
  split at h <;> simp_all

private theorem physical_prefix {v : Word} {d : Digit} (h : Physical (v ++ [d])) (hv : v ≠ []) :
    Physical v := by
  rcases v with _ | ⟨e, v⟩
  · exact absurd rfl hv
  · rcases h with h | h | h
    · simp at h
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa using h))

private theorem leaves_Q_two (f : Word → JSlice) (v : Word) :
    leaves f (v ++ [Digit.two]) .Q =
      expand (tileEvenPieces JointFamilyPaper.paperJointData.S
          (fun u => (below f (v ++ [Digit.two]) u).tOdd)
          (fun u => (below f (v ++ [Digit.two]) u).tEven)
          (fun u => (below f (v ++ [Digit.two]) u).lOdd) (v ++ [Digit.two]))
        [.plain (regSrc (regsAt (v ++ [Digit.two])).1 .P),
          .corr (oddLLeaves f v false false), .corr (oddLLeaves f v true false),
          .plain (regSrc (regsAt (v ++ [Digit.two])).1 .P),
          .plain (regSrc (regsAt (v ++ [Digit.two])).2 .Q),
          .plain (regSrc (regsAt (v ++ [Digit.two])).2 .Q)] := by
  simp [leaves]

theorem Cover.coverQ {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hph : Physical w) {l : Leaf} (hl : l ∈ leaves f w .Q) {x : Site}
    (hx : x - l.piece.off ∈ l.omit) : ∃ l' ∈ leaves f w .Q, x ∈ l'.sites := by
  by_cases hc : w.getLast? = some Digit.two
  · obtain ⟨v, rfl⟩ : ∃ v, w = v ++ [Digit.two] :=
      ⟨w.dropLast, (List.dropLast_append_getLast? _ hc).symm⟩
    rw [leaves_Q_two] at hl ⊢
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · exfalso
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs <;> subst hs <;>
        simp [Cover.omit_P, Cover.omit_Q] at hx
    · rw [Cover.omit_cmpLeaf] at hx
      have hIn : ∀ σ : Bool, ∀ l ∈ oddLLeaves f v σ false,
          (fun l' => l' ∈ expand (tileEvenPieces JointFamilyPaper.paperJointData.S
            (fun u => (below f (v ++ [Digit.two]) u).tOdd)
            (fun u => (below f (v ++ [Digit.two]) u).tEven)
            (fun u => (below f (v ++ [Digit.two]) u).lOdd) (v ++ [Digit.two]))
          [.plain (regSrc (regsAt (v ++ [Digit.two])).1 .P),
            .corr (oddLLeaves f v false false), .corr (oddLLeaves f v true false),
            .plain (regSrc (regsAt (v ++ [Digit.two])).1 .P),
            .plain (regSrc (regsAt (v ++ [Digit.two])).2 .Q),
            .plain (regSrc (regsAt (v ++ [Digit.two])).2 .Q)])
          (Cover.cmpLeaf (CorrectedHeadColumn.oddOff v σ false)
            ((if σ then q0Aff (v ++ [Digit.two]) .p1DMinus
              else q0Aff (v ++ [Digit.two]) .p1DPlus + aP2 (v ++ [Digit.two]))) l) := by
        intro σ l hl
        cases σ
        · exact Cover.expand_corr' (i := 1) (by simp [tileEvenPieces]) (by rfl) hl
        · exact Cover.expand_corr' (i := 2) (by simp [tileEvenPieces]) (by rfl) hl
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs
      · subst hs
        simp only [tileEvenPieces, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hp
        subst hp
        obtain ⟨l', hl', hx'⟩ := oddColumnW hf hph hIn false l₀ hl₀ x hx
        exact ⟨l', hl', hx'⟩
      · subst hs
        simp only [tileEvenPieces, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hp
        subst hp
        obtain ⟨l', hl', hx'⟩ := oddColumnW hf hph hIn true l₀ hl₀ x hx
        exact ⟨l', hl', hx'⟩
  · exfalso
    simp only [leaves] at hl
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    have hc' : decide (w.getLast? = some Digit.two) = false := by simpa using hc
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [hc'] at hs <;> subst hs <;>
        simp [Cover.omit_P, Cover.omit_Q] at hx
    · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [hc'] at hs

/-! ### The alternate parent `H` at `3^a 1` -/

/-- At `w = 3^a 1` the alternate parent `T̂(q_1)` lies at `(2d - 2, 2)` from the second copy of
the odd register and at `(-1, -1)` from the third, `d = 2a + 3`. -/
private theorem altH_offs (a : ℕ) :
    altOff (Cover.preO a true) (1, 1, -1, 0) =
        altOff (Cover.preO a true) (SurgicalAlt.altP0Coeff true .dsP1Plus) +
          (SurgicalDict.altShifts true (vP2 (Cover.preO a true)) (vQ1 (Cover.preO a true))).1 +
          (2 * (2 * (a : ℤ) + 3) - 2, 2) ∧
      altOff (Cover.preO a true) (1, 1, -1, 0) =
        altOff (Cover.preO a true) (SurgicalAlt.altP0Coeff true .dsP1Minus) +
          ((-1 : ℤ), (-1 : ℤ)) := by
  constructor <;> ext <;>
    simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, SurgicalDict.altShifts, vP1, vP2,
      vQ1, vQ2, Cover.parents_preO, Construction.texV1Odd, Construction.texV1Even,
      Construction.texV2] <;> ring

/-- A physical non-base word `w` with the alternate parent `q_1` whose even register is a base
word is `3^a 1`. -/
private theorem altH_word {w u : Word} (hph : Physical w) (hnb : ¬ Standard.IsBase w)
    (hu : (regsAt w).2 = some u) (hb : Standard.IsBase u) {c : SurgicalAlt.AltCoeff}
    (hc : (SurgicalAlt.altTypeOf w).bind (fun ty => SurgicalAlt.altQ1Coeff (W1Odd w) ty) =
      some c) : ∃ a, w = Cover.preO a true := by
  obtain ⟨d, m, hd, he⟩ := SwapRegsShape.regsAt_snd_shape _ u hu
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hl : w.getLast? = some Digit.two := by
      rw [he, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
    simp [SurgicalAlt.altTypeOf, SurgicalAlt.altQ1Coeff, hl] at hc
  subst hm
  simp only [List.replicate_zero, List.append_nil] at he
  have hu3 := threes_of_base hb (he ▸ hph)
  rcases hd with rfl | rfl
  · exact ⟨u.length, by rw [he, hu3]; simp⟩
  · exfalso
    apply hnb
    rw [he, hu3, ← List.replicate_succ']
    exact AltRotStep.isBase_replicate_three _

private theorem leaves_J_two (f : Word → JSlice) (v : Word) :
    leaves f (v ++ [Digit.two]) .J =
      expand (tileAltOddPieces JointFamilyPaper.paperJointData.S
          (fun u => (below f (v ++ [Digit.two]) u).tOdd)
          (fun u => (below f (v ++ [Digit.two]) u).tEven)
          (fun u => (below f (v ++ [Digit.two]) u).aOdd)
          (fun u => (below f (v ++ [Digit.two]) u).aEven)
          (fun u => (below f (v ++ [Digit.two]) u).lOdd) (v ++ [Digit.two]))
        [.plain (regSrc (regsAt (v ++ [Digit.two])).1 .P),
          .corr (oddLLeaves f v false true), .corr (oddLLeaves f v true true),
          .plain (regSrc (regsAt (v ++ [Digit.two])).1 .P),
          .plain (regSrc (regsAt (v ++ [Digit.two])).2 .Q),
          .plain (regSrc (regsAt (v ++ [Digit.two])).2 .Q)] := by
  simp [leaves, SurgicalAlt.altTypeOf, SurgicalAlt.altQ1Coeff]

theorem Cover.coverJ {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hph : Physical w) (hnb : ¬ Standard.IsBase w) {l : Leaf}
    (hl : l ∈ leaves f w .J) {x : Site}
    (hx : x - l.piece.off ∈ l.omit) : ∃ l' ∈ leaves f w .J, x ∈ l'.sites := by
  by_cases hc : w.getLast? = some Digit.two
  · obtain ⟨v, rfl⟩ : ∃ v, w = v ++ [Digit.two] :=
      ⟨w.dropLast, (List.dropLast_append_getLast? _ hc).symm⟩
    rw [leaves_J_two] at hl ⊢
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · exfalso
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs <;> subst hs <;>
        simp [Cover.omit_P, Cover.omit_Q] at hx
    · rw [Cover.omit_cmpLeaf] at hx
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs
      · subst hs
        simp only [tileAltOddPieces, List.cons_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        refine oddColumnW (InT := fun l' => l' ∈ _)
          (A := fun σ => if σ then altAff (v ++ [Digit.two])
              (SurgicalAlt.altP0Coeff (W1Odd (v ++ [Digit.two])) .dsP1Minus)
            else altAff (v ++ [Digit.two])
              (SurgicalAlt.altP0Coeff (W1Odd (v ++ [Digit.two])) .dsP1Plus) +
                aP2 (v ++ [Digit.two]))
          hf hph ?_ false l₀ hl₀ x hx
        intro σ l hl
        cases σ
        · exact Cover.expand_corr' (i := 1) (by simp [tileAltOddPieces]) (by rfl) hl
        · exact Cover.expand_corr' (i := 2) (by simp [tileAltOddPieces]) (by rfl) hl
      · subst hs
        simp only [tileAltOddPieces, List.cons_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        refine oddColumnW (InT := fun l' => l' ∈ _)
          (A := fun σ => if σ then altAff (v ++ [Digit.two])
              (SurgicalAlt.altP0Coeff (W1Odd (v ++ [Digit.two])) .dsP1Minus)
            else altAff (v ++ [Digit.two])
              (SurgicalAlt.altP0Coeff (W1Odd (v ++ [Digit.two])) .dsP1Plus) +
                aP2 (v ++ [Digit.two]))
          hf hph ?_ true l₀ hl₀ x hx
        intro σ l hl
        cases σ
        · exact Cover.expand_corr' (i := 1) (by simp [tileAltOddPieces]) (by rfl) hl
        · exact Cover.expand_corr' (i := 2) (by simp [tileAltOddPieces]) (by rfl) hl
  · have hc' : decide (w.getLast? = some Digit.two) = false := by simpa using hc
    simp only [leaves, hc', Bool.false_eq_true, ↓reduceIte] at hl ⊢
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · rcases i with _ | _ | _ | _ | _ | _ | _ | i
      · simp at hs; subst hs; simp [Cover.omit_P] at hx
      · simp at hs; subst hs; simp [Cover.omit_P] at hx
      · simp at hs; subst hs; simp [Cover.omit_P] at hx
      · simp at hs; subst hs; simp [Cover.omit_P] at hx
      · simp at hs; subst hs; simp [Cover.omit_Q] at hx
      · simp at hs; subst hs; simp [Cover.omit_Q] at hx
      · simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append,
          tileAltOddPieces] at hs hp
        rcases hm : ((SurgicalAlt.altTypeOf w).bind fun ty =>
            SurgicalAlt.altQ1Coeff (W1Odd w) ty) with _ | c
        · rw [hm] at hs
          simp at hs
        rw [hm] at hs hp
        simp only [List.getElem?_cons_zero, Option.some.injEq, Slot.plain.injEq] at hs hp
        subst hs hp
        rcases hu : (regsAt w).2 with _ | u
        · simp [Leaf.omit, hu, regSrc] at hx
        have hx' : x - altOff w c ∈ baseOmit u .H := by
          simpa [Leaf.omit, hu, regSrc, stdPiece] using hx
        obtain ⟨a, rfl⟩ := altH_word hph hnb hu (isBase_of_omit_H hx') hm
        have hu' : u = List.replicate a Digit.three := by
          rw [Cover.regsAt_preO] at hu
          simpa using hu.symm
        subst hu'
        have hc1 : c = (1, 1, -1, 0) := by
          simp [SurgicalAlt.altTypeOf, SurgicalAlt.altQ1Coeff, Cover.w1Odd_preO] at hm
          exact hm.symm
        subst hc1
        have hz := (Cover.mem_baseOmit_H_threes a _).1 hx'
        obtain ⟨h1, h2⟩ := altH_offs a
        have hlast : decide ((Cover.preO a true).getLast? = some Digit.two) = false := by simp
        have hlt := Cover.threes_lt (v := Cover.preO a true ++ []) (one := true) (a := a)
          (by simp [JointRot.stripTrailing_snoc])
        simp only [List.append_nil] at hlt
        have hP : ∀ j : ℕ, (hj : j = 1 ∨ j = 2) → ∀ y : Site,
            y - ((tileAltOddPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f (Cover.preO a true) u).tOdd)
              (fun u => (below f (Cover.preO a true) u).tEven)
              (fun u => (below f (Cover.preO a true) u).aOdd)
              (fun u => (below f (Cover.preO a true) u).aEven)
              (fun u => (below f (Cover.preO a true) u).lOdd) (Cover.preO a true))[j]'(by
                rcases hj with rfl | rfl <;> simp [tileAltOddPieces])).off ∈
              Standard.oddTile (List.replicate a Digit.three) →
            ∃ l' ∈ expand (tileAltOddPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f (Cover.preO a true) u).tOdd)
              (fun u => (below f (Cover.preO a true) u).tEven)
              (fun u => (below f (Cover.preO a true) u).aOdd)
              (fun u => (below f (Cover.preO a true) u).aEven)
              (fun u => (below f (Cover.preO a true) u).lOdd) (Cover.preO a true))
            ([Slot.plain (regSrc (regsAt (Cover.preO a true)).1 TileType.P),
              Slot.plain (regSrc (regsAt (Cover.preO a true)).1 TileType.P),
              Slot.plain (regSrc (regsAt (Cover.preO a true)).1 TileType.P),
              Slot.plain (regSrc (regsAt (Cover.preO a true)).1 TileType.P),
              Slot.plain (regSrc (some (List.replicate a Digit.three)) TileType.Q),
              Slot.plain (regSrc (some (List.replicate a Digit.three)) TileType.Q)] ++
            match (some (1, 1, -1, 0) : Option SurgicalAlt.AltCoeff) with
            | none => []
            | some _ => [Slot.plain (regSrc (some (List.replicate a Digit.three)) TileType.H)]),
              y ∈ l'.sites := by
          intro j hj y hy
          refine ⟨_, Cover.expand_plain' (i := j)
            (by rcases hj with rfl | rfl <;> simp [tileAltOddPieces])
            (by rcases hj with rfl | rfl <;> rfl), ?_⟩
          rw [Cover.mem_sites_iff]
          refine ⟨?_, ?_, ?_⟩
          · rcases hj with rfl | rfl <;>
            · simp only [tileAltOddPieces, List.cons_append, List.getElem_cons_succ,
                List.getElem_cons_zero, stdPiece, hlast, Bool.false_eq_true, ↓reduceIte,
                Cover.regsAt_preO, regOdo] at hy ⊢
              rw [JointRot.below_of_lt f _ _ hlt, Cover.tOdd_dom_threes hf]
              exact hy
          · rcases hj with rfl | rfl <;> simp [tileAltOddPieces, stdPiece]
          · simp [Leaf.omit, regSrc, Cover.regsAt_preO, baseOmit, baseOmitListed]
        have e1 : ∀ y : Site, y - ((tileAltOddPieces JointFamilyPaper.paperJointData.S
            (fun u => (below f (Cover.preO a true) u).tOdd)
            (fun u => (below f (Cover.preO a true) u).tEven)
            (fun u => (below f (Cover.preO a true) u).aOdd)
            (fun u => (below f (Cover.preO a true) u).aEven)
            (fun u => (below f (Cover.preO a true) u).lOdd) (Cover.preO a true))[1]'(by
              simp [tileAltOddPieces])).off =
            (y - altOff (Cover.preO a true) (1, 1, -1, 0)) + (2 * (2 * (a : ℤ) + 3) - 2, 2) := by
          intro y
          simp only [tileAltOddPieces, List.cons_append, List.getElem_cons_succ,
            List.getElem_cons_zero, stdPiece, Cover.w1Odd_preO]
          rw [h1]
          abel
        have e2 : ∀ y : Site, y - ((tileAltOddPieces JointFamilyPaper.paperJointData.S
            (fun u => (below f (Cover.preO a true) u).tOdd)
            (fun u => (below f (Cover.preO a true) u).tEven)
            (fun u => (below f (Cover.preO a true) u).aOdd)
            (fun u => (below f (Cover.preO a true) u).aEven)
            (fun u => (below f (Cover.preO a true) u).lOdd) (Cover.preO a true))[2]'(by
              simp [tileAltOddPieces])).off =
            (y - altOff (Cover.preO a true) (1, 1, -1, 0)) + ((-1 : ℤ), (-1 : ℤ)) := by
          intro y
          simp only [tileAltOddPieces, List.cons_append, List.getElem_cons_succ,
            List.getElem_cons_zero, stdPiece, Cover.w1Odd_preO]
          rw [h2]
          abel
        rcases hz with hz | hz | hz | hz
        · refine hP 2 (Or.inr rfl) x ?_
          rw [e2, hz]
          exact Cover.oddTile_threes a _ (Or.inl (by ext <;> simp <;> ring))
        · refine hP 2 (Or.inr rfl) x ?_
          rw [e2, hz]
          exact Cover.oddTile_threes a _ (Or.inr (Or.inl (by ext <;> simp <;> ring)))
        · refine hP 1 (Or.inl rfl) x ?_
          rw [e1, hz]
          exact Cover.oddTile_threes a _ (Or.inr (Or.inr (Or.inl (by ext <;> simp <;> ring))))
        · refine hP 1 (Or.inl rfl) x ?_
          rw [e1, hz]
          exact Cover.oddTile_threes a _ (Or.inr (Or.inr (Or.inr (by ext <;> simp <;> ring))))
      · exfalso
        simp only [List.cons_append, List.getElem?_cons_succ] at hs
        split at hs <;> simp at hs
    · exfalso
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp at hs
      all_goals (split at hs <;> simp at hs)

theorem Cover.coverP {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hph : Physical w) {l : Leaf}
    (hl : l ∈ leaves f w .P) {x : Site}
    (hx : x - l.piece.off ∈ l.omit) : ∃ l' ∈ leaves f w .P, x ∈ l'.sites := by
  by_cases hc : w.getLast? = some Digit.three
  · obtain ⟨v, rfl⟩ : ∃ v, w = v ++ [Digit.three] :=
      ⟨w.dropLast, (List.dropLast_append_getLast? _ hc).symm⟩
    have hc3 : decide ((v ++ [Digit.three]).getLast? = some Digit.three) = true := by simp
    have hdl : (v ++ [Digit.three]).dropLast = v := by simp
    simp only [leaves, hc3, hdl, Bool.true_and] at hl ⊢
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · exfalso
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs
      · subst hs; simp [Cover.omit_P] at hx
      · subst hs; simp [Cover.omit_P] at hx
      all_goals (have hs' := plain_ite hs; subst hs'; simp [Cover.omit_Q] at hx)
    · rw [Cover.omit_cmpLeaf] at hx
      rcases ho : W1Odd (v ++ [Digit.three])
      · simp only [ho, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hIn : ∀ σ : Bool, ∀ l ∈ evenLLeaves f v σ false,
            (fun l' => l' ∈ expand (tileOddPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f (v ++ [Digit.three]) u).tOdd)
              (fun u => (below f (v ++ [Digit.three]) u).tEven)
              (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))
              [Slot.plain (regSrc (regsAt (v ++ [Digit.three])).1 TileType.P),
                Slot.plain (regSrc (regsAt (v ++ [Digit.three])).1 TileType.P),
                Slot.plain (regSrc (regsAt (v ++ [Digit.three])).2 TileType.Q),
                Slot.corr (evenLLeaves f v true false),
                Slot.corr (evenLLeaves f v false false),
                Slot.plain (regSrc (regsAt (v ++ [Digit.three])).2 TileType.Q)])
            (Cover.cmpLeaf (CorrectedHeadColumn.evenOff v σ false)
              (if σ then p0Aff (v ++ [Digit.three]) .q1DPlus
                else p0Aff (v ++ [Digit.three]) .q1DMinus) l) := by
          intro σ l hl
          cases σ
          · have e : CorrectedHeadColumn.evenOff v false false =
                ((tileOddPieces JointFamilyPaper.paperJointData.S
                  (fun u => (below f (v ++ [Digit.three]) u).tOdd)
                  (fun u => (below f (v ++ [Digit.three]) u).tEven)
                  (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))[4]'(by
                    simp [tileOddPieces])).off := by
              simp [CorrectedHeadColumn.evenOff, tileOddPieces, ho, stdPiece]
            rw [e]
            exact Cover.expand_corr' (i := 4) (by simp [tileOddPieces]) (by rfl) hl
          · have e : CorrectedHeadColumn.evenOff v true false =
                ((tileOddPieces JointFamilyPaper.paperJointData.S
                  (fun u => (below f (v ++ [Digit.three]) u).tOdd)
                  (fun u => (below f (v ++ [Digit.three]) u).tEven)
                  (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))[3]'(by
                    simp [tileOddPieces])).off := by
              simp [CorrectedHeadColumn.evenOff, tileOddPieces, ho, stdPiece]
            rw [e]
            exact Cover.expand_corr' (i := 3) (by simp [tileOddPieces]) (by rfl) hl
        rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs
        · subst hs
          simp only [tileOddPieces, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hp
          have e : CorrectedHeadColumn.evenOff v true false = p.off := by
            subst hp
            simp [CorrectedHeadColumn.evenOff, ho, stdPiece]
          rw [← e] at hx
          exact Cover.evenColumnW hf hph hIn true l₀ hl₀ x hx
        · subst hs
          simp only [tileOddPieces, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hp
          have e : CorrectedHeadColumn.evenOff v false false = p.off := by
            subst hp
            simp [CorrectedHeadColumn.evenOff, ho, stdPiece]
          rw [← e] at hx
          exact Cover.evenColumnW hf hph hIn false l₀ hl₀ x hx
      · simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hIn : ∀ σ : Bool, ∀ l ∈ evenLLeaves f v σ false,
            (fun l' => l' ∈ expand (tileOddPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f (v ++ [Digit.three]) u).tOdd)
              (fun u => (below f (v ++ [Digit.three]) u).tEven)
              (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))
              [Slot.plain (regSrc (regsAt (v ++ [Digit.three])).1 TileType.P),
                Slot.plain (regSrc (regsAt (v ++ [Digit.three])).1 TileType.P),
                Slot.corr (evenLLeaves f v true false),
                Slot.plain (regSrc (regsAt (v ++ [Digit.three])).2 TileType.Q),
                Slot.plain (regSrc (regsAt (v ++ [Digit.three])).2 TileType.Q),
                Slot.corr (evenLLeaves f v false false)])
            (Cover.cmpLeaf (CorrectedHeadColumn.evenOff v σ false)
              (if σ then p0Aff (v ++ [Digit.three]) .q1DPlus
                else p0Aff (v ++ [Digit.three]) .q1DMinus) l) := by
          intro σ l hl
          cases σ
          · have e : CorrectedHeadColumn.evenOff v false false =
                ((tileOddPieces JointFamilyPaper.paperJointData.S
                  (fun u => (below f (v ++ [Digit.three]) u).tOdd)
                  (fun u => (below f (v ++ [Digit.three]) u).tEven)
                  (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))[5]'(by
                    simp [tileOddPieces])).off := by
              simp [CorrectedHeadColumn.evenOff, tileOddPieces, ho, stdPiece]
            rw [e]
            exact Cover.expand_corr' (i := 5) (by simp [tileOddPieces]) (by rfl) hl
          · have e : CorrectedHeadColumn.evenOff v true false =
                ((tileOddPieces JointFamilyPaper.paperJointData.S
                  (fun u => (below f (v ++ [Digit.three]) u).tOdd)
                  (fun u => (below f (v ++ [Digit.three]) u).tEven)
                  (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))[2]'(by
                    simp [tileOddPieces])).off := by
              simp [CorrectedHeadColumn.evenOff, tileOddPieces, ho, stdPiece]
            rw [e]
            exact Cover.expand_corr' (i := 2) (by simp [tileOddPieces]) (by rfl) hl
        rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs
        · subst hs
          simp only [tileOddPieces, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hp
          have e : CorrectedHeadColumn.evenOff v true false = p.off := by
            subst hp
            simp [CorrectedHeadColumn.evenOff, ho, stdPiece]
          rw [← e] at hx
          exact Cover.evenColumnW hf hph hIn true l₀ hl₀ x hx
        · subst hs
          simp only [tileOddPieces, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hp
          have e : CorrectedHeadColumn.evenOff v false false = p.off := by
            subst hp
            simp [CorrectedHeadColumn.evenOff, ho, stdPiece]
          rw [← e] at hx
          exact Cover.evenColumnW hf hph hIn false l₀ hl₀ x hx
  · exfalso
    have hc' : decide (w.getLast? = some Digit.three) = false := by simpa using hc
    simp only [leaves, hc', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hl
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs <;> subst hs <;>
        simp [Cover.omit_P, Cover.omit_Q] at hx
    · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs

end FLatticePaper.Section9.Ident
