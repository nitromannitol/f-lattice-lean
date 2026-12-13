import FLatticePaper.Section9.IdentMeetCorrOdd
import FLatticePaper.Section9.IdentMeetCorrBase
import FLatticePaper.Section9.IdentMeetCorrTriple

/-! # The leaves of a corrected tile decomposition meet (the proof of Proposition 9.2)

At a physical word `w` that is not a base word, the leaves of the decompositions of the tile
odometers with an L-corrected copy meet: `P` and `H` when the last letter is `3`, `Q` and `J`
when it is `2`. The word is `w = x e d^k d` with `e ≠ d`; the registers of the prefix `x e` are
`x` (or, after `x 3`, the odd register of `x`), and a register that is a base word is `3^m` since
`w` is physical.

* `IdentMeetCorrCore`, `IdentMeetCorrEvenL`: the L-corrections in explicit form, joined inside.
* `IdentMeetCorrOdd`: `Q` and `J` after a letter `2`.
* `IdentMeetCorrEven`: `P` and `H` after a letter `3`.
* `IdentMeetCorrBase`: the meeting points of the heads at the base registers `3^m`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-- Every word is a prefix not ending in `d` followed by letters `d`. -/
private theorem rep_decomp (d : Digit) (w : Word) :
    ∃ pre k, w = pre ++ List.replicate k d ∧ pre.getLast? ≠ some d := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, by simp⟩
  | append_singleton u e ih =>
    by_cases h : e = d
    · subst h
      obtain ⟨pre, k, rfl, hp⟩ := ih
      exact ⟨pre, k + 1, by rw [List.replicate_succ', List.append_assoc], hp⟩
    · exact ⟨u ++ [e], 0, by simp, by simp [h]⟩

/-- A physical word does not begin with a nonempty block of `2`s. -/
private theorem phys_head {y z : Word} (hp : Physical (y ++ z)) (hy : y ≠ [])
    (h2 : ∀ d ∈ y, d = Digit.two) : False := by
  obtain ⟨a, y', rfl⟩ := List.exists_cons_of_ne_nil hy
  have ha : a = Digit.two := h2 a (by simp)
  subst ha
  rcases hp with h | h | h <;> simp at h

/-- A base word at the start of a physical word is a power of `3`. -/
private theorem base_threes_of_phys {x z : Word} (hp : Physical (x ++ z)) (hx : Standard.IsBase x) :
    ∃ m, x = List.replicate m Digit.three := by
  rcases hx with rfl | h3 | h2
  · exact ⟨0, rfl⟩
  · exact ⟨x.length, List.eq_replicate_iff.2 ⟨rfl, h3⟩⟩
  · by_cases hx : x = []
    · exact ⟨0, by simp [hx]⟩
    · exact (phys_head hp hx h2).elim

/-- There are no omitted sites at a word that is not a base word. -/
private theorem notMem_omit_nonbase {u : Word} (hu : ¬ Standard.IsBase u) (t : TileType)
    (z : Site) :
    z ∉ baseOmit u t := by
  have hne : u ≠ [] := fun h => hu (Or.inl h)
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq]
  cases t <;> simp [hu, hne]

/-- A word without odd register consists of `3`s. -/
private theorem threes_of_reg1_none {x : Word} (h : (regsAt x).1 = none) : ∀ d ∈ x, d =
    Digit.three := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton y e ih =>
    rw [WeakStepPaper.regsAt_snoc] at h
    cases e with
    | one => simp [SurgicalWeak.regStep] at h
    | two => simp [SurgicalWeak.regStep] at h
    | three =>
      simp only [SurgicalWeak.regStep] at h
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact ih h d hd
      · rfl

/-- A word without even register consists of `2`s. -/
private theorem twos_of_reg2_none {x : Word} (h : (regsAt x).2 = none) : ∀ d ∈ x, d =
    Digit.two := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton y e ih =>
    rw [WeakStepPaper.regsAt_snoc] at h
    cases e with
    | one => simp [SurgicalWeak.regStep] at h
    | three => simp [SurgicalWeak.regStep] at h
    | two =>
      simp only [SurgicalWeak.regStep] at h
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact ih h d hd
      · rfl

/-- The words `3^(j+1) 2^(k+1)`, where the odd L-correction has no bridge register. -/
private def Triple2 (w : Word) : Prop :=
  ∃ j k : ℕ, w = List.replicate (j + 1) Digit.three ++ List.replicate (k + 1) Digit.two

/-- The data of a corrected tile after a letter `2`: `w = x e 2^k 2` with `e ≠ 2`, the even
register `x` of the prefix `x e`, its odd register `u1`, and `x` not a base word or `3^m`. -/
private theorem corr2_data {w : Word} (hp : Physical w) (hb : ¬ Standard.IsBase w)
    (hc : w.getLast? = some Digit.two) (hnt : ¬ Triple2 w) :
    ∃ x e k u1, e ≠ Digit.two ∧ w = (x ++ [e]) ++ List.replicate k Digit.two ++ [Digit.two] ∧
      (regsAt (x ++ [e])).1 = some u1 ∧ (regsAt (x ++ [e])).2 = some x ∧
      (¬ Standard.IsBase x ∨ ∃ m, x = List.replicate m Digit.three) := by
  obtain ⟨w', rfl⟩ := List.getLast?_eq_some_iff.1 hc
  obtain ⟨pre, k, rfl, hpre⟩ := rep_decomp Digit.two w'
  rcases List.eq_nil_or_concat pre with rfl | ⟨x, e, rfl⟩
  · exact (hb (Or.inr (Or.inr fun d hd => by simp at hd; tauto))).elim
  have he : e ≠ Digit.two := by simpa using hpre
  have g2 : (regsAt (x ++ [e])).2 = some x := by
    rw [WeakStepPaper.regsAt_snoc]; cases e <;> first | rfl | exact absurd rfl he
  have hx : ¬ Standard.IsBase x ∨ ∃ m, x = List.replicate m Digit.three := by
    by_cases hbx : Standard.IsBase x
    · refine Or.inr (base_threes_of_phys (z := [e] ++ List.replicate k Digit.two ++ [Digit.two])
        ?_ hbx)
      simpa [List.append_assoc] using hp
    · exact Or.inl hbx
  rcases h1 : (regsAt (x ++ [e])).1 with _ | u1
  · exfalso
    have h3 := threes_of_reg1_none h1
    have hx3 : x = List.replicate x.length Digit.three :=
      List.eq_replicate_iff.2 ⟨rfl, fun d hd => h3 d (by simp [hd])⟩
    have he3 : e = Digit.three := h3 e (by simp)
    refine hnt ⟨x.length, k, ?_⟩
    rw [List.concat_eq_append, he3, List.replicate_succ', List.replicate_succ', ← hx3]
    simp
  · exact ⟨x, e, k, u1, he, by simp, h1, g2, hx⟩

/-- **The leaves of the even standard tile after a letter `2` meet**, at a physical word that is
not a base word. -/
theorem Meet.meet_Q_corr {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hp : Physical w)
    (hb : ¬ Standard.IsBase w) (hc : w.getLast? = some Digit.two) :
    ∀ l ∈ leaves f w .Q, ∀ l' ∈ leaves f w .Q, Relation.ReflTransGen (LeavesMeet f w .Q) l l' := by
  by_cases hnt : Triple2 w
  · obtain ⟨j, k, rfl⟩ := hnt
    exact Meet.meet_Q_triple hf j k rfl (by simp [List.replicate_succ'])
  obtain ⟨x, e, k, u1, he, rfl, h1, h2, hx⟩ := corr2_data hp hb hc hnt
  have hpre : (x ++ [e]).getLast? ≠ some Digit.two := by simpa using he
  rcases hx with hx | ⟨m, rfl⟩
  · exact Meet.meet_Q_corr_gen hf hpre h1 h2 (Meet.altEven_X hx) (notMem_omit_nonbase hx _ _)
      (notMem_omit_nonbase hx _ _) rfl rfl
  · refine Meet.meet_Q_corr_gen hf hpre h1 h2 (Meet.altEven_X_threes m) ?_ ?_ rfl rfl
    · intro h
      have := Meet.omitH_threes m h
      simp at this
      omega
    · intro h
      have := Meet.omitH_threes m h
      rw [Meet.texV1Even_threes] at this
      simp at this
      omega

/-- **The leaves of the odd alternate tile after a letter `2` meet**, at a physical word that is
not a base word. -/
theorem Meet.meet_J_corr {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hp : Physical w)
    (hb : ¬ Standard.IsBase w) (hc : w.getLast? = some Digit.two) :
    ∀ l ∈ leaves f w .J, ∀ l' ∈ leaves f w .J, Relation.ReflTransGen (LeavesMeet f w .J) l l' := by
  by_cases hnt : Triple2 w
  · obtain ⟨j, k, rfl⟩ := hnt
    exact Meet.meet_J_triple hf j k rfl (by simp [List.replicate_succ'])
  obtain ⟨x, e, k, u1, he, rfl, h1, h2, hx⟩ := corr2_data hp hb hc hnt
  have hpre : (x ++ [e]).getLast? ≠ some Digit.two := by simpa using he
  rcases hx with hx | ⟨m, rfl⟩
  · exact Meet.meet_J_corr_gen hf hpre h1 h2 (Meet.altEven_X hx) (notMem_omit_nonbase hx _ _)
      (notMem_omit_nonbase hx _ _) (notMem_omit_nonbase hx _ _)
      (notMem_omit_nonbase hx _ _) rfl rfl
  · refine Meet.meet_J_corr_gen hf hpre h1 h2 (Meet.altEven_X_threes m) ?_ ?_ ?_ ?_ rfl rfl
    · intro h
      have := Meet.omitH_threes m h
      simp at this
      omega
    · intro h
      have := Meet.omitH_threes m h
      rw [Meet.texV1Even_threes] at this
      simp at this
      omega
    · intro h
      have := Meet.omitH_threes m h
      rw [Meet.altD_threes_even] at this
      simp at this
      omega
    · intro h
      have := Meet.omitH_threes m h
      rw [Meet.altD_threes_even, Meet.texV1Even_threes] at this
      simp at this
      omega

/-- The data of a corrected tile after a letter `3`: `w = x e 3^k 3` with `e ≠ 3`, the odd
register `x` of the prefix `x e`, its even register `u2`, `x` not a base word or `3^m`, and the
prefix not a power of `2`. -/
private theorem corr3_data {w : Word} (hp : Physical w) (hb : ¬ Standard.IsBase w)
    (hc : w.getLast? = some Digit.three) :
    ∃ x e k u2, e ≠ Digit.three ∧
      w = (x ++ [e]) ++ List.replicate k Digit.three ++ [Digit.three] ∧
      (regsAt (x ++ [e])).1 = some x ∧ (regsAt (x ++ [e])).2 = some u2 ∧
      (¬ Standard.IsBase x ∨ ∃ m, x = List.replicate m Digit.three) ∧
      Meet.eDouble ((x ++ [e]) ++ List.replicate k Digit.three) = false := by
  obtain ⟨w', rfl⟩ := List.getLast?_eq_some_iff.1 hc
  obtain ⟨pre, k, rfl, hpre⟩ := rep_decomp Digit.three w'
  rcases List.eq_nil_or_concat pre with rfl | ⟨x, e, rfl⟩
  · exact (hb (Or.inr (Or.inl fun d hd => by simp at hd; tauto))).elim
  rw [List.concat_eq_append] at hpre ⊢
  have he : e ≠ Digit.three := by simpa using hpre
  have hp' : Physical ((x ++ [e]) ++ (List.replicate k Digit.three ++ [Digit.three])) := by
    simpa [List.append_assoc] using hp
  have g1 : (regsAt (x ++ [e])).1 = some x := by
    rw [WeakStepPaper.regsAt_snoc]; cases e <;> first | rfl | exact absurd rfl he
  have hx : ¬ Standard.IsBase x ∨ ∃ m, x = List.replicate m Digit.three := by
    by_cases hbx : Standard.IsBase x
    · refine Or.inr (base_threes_of_phys (z := [e] ++ List.replicate k Digit.three ++
        [Digit.three]) ?_ hbx)
      simpa [List.append_assoc] using hp
    · exact Or.inl hbx
  have hn2 : ¬ ∀ d ∈ x ++ [e], d = Digit.two := fun h => phys_head hp' (by simp) h
  rcases h2 : (regsAt (x ++ [e])).2 with _ | u2
  · exact (hn2 (twos_of_reg2_none h2)).elim
  refine ⟨x, e, k, u2, he, by simp, g1, h2, hx, ?_⟩
  simp only [Meet.eDouble, Meet.ePre, Meet.stripTrailing_rep _ _ hpre k]
  simp only [List.mem_append, List.mem_singleton] at hn2
  push_neg at hn2
  obtain ⟨d, hd, hd2⟩ := hn2
  have : (x ++ [e]).all (fun d => decide (d = Digit.two)) = false :=
    List.all_eq_false.2 ⟨d, by simpa using hd, by simpa using hd2⟩
  simp [this]

/-- **The leaves of the odd standard tile after a letter `3` meet**, at a physical word that is
not a base word. -/
theorem Meet.meet_P_corr {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hp : Physical w)
    (hb : ¬ Standard.IsBase w) (hc : w.getLast? = some Digit.three) :
    ∀ l ∈ leaves f w .P, ∀ l' ∈ leaves f w .P, Relation.ReflTransGen (LeavesMeet f w .P) l l' := by
  obtain ⟨x, e, k, u2, he, rfl, h1, h2, hx, hd⟩ := corr3_data hp hb hc
  have hpre : (x ++ [e]).getLast? ≠ some Digit.three := by simpa using he
  have key : texV2 (fracOdd x) + (1, 0) ∈
        SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles x ∧
      ((1, 0) : Site) ∉ baseOmit x .J ∧ texV2 (fracOdd x) + (1, 0) ∉ baseOmit x .J := by
    rcases hx with hx | ⟨m, rfl⟩
    · exact ⟨Meet.altOdd_B1 hx, notMem_omit_nonbase hx _ _, notMem_omit_nonbase hx _ _⟩
    · refine ⟨Meet.altOdd_B1_threes m, fun h => ?_, fun h => ?_⟩
      · have := Meet.omitJ_threes m h
        simp at this
      · have := Meet.omitJ_threes m h
        rw [Meet.texV2Odd_threes] at this
        simp at this
        omega
  obtain ⟨hB, hO1, hOB⟩ := key
  cases hW : W1Odd (x ++ [e])
  · exact Meet.meet_P_corrF_gen hf hpre hW h1 h2 hB hO1 hOB rfl rfl hd
  · exact Meet.meet_P_corrT_gen hf hpre hW h1 h2 hB hO1 hOB rfl rfl hd

/-- **The leaves of the even alternate tile after a letter `3` meet**, at a physical word that is
not a base word. -/
theorem Meet.meet_H_corr {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hp : Physical w)
    (hb : ¬ Standard.IsBase w) (hc : w.getLast? = some Digit.three) :
    ∀ l ∈ leaves f w .H, ∀ l' ∈ leaves f w .H, Relation.ReflTransGen (LeavesMeet f w .H) l l' := by
  obtain ⟨x, e, k, u2, he, rfl, h1, h2, hx, hd⟩ := corr3_data hp hb hc
  have hpre : (x ++ [e]).getLast? ≠ some Digit.three := by simpa using he
  rcases hx with hx | ⟨m, rfl⟩
  · exact Meet.meet_H_corr_gen hf hpre h1 h2 (Meet.altOdd_B1 hx) (notMem_omit_nonbase hx _ _)
      (notMem_omit_nonbase hx _ _) (notMem_omit_nonbase hx _ _)
      (notMem_omit_nonbase hx _ _) rfl rfl hd
  · refine Meet.meet_H_corr_gen hf hpre h1 h2 (Meet.altOdd_B1_threes m) ?_ ?_ ?_ ?_ rfl rfl hd
    · intro h
      have := Meet.omitJ_threes m h
      simp at this
    · intro h
      have := Meet.omitJ_threes m h
      rw [Meet.texV2Odd_threes] at this
      simp at this
      omega
    · intro h
      have := Meet.omitJ_threes m h
      rw [Meet.altD_threes_odd] at this
      simp at this
      omega
    · intro h
      have := Meet.omitJ_threes m h
      rw [Meet.altD_threes_odd, Meet.texV2Odd_threes] at this
      simp at this
      omega

end FLatticePaper.Section9.Ident
