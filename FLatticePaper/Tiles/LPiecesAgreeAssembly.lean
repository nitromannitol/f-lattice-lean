import FLatticePaper.Tiles.LPiecesGeneric
import FLatticePaper.Tiles.LAdjacencyProof
import FLatticePaper.Tiles.LBaseHeads

/-! # The agreement of the pieces of the L-corrections (`LPiecesAgreeInput`)

An L-correction is defined at `w = pre 2^k` (odd, `pre` not ending in `2`) and at `w = pre 3^k` (even, `pre` not ending in
`3`). When `pre` is not a base word the pieces agree by `LPiecesGeneric.lPiecesAgree_generic`, whose adjacency input is
`LAdjacencyProof.lAdjacency_of` with the heads at the prefixes `2^j 1` (`LBaseHeads.baseHeads`). A base word not ending in `2`
is `3^(m+1)`, and a base word not ending in `3` is `2^(t+1)`; the agreement at the base prefixes `3^(m+1) 2^k` and
`2^(t+1) 3^k` is the named input `BasePrefixAgree`. -/

namespace FLatticePaper.Tiles.LPiecesAgreeAssembly

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)

/-- **The pieces of the odd L-corrections at the base prefixes** `w = 3^(m+1) 2^k` agree, for the sign `plus` and the length
`elong`. -/
def OddBasePrefixAgree (D : JointData) (plus elong : Bool) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D →
    ∀ (f : Word → JSlice) (m k : ℕ),
      GoodBelow D f (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length →
      ∃ κ : ℕ → ℤ,
        PiecesAgree (LStepAssembly.oddPs D f (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong) κ

/-- **The pieces of the even L-corrections at the base prefixes** `w = 2^(t+1) 3^k` agree, for the sign `plus` and the length
`elong`. -/
def EvenBasePrefixAgree (D : JointData) (plus elong : Bool) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D →
    ∀ (f : Word → JSlice) (t k : ℕ),
      GoodBelow D f (List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three).length →
      ∃ κ : ℕ → ℤ,
        PiecesAgree (LStepAssembly.evenPs D f (List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three) plus elong) κ

/-- The base prefixes, for both L-corrections and every sign and length. -/
def BasePrefixAgree (D : JointData) : Prop :=
  ∀ plus elong : Bool, OddBasePrefixAgree D plus elong ∧ EvenBasePrefixAgree D plus elong

/-! ### The adjacency of the pieces -/

/-- The heads at the prefixes `2^j 1` (`LAdjacency.LAdjacencyBaseHeadsInput`), by `LBaseHeads.baseHeads`. -/
theorem lAdjacencyBaseHeads_paper (D : JointData) : LAdjacency.LAdjacencyBaseHeadsInput D :=
  fun hS hA _ f w hg plus elong _ hj m m' p q hpair hp hq =>
    LBaseHeads.baseHeads D hS hA f w hg plus elong hj m m' p q hpair hp hq

/-- **The adjacency of the pieces of the L-corrections** (`LAdjacency.LAdjacencyInput`), with no remaining input. -/
theorem lAdjacency_paper (D : JointData) : LAdjacency.LAdjacencyInput D :=
  LAdjacencyProof.lAdjacency_of D (lAdjacencyBaseHeads_paper D)

/-! ### The base prefixes -/

theorem strip_replicate (d : Digit) (u : Word) (k : ℕ) :
    stripTrailing d (u ++ List.replicate k d) = stripTrailing d u := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, JointRot.stripTrailing_snoc, if_pos rfl, ih]

/-- At a word where the odd L-correction is defined and whose prefix is a base word, the prefix is `3^(m+1)`. -/
theorem odd_base_prefix (w : Word) (hdef : OddLDefined w) (hb : IsBase (stripTrailing Digit.two w)) :
    ∃ m k : ℕ, w = List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two := by
  obtain ⟨w1, s, k, hs, rfl⟩ := hdef
  rw [strip_replicate, JointRot.stripTrailing_snoc, if_neg hs] at hb
  have h3 : ∀ y ∈ w1 ++ [s], y = Digit.three := by
    rcases hb with h | h | h
    · simp at h
    · exact h
    · exact absurd (h s (by simp)) hs
  exact ⟨w1.length, k, by rw [show w1 ++ [s] = List.replicate (w1.length + 1) Digit.three from
    List.eq_replicate_iff.2 ⟨by simp, h3⟩]⟩

/-- At a word where the even L-correction is defined and whose prefix is a base word, the prefix is `2^(t+1)`. -/
theorem even_base_prefix (w : Word) (hdef : EvenLDefined w) (hb : IsBase (stripTrailing Digit.three w)) :
    ∃ t k : ℕ, w = List.replicate (t + 1) Digit.two ++ List.replicate k Digit.three := by
  obtain ⟨w1, s, k, hs, rfl⟩ := hdef
  rw [strip_replicate, JointRot.stripTrailing_snoc, if_neg hs] at hb
  have h2 : ∀ y ∈ w1 ++ [s], y = Digit.two := by
    rcases hb with h | h | h
    · simp at h
    · exact absurd (h s (by simp)) hs
    · exact h
  exact ⟨w1.length, k, by rw [show w1 ++ [s] = List.replicate (w1.length + 1) Digit.two from
    List.eq_replicate_iff.2 ⟨by simp, h2⟩]⟩

/-! ### The agreement of the pieces -/

/-- **The agreement of the pieces of the L-corrections** (`LPiecesAgreeInput`), from the agreement at the base prefixes: away from
them it is `LPiecesGeneric.lPiecesAgree_generic` with the adjacency `lAdjacency_paper`. -/
theorem lPiecesAgree_of (D : JointData) (hbp : BasePrefixAgree D) : LStepAssembly.LPiecesAgreeInput D := by
  intro hS hA hAB f w wao wae hg hWA plus elong
  have hgen := LPiecesGeneric.lPiecesAgree_generic D hS hA hAB (lAdjacency_paper D) f w hg wao wae hWA plus elong
  refine ⟨fun hdef => ?_, fun hdef => ?_⟩
  · by_cases hb : IsBase (stripTrailing Digit.two w)
    · obtain ⟨m, k, rfl⟩ := odd_base_prefix w hdef hb
      exact (hbp plus elong).1 hS hA hAB f m k hg
    · exact hgen.1 hdef hb
  · by_cases hb : IsBase (stripTrailing Digit.three w)
    · obtain ⟨t, k, rfl⟩ := even_base_prefix w hdef hb
      exact (hbp plus elong).2 hS hA hAB f t k hg
    · exact hgen.2 hdef hb

end FLatticePaper.Tiles.LPiecesAgreeAssembly
