import FLatticePaper.Tiles.CorrectedLAdjacentP
import FLatticePaper.Tiles.CorrectedLAdjacentGlue
import FLatticePaper.Tiles.LPiecesGeneric
import FLatticePaper.Tiles.ConnectedL

/-! In the corrected decompositions after a three, each L entry is compatible with the adjacent copy of the odd
parent: both are parts of the L-correction of the child itself, whose pieces agree (Case 4 of
`lemma:tile-odometer-existence`, the common extension of `P^±` and `o^{L,±}_{q_1}`). -/

namespace FLatticePaper.Tiles.CorrectedAdjacentPCompat

open FLatticePaper.Farey FLatticePaper.Tiles Standard JointFamily JointInduction JointGlue SurgicalWeak
open CorrectedLAdjacentP CorrectedHeadColumn CorrectedEvenRows CorrectedHeadHeights
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)

/-- A word that is not a base word and ends in a three, and the word before its last three, carry an even
L-correction. -/
theorem defined (v : Word) (hn : ¬ IsBase (v++[Digit.three])) : EvenLDefined v ∧ EvenLDefined (v++[Digit.three]) := by
  have hv : EvenLDefined v := JointRot.evenLDefined_of_mem v (by
    by_contra hc
    apply hn
    refine Or.inr (Or.inl fun d hd => ?_)
    simp only [List.mem_append,List.mem_singleton] at hd
    rcases hd with hd|rfl
    · by_contra hne
      exact hc ⟨d,hd,hne⟩
    · rfl)
  refine ⟨hv,?_⟩
  obtain ⟨w1,s,k,hs,hv'⟩ := hv
  exact ⟨w1,s,k+1,hs,by simp [hv',List.replicate_succ',List.append_assoc]⟩

/-- Each L entry of the odd standard and of the even alternate decomposition after a three is compatible with the
adjacent copy of the odd parent, given the agreement of the pieces of the short L-correction of the child of the
same sign. -/
theorem adjacent (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length) (hn : ¬ IsBase (v++[Digit.three]))
    (plus long : Bool) (hag : ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (v++[Digit.three]) plus false) κ) :
    let w := v++[Digit.three]
    let ps := if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w
    let iL := if long then (if plus then 0 else 3)
      else (if plus then (if W1Odd w then 2 else 3) else (if W1Odd w then 5 else 4))
    let iP := if long then (if plus then 4 else 5) else (if plus then 0 else 1)
    PairCompat ps iL iP := by
  intro w ps iL iP
  obtain ⟨hL,hP⟩ := entries D f v plus long
  have lt : v.length<w.length := by simp [w]
  have hv := (defined v hn).1
  have hR := ((hg v lt).1.2.2.2.2 plus long hv).1
  have hconn := ConnectedL.connEvenL_of D hS hA f v (fun u hu => (hg u (hu.trans lt)).1)
    (fun u hu => (hg u (hu.trans lt)).2.2.1) plus long hv
  obtain ⟨κ,hκ⟩ := hag
  have hc := congr_family D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
    (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) (fun u => (below f w u).tOdd)
    (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) v plus long
    (fun u hu => by simp only [JointRot.below_of_lt f v u hu,JointRot.below_of_lt f w u (hu.trans lt),and_self])
  rw [hc] at hR hconn
  obtain ⟨q,hq0,hqo,hqoff,hqaff,hqexc⟩ := embed_P D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) v plus long
  exact CorrectedLAdjacentGlue.pairCompat_of_embedding (σ := (·+1)) (jP := 0)
    (t := evenLInitOff w plus-start v plus long) (α := evenLInitAff w plus-startAff v plus long)
    hL hP hR (evenLPieces_covered _ _ _ _ _ _ _ _) hconn hκ
    (fun i hi => embed D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) v plus long i hi)
    ⟨q,hq0,by rw [hqo,regs_fst],hqoff,hqaff,hqexc⟩

/-- After a three, the pieces of the L-correction of the child agree when the word before the run of threes is not
a base word; only the family below the child is used. -/
theorem agree_after_three (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hadj : LAdjacency.LAdjacencyInput D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length)
    (hpre : ¬ IsBase (stripTrailing Digit.three v)) (hdef : EvenLDefined (v++[Digit.three])) (plus elong : Bool) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (v++[Digit.three]) plus elong) κ := by
  let w := v++[Digit.three]
  have st : stripTrailing Digit.three w=stripTrailing Digit.three v := by
    simp only [w,JointRot.stripTrailing_snoc,↓reduceIte]
  have hpw : ¬ IsBase (stripTrailing Digit.three w) := by rw [st]; exact hpre
  have hl : (stripTrailing Digit.three w).length<w.length := by
    rw [st]; exact lt_of_le_of_lt (JointRot.stripTrailing_length_le _ _) (by simp [w])
  obtain ⟨s,hs3,hs⟩ := LTriangle.last_of_not_base Digit.three w hpw
  have hc : decide ((stripTrailing Digit.three w).getLast?=some Digit.three)=false := by rw [hs]; simpa using hs3
  obtain ⟨⟨u1,h1⟩,⟨u2,h2⟩⟩ := JointRot.regs_some _ hpw
  have l1 := JointInduction.regsAt_lt _ u1 (Or.inl h1)
  have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
  have hT := ((hg _ hl).1.2.2.1.2.1 hpw).2.2.2
  have e := LPiecesGeneric.tileAltEven_congr D.S (fun u => (below f (stripTrailing Digit.three w) u).tOdd)
    (fun u => (below f (stripTrailing Digit.three w) u).tEven) (fun u => (below f (stripTrailing Digit.three w) u).aOdd)
    (fun u => (below f (stripTrailing Digit.three w) u).aEven) (fun u => (below f w u).tOdd)
    (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven)
    (fun u => (below f (stripTrailing Digit.three w) u).lEven) (fun u => (below f w u).lEven) _ u1 u2 hc h1 h2
    (by show (below f _ u1).tOdd=(below f w u1).tOdd
        rw [JointRot.below_of_lt f _ _ l1,JointRot.below_of_lt f w u1 (by omega)])
    (by show (below f _ u2).tEven=(below f w u2).tEven
        rw [JointRot.below_of_lt f _ _ l2,JointRot.below_of_lt f w u2 (by omega)])
    (by show (below f _ u1).aOdd=(below f w u1).aOdd
        rw [JointRot.below_of_lt f _ _ l1,JointRot.below_of_lt f w u1 (by omega)])
  exact LPiecesGeneric.evenPs_agree D f w hg plus elong hpw _ (by rw [←e]; exact hT)
    ((hadj hS hA hAB f w hg plus elong).2 hdef hpw)

/-- Each L entry after a three is compatible with the adjacent copy of the odd parent when the word before the run
of threes is not a base word. -/
theorem adjacent_of_nonbase (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hadj : LAdjacency.LAdjacencyInput D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length) (hn : ¬ IsBase (v++[Digit.three]))
    (hpre : ¬ IsBase (stripTrailing Digit.three v)) (plus long : Bool) :
    let w := v++[Digit.three]
    let ps := if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w
    let iL := if long then (if plus then 0 else 3)
      else (if plus then (if W1Odd w then 2 else 3) else (if W1Odd w then 5 else 4))
    let iP := if long then (if plus then 4 else 5) else (if plus then 0 else 1)
    PairCompat ps iL iP :=
  adjacent D hS hA f v hg hn plus long
    (agree_after_three D hS hA hAB hadj f v hg hpre (defined v hn).2 plus false)

/-- The agreement of the pieces of the short even L-correction of `2^(t+1) 3^(k+1)`, of either sign, over a family
good below it (the base part of `LStepAssembly.LPiecesAgreeInput` after a three). -/
def BasePrefixAgreeInput (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (t k : ℕ),
    GoodBelow D f (List.replicate (t+1) Digit.two++List.replicate (k+1) Digit.three).length → ∀ plus : Bool,
      ∃ κ : ℕ → ℤ, PiecesAgree
        (LStepAssembly.evenPs D f (List.replicate (t+1) Digit.two++List.replicate (k+1) Digit.three) plus false) κ

/-- Each L entry after a three is compatible with the adjacent copy of the odd parent. -/
theorem adjacent_all (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hadj : LAdjacency.LAdjacencyInput D)
    (hbase : BasePrefixAgreeInput D) (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length)
    (hn : ¬ IsBase (v++[Digit.three])) (plus long : Bool) :
    let w := v++[Digit.three]
    let ps := if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w
    let iL := if long then (if plus then 0 else 3)
      else (if plus then (if W1Odd w then 2 else 3) else (if W1Odd w then 5 else 4))
    let iP := if long then (if plus then 4 else 5) else (if plus then 0 else 1)
    PairCompat ps iL iP := by
  by_cases hpre : IsBase (stripTrailing Digit.three v)
  · refine adjacent D hS hA f v hg hn plus long ?_
    have ev : stripTrailing Digit.three v++List.replicate (trailingCount Digit.three v) Digit.three=v :=
      JointRot.strip_append_replicate _ _
    have three : ¬ ∀ d ∈ stripTrailing Digit.three v, d=Digit.three := by
      intro h
      apply hn
      refine Or.inr (Or.inl fun d hd => ?_)
      rw [←ev] at hd
      simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at hd
      rcases hd with (hd|⟨-,rfl⟩)|rfl
      · exact h d hd
      · rfl
      · rfl
    rcases hpre with h0|h3|h2
    · exact absurd (by rw [h0]; simp) three
    · exact absurd h3 three
    · have hr : stripTrailing Digit.three v=List.replicate (stripTrailing Digit.three v).length Digit.two :=
        List.eq_replicate_iff.mpr ⟨rfl,h2⟩
      rcases hlen : (stripTrailing Digit.three v).length with _|t
      · exact absurd (by rw [List.eq_nil_of_length_eq_zero hlen]; simp) three
      · have e : v++[Digit.three]=List.replicate (t+1) Digit.two++
            List.replicate (trailingCount Digit.three v+1) Digit.three := by
          conv_lhs => rw [←ev]
          rw [hr,hlen,List.append_assoc,←List.replicate_succ']
        rw [e]
        exact hbase f t _ (by rw [←e]; exact hg) plus
  · exact adjacent_of_nonbase D hS hA hAB hadj f v hg hn hpre plus long

end FLatticePaper.Tiles.CorrectedAdjacentPCompat
