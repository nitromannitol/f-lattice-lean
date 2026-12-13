import FLatticePaper.Tiles.LSepEven
import FLatticePaper.Tiles.LRotTransfer
import FLatticePaper.Tiles.AltSevenFamily

/-! # The direct separations of the L pieces, from the family

The odd L-corrections: two stems at least two apart, an early stem and the bridge, an early stem and a head (`lo_direct`). The even
L-corrections: the last stem and a later head, the bridge and a later head, two heads at least two apart (`le_direct`), with the
prefixes `2^j 1` from the named premise `LAdjacency.LAdjacencyBaseHeadsInput` except for the last stem (`sepE_SkHi_fam`). The pieces
are read off the chain and triangle form of the decomposition, their domains from the family. -/

namespace FLatticePaper.Tiles.LAdjacencyDirect

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase stateAt oddTile evenTile)
open FLatticePaper.Tiles.SurgicalWeak (regOdo regsAt)
open FLatticePaper.Tiles.SiteInduction (InH tCo tOf)
open FLatticePaper.Tiles.SurgicalAltTiles (altOddTile altEvenTile)
open FLatticePaper.Tiles.ConnectedAltL (oStemPos oHeadPos eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos oAffAt oStemC oBridgeC oHeadC eBridgePos eAffAt eStemC eBridgeC eHeadC)
open FLatticePaper.Tiles.LSepOdd (tCo_altOff)
open FLatticePaper.Tiles.LSepEven (tCo_pair)

theorem le_SkHi_fam (np i : ℤ) (h1 : 0 ≤ np) (hi : 1 ≤ i) :
    0 ≤ 2*i*np^2 + 8*i*np + 7*i - 2*np - 5 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

set_option maxHeartbeats 400000 in
theorem sepE_SkHi_fam (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.one])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hqv : (parentsAt v).even.num = 1 ∧ (parentsAt v).even.den = 1) (hdp : (parentsAt v).odd.den = (parentsAt v).odd.num + 1)
    (hWv : W1Odd v = false)
    (i : ℕ) (hi : 1 ≤ i) (x : Site)
    (hS : 1 - tOf (SiteInduction.curO v) ≤ tCo (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) ∧ tCo (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) ≤ (SiteInduction.curO v).den + (SiteInduction.curO v).num - 1)
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i)) : False := by
  have hW : W1Odd w = !W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_one]
  have hP := HorizontalStep.par_one v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = false := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  rw [AltShiftGeom.tCo_sub] at hS hH
  simp only [eStemPos, eHeadPos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at hS hH
  rw [hpre] at hlast
  simp only [hlast] at hS hH
  rw [hW] at hS hH
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · exact absurd h (by rw [hWv]; decide)
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true,
        Bool.not_false] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      obtain ⟨hn, hd⟩ := hqv
      subst hn hd hdp
      have mg := le_SkHi_fam np (i : ℤ) hp1 (by exact_mod_cast hi)
      nlinarith [mg]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true,
        Bool.not_false] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      obtain ⟨hn, hd⟩ := hqv
      subst hn hd hdp
      have mg := le_SkHi_fam np (i : ℤ) hp1 (by exact_mod_cast hi)
      nlinarith [mg]


/-! ### The chain and triangle forms, and the domains -/

theorem oddPs_chain (D : JointData) (f : Word → JSlice) (w : Word) (plus elong : Bool)
    (hpre : ¬ IsBase (stripTrailing Digit.two w)) (u1 u2 : Word) (h1 : (regsAt (stripTrailing Digit.two w)).1 = some u1) (h2 : (regsAt (stripTrailing Digit.two w)).2 = some u2)
    (lw1 : u1.length < w.length) (lw2 : u2.length < w.length) :
    LStepAssembly.oddPs D f w plus elong = LAgree.chainTri (f u2).tEven (f u2).aEven
      (stdPiece (f u1).tOdd (oBridgePos w plus) (oAffAt w plus (oBridgeC w plus))) (trailingCount Digit.two w)
      (2 * (trailingCount Digit.two w + 1) - (if elong then 0 else 1)) (oStemPos w plus)
      (fun j => oAffAt w plus (oStemC w plus j)) (oHeadPos w plus) (fun m => oAffAt w plus (oHeadC w plus m)) := by
  have hreg := LTriangle.not_all _ hpre Digit.three (Or.inl rfl)
  show oddLPieces _ _ _ _ _ w plus elong = _
  rw [TileHalfTurnL.oLP_eq _ _ _ _ _ w plus elong hreg]
  simp only [h1, h2, regOdo, JointRot.below_of_lt f w u1 lw1, JointRot.below_of_lt f w u2 lw2]
  rfl

theorem evenPs_chain (D : JointData) (f : Word → JSlice) (w : Word) (plus elong : Bool)
    (hpre : ¬ IsBase (stripTrailing Digit.three w)) (u1 u2 : Word) (h1 : (regsAt (stripTrailing Digit.three w)).1 = some u1) (h2 : (regsAt (stripTrailing Digit.three w)).2 = some u2)
    (lw1 : u1.length < w.length) (lw2 : u2.length < w.length) :
    LStepAssembly.evenPs D f w plus elong = LAgree.chainTri (f u1).tOdd (f u1).aOdd
      (stdPiece (f u2).tEven (eBridgePos w plus) (eAffAt w plus (eBridgeC w plus))) (trailingCount Digit.three w)
      (2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)) (eStemPos w plus)
      (fun j => eAffAt w plus (eStemC w plus j)) (eHeadPos w plus) (fun m => eAffAt w plus (eHeadC w plus m)) := by
  have hreg := LTriangle.not_all _ hpre Digit.two (Or.inr rfl)
  show evenLPieces _ _ _ _ _ w plus elong = _
  rw [TileHalfTurnL.eLP_eq _ _ _ _ _ w plus elong hreg]
  simp only [h1, h2, regOdo, JointRot.below_of_lt f w u1 lw1, JointRot.below_of_lt f w u2 lw2]
  rfl

theorem aEven_dom (D : JointData) (hAB : PaperAltBdry D) (f : Word → JSlice) (n : ℕ) (hg : GoodBelow D f n) (u : Word)
    (hu : u.length < n) : (f u).aEven.dom = altEvenTile AltRotStep.B u := by
  rw [(hg u hu).1.2.2.1.2.2.2.2.2.2.2.2.2.2.2, (hAB u).2]

theorem aOdd_dom (D : JointData) (hAB : PaperAltBdry D) (f : Word → JSlice) (n : ℕ) (hg : GoodBelow D f n) (u : Word)
    (hu : u.length < n) : (f u).aOdd.dom = altOddTile AltRotStep.B u := by
  rw [(hg u hu).1.2.2.1.2.2.2.2.2.2.2.2.2.2.1, (hAB u).1]

/-! ### The odd L-corrections -/

set_option maxHeartbeats 400000 in
/-- **The direct separations of the odd L pieces**: stems at least two apart, an early stem and the bridge, an early stem and a
head. -/
theorem lo_direct (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length) (plus elong : Bool)
    (hpre : ¬ IsBase (stripTrailing Digit.two w)) (i j : ℕ) (p q : Piece) (hik : i < trailingCount Digit.two w)
    (hss : j ≤ trailingCount Digit.two w → i + 2 ≤ j) (hij : i < j)
    (hp : (LStepAssembly.oddPs D f w plus elong)[i]? = some p) (hq : (LStepAssembly.oddPs D f w plus elong)[j]? = some q)
    (x : Site) (hx1 : x ∈ p.placed) (hx2 : x ∈ q.placed) : False := by
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some _ hpre
  have l1 := JointInduction.regsAt_lt _ u1 (Or.inl h1)
  have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
  have lp := JointRot.stripTrailing_length_le Digit.two w
  have lw1 : u1.length < w.length := by omega
  have lw2 : u2.length < w.length := by omega
  rw [oddPs_chain D f w plus elong hpre u1 u2 h1 h2 lw1 lw2] at hp hq
  obtain ⟨-, -, h3, h4, -, -, -⟩ := AltPieces.parents_facts hpre
  have hqf : 1 ≤ (parentsAt (stripTrailing Digit.two w)).even.num ∧ (parentsAt (stripTrailing Digit.two w)).even.num + 1 ≤ (parentsAt (stripTrailing Digit.two w)).even.den := ⟨h3, by omega⟩
  have hqq : (parentsAt (stripTrailing Digit.two w)).even = StandardClause.fracEven u2 := (WeakStepAssembly.regsAt_parents _).2 u2 h2
  have htQ : (stateAt (stripTrailing Digit.two w)).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles _).2.2.1 u2 h2
  have htP : (stateAt (stripTrailing Digit.two w)).tOdd = oddTile u1 := (WeakStepPaper.regsAt_tiles _).1 u1 h1
  obtain ⟨-, hdQ, -, -⟩ := AltSevenFamily.regEven_data D hS hA f _ hg u2 lw2
  obtain ⟨-, hdP, -, -⟩ := AltSevenFamily.regOdd_data D hS hA f _ hg u1 lw1
  have hdH := aEven_dom D hAB f _ hg u2 lw2
  rw [LAgree.get_stem _ _ _ _ _ _ _ _ _ _ (by omega), Option.some.injEq] at hp
  subst hp
  have hSi : InH (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus i) := by
    have e := (LTransport.mem_placed_std _ _ _ x).1 hx1
    rw [hdQ, ← htQ] at e
    exact (AltGlueOdd.mem_tEven_iff hpre _).1 e
  have bS := LSepBounds.std_bounds _ hqf _ hSi
  rcases lt_trichotomy j (trailingCount Digit.two w + 1) with hj | hj | hj
  · rw [LAgree.get_stem _ _ _ _ _ _ _ _ _ _ (by omega), Option.some.injEq] at hq
    subst hq
    have hSj : InH (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) := by
      have e := (LTransport.mem_placed_std _ _ _ x).1 hx2
      rw [hdQ, ← htQ] at e
      exact (AltGlueOdd.mem_tEven_iff hpre _).1 e
    have bS2 := LSepBounds.std_bounds _ hqf _ hSj
    exact LSepOdd.sepO_SS2_core w plus hpre i j (hss (by omega)) x ⟨bS.1, bS.2.1⟩ ⟨bS2.1, bS2.2.1⟩
  · subst hj
    rw [LAgree.get_bridge, Option.some.injEq] at hq
    subst hq
    have hB : InH (parentsAt (stripTrailing Digit.two w)).odd (x - oBridgePos w plus) := by
      have e := (LTransport.mem_placed_std _ _ _ x).1 hx2
      rw [hdP, ← htP] at e
      exact (AltGlueOdd.mem_tOdd_iff hpre _).1 e
    exact LSepOdd.sepO_SjB_core w plus hpre i hik x ⟨bS.1, bS.2.1⟩ hB
  · obtain ⟨m, rfl⟩ : ∃ m, j = trailingCount Digit.two w + 2 + m := ⟨j - (trailingCount Digit.two w + 2), by omega⟩
    rw [LAgree.get_head] at hq
    by_cases hm : m < 2 * (trailingCount Digit.two w + 1) - (if elong then 0 else 1)
    · rw [if_pos hm, Option.some.injEq] at hq
      subst hq
      have hH := (LTransport.mem_placed_std _ _ _ x).1 hx2
      rw [hdH] at hH
      have bH := LSepBounds.altEven_bounds u2 _ hH
      rw [show SiteInduction.curE u2 = (parentsAt (stripTrailing Digit.two w)).even from hqq.symm] at bH
      exact LSepOdd.sepO_SjH_core w plus hpre i m hik x ⟨bS.1, bS.2.1⟩ ⟨bH.2, bH.1⟩
    · rw [if_neg hm] at hq; exact absurd hq (by simp)

/-! ### The even L-corrections -/

theorem twos_par (v : Word) (h : ∀ d ∈ v, d = Digit.two) :
    ((parentsAt v).even.num = 1 ∧ (parentsAt v).even.den = 1) ∧ (parentsAt v).odd.den = (parentsAt v).odd.num + 1 := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨⟨rfl, rfl⟩, rfl⟩
  | append_singleton u d ih =>
    have hd : d = Digit.two := h d (by simp)
    subst hd
    obtain ⟨⟨e1, e2⟩, e3⟩ := ih (fun e he => h e (by simp [he]))
    rw [(HorizontalStep.par_two u).1, (HorizontalStep.par_two u).2]
    simp only [Parents.current, Parents.combine]
    omega

theorem twos_W1Odd (v : Word) (h : ∀ d ∈ v, d = Digit.two) : W1Odd v = false := by
  obtain ⟨⟨e1, e2⟩, e3⟩ := twos_par v h
  have hdet := H3Data.eps_det v
  rw [e1, e2, e3] at hdet
  show (phase v == 1) = false
  split_ifs at hdet with hph
  · omega
  · simpa using hph

theorem even_q (v : Word) (h : ¬ ∀ d ∈ v, d = Digit.two) :
    1 ≤ (parentsAt v).even.num ∧ (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den := by
  have a := ParentInterior.even_inner_of_not_twos v h
  have b := (parentsAt_valid v).even_parity
  unfold Fraction.Even at b
  unfold ParentInterior.Inner01 at a
  omega

theorem fam_of (P v : Word) (hvs : P = v ++ [Digit.one]) (hv2 : ∀ d ∈ v, d = Digit.two) :
    ∃ j0 : ℕ, P = List.replicate j0 Digit.two ++ [Digit.one] :=
  ⟨v.length, by rw [hvs, ← List.eq_replicate_iff.2 ⟨rfl, hv2⟩]⟩

theorem base_of (P v : Word) (hvs : P = v ++ [Digit.two]) (hv2 : ∀ d ∈ v, d = Digit.two) : IsBase P := by
  refine Or.inr (Or.inr ?_)
  rw [hvs]
  intro d hd
  rcases List.mem_append.1 hd with h | h
  · exact hv2 d h
  · simpa using h

theorem stem_eq {RS RH : PartialOdometer} {B : Piece} {k nh : ℕ} {offS affS offH affH : ℕ → Site} (j : ℕ) (hj : j ≤ k)
    (p : Piece) (h : (LAgree.chainTri RS RH B k nh offS affS offH affH)[j]? = some p) : p = stdPiece RS (offS j) (affS j) := by
  rw [LAgree.get_stem _ _ _ _ _ _ _ _ _ _ hj, Option.some.injEq] at h
  exact h.symm

theorem bridge_eq {RS RH : PartialOdometer} {B : Piece} {k nh : ℕ} {offS affS offH affH : ℕ → Site} (p : Piece)
    (h : (LAgree.chainTri RS RH B k nh offS affS offH affH)[k + 1]? = some p) : p = B := by
  rw [LAgree.get_bridge, Option.some.injEq] at h
  exact h.symm

theorem head_eq {RS RH : PartialOdometer} {B : Piece} {k nh : ℕ} {offS affS offH affH : ℕ → Site} (m : ℕ) (q : Piece)
    (h : (LAgree.chainTri RS RH B k nh offS affS offH affH)[k + 2 + m]? = some q) : q = stdPiece RH (offH m) (affH m) := by
  rw [LAgree.get_head] at h
  by_cases hm : m < nh
  · rw [if_pos hm, Option.some.injEq] at h
    exact h.symm
  · rw [if_neg hm] at h
    exact absurd h (by simp)

theorem head_bounds (D : JointData) (hAB : PaperAltBdry D) (f : Word → JSlice) (n : ℕ) (hg : GoodBelow D f n) (v : Word)
    (hv : v.length < n) {RS : PartialOdometer} {B : Piece} {k nh : ℕ} {offS affS offH affH : ℕ → Site} (m : ℕ) (q : Piece)
    (hq : (LAgree.chainTri RS (f v).aOdd B k nh offS affS offH affH)[k + 2 + m]? = some q) (x : Site) (hx : x ∈ q.placed) :
    tCo (SiteInduction.curO v) (x - offH m) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) -
        2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - offH m) := by
  rw [head_eq m q hq] at hx
  have e := (LTransport.mem_placed_std _ _ _ x).1 hx
  rw [aOdd_dom D hAB f n hg v hv] at e
  exact LSepBounds.altOdd_bounds v _ e

set_option maxHeartbeats 400000 in
/-- **The direct separations of the even L pieces**: the last stem and a later head, the bridge and a later head, two heads at
least two apart. -/
theorem le_direct (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hbh : LAdjacency.LAdjacencyBaseHeadsInput D) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (plus elong : Bool) (hdef : EvenLDefined w) (hpre : ¬ IsBase (stripTrailing Digit.three w)) (i j : ℕ) (p q : Piece)
    (hki : trailingCount Digit.three w ≤ i) (hij : i + 2 ≤ j) (hj3 : trailingCount Digit.three w + 3 ≤ j)
    (hp : (LStepAssembly.evenPs D f w plus elong)[i]? = some p) (hq : (LStepAssembly.evenPs D f w plus elong)[j]? = some q)
    (x : Site) (hx1 : x ∈ p.placed) (hx2 : x ∈ q.placed) : False := by
  obtain ⟨v, s, k0, hs, hwv⟩ := hdef
  have hdef' : EvenLDefined w := ⟨v, s, k0, hs, hwv⟩
  have hs' : s = Digit.one ∨ s = Digit.two := by
    cases s with
    | one => exact Or.inl rfl
    | two => exact Or.inr rfl
    | three => exact absurd rfl hs
  have hvs : (stripTrailing Digit.three w) = v ++ [s] := by rw [hwv]; exact JointRot.strip_of_defined _ _ hs v k0
  have hbase : (∃ j0 : ℕ, (stripTrailing Digit.three w) = List.replicate j0 Digit.two ++ [Digit.one]) → trailingCount Digit.three w + 1 ≤ i → False :=
    fun hfam hi => hbh hS hA hAB f w hg plus elong hdef' hfam i j p q (by unfold LAdjacency.BaseHeadPair; omega) hp hq x hx1 hx2
  have hlen : (v ++ [s]).length ≤ w.length := by rw [← hvs]; exact JointRot.stripTrailing_length_le _ _
  have hvlen : v.length < w.length := by simp at hlen; omega
  have h1 : (regsAt (stripTrailing Digit.three w)).1 = some v := by
    rw [hvs, WeakStepPaper.regsAt_snoc]; rcases hs' with rfl | rfl <;> rfl
  obtain ⟨-, ⟨u2, h2⟩⟩ := JointRot.regs_some _ hpre
  have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
  have lp := JointRot.stripTrailing_length_le Digit.three w
  have lw2 : u2.length < w.length := by omega
  rw [evenPs_chain D f w plus elong hpre v u2 h1 h2 hvlen lw2] at hp hq
  have htP : (stateAt (stripTrailing Digit.three w)).tOdd = oddTile v := (WeakStepPaper.regsAt_tiles _).1 v h1
  have htQ : (stateAt (stripTrailing Digit.three w)).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles _).2.2.1 u2 h2
  obtain ⟨-, hdP, -, -⟩ := AltSevenFamily.regOdd_data D hS hA f _ hg v hvlen
  obtain ⟨-, hdQ, -, -⟩ := AltSevenFamily.regEven_data D hS hA f _ hg u2 lw2
  have hPo : (parentsAt (stripTrailing Digit.three w)).odd = SiteInduction.curO v := by
    rw [hvs]
    rcases hs' with rfl | rfl
    · exact (HorizontalStep.par_one v).1
    · exact (HorizontalStep.par_two v).1
  obtain ⟨f1, f2, -, -, -, -, -⟩ := AltPieces.parents_facts hpre
  rw [hPo] at f1 f2
  have hfO : 1 ≤ (SiteInduction.curO v).num ∧ (SiteInduction.curO v).num + 1 ≤ (SiteInduction.curO v).den := ⟨f1, by omega⟩
  have hp1 : 0 ≤ (parentsAt v).odd.num := (parentsAt_valid v).odd_bounds.2.1
  have hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den := by
    have a := (parentsAt_valid v).odd_bounds.2.2
    have b := (parentsAt_valid v).odd_parity
    unfold Fraction.Odd at b
    omega
  -- the later piece is a head `m ≥ 1`
  obtain ⟨m, rfl⟩ : ∃ m, j = trailingCount Digit.three w + 2 + m := ⟨j - (trailingCount Digit.three w + 2), by omega⟩
  have hH2 := head_bounds D hAB f _ hg v hvlen m q hq x hx2
  rcases Nat.lt_or_ge i (trailingCount Digit.three w + 1) with hi | hi
  · -- the last stem
    obtain rfl : i = trailingCount Digit.three w := by omega
    have hp' := stem_eq _ le_rfl p hp
    subst hp'
    have hSx : InH (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) := by
      have e := (LTransport.mem_placed_std _ _ _ x).1 hx1
      rw [hdP, ← htP] at e
      rw [← hPo]
      exact (AltGlueOdd.mem_tOdd_iff hpre _).1 e
    have bS := LSepBounds.std_bounds _ hfO _ hSx
    by_cases hv2 : ∀ d ∈ v, d = Digit.two
    · rcases hs' with rfl | rfl
      · exact sepE_SkHi_fam w v plus hvs hp1 hp2 (twos_par v hv2).1 (twos_par v hv2).2 (twos_W1Odd v hv2) m (by omega) x
          ⟨bS.1, bS.2.1⟩ hH2
      · exact hpre (base_of _ v hvs hv2)
    · obtain ⟨hq1, hq2⟩ := even_q v hv2
      rcases hs' with rfl | rfl
      · exact LSepEven.sepE_SkHi_one w v plus hvs hp1 hp2 hq1 hq2 m (by omega) x ⟨bS.1, bS.2.1⟩ hH2
      · exact LSepEven.sepE_SkHi_two w v plus hvs hp1 hp2 hq1 hq2 m (by omega) x ⟨bS.1, bS.2.1⟩ hH2
  by_cases hv2 : ∀ d ∈ v, d = Digit.two
  · rcases hs' with rfl | rfl
    · exact hbase (fam_of _ v hvs hv2) (by omega)
    · exact hpre (base_of _ v hvs hv2)
  obtain ⟨hq1, hq2⟩ := even_q v hv2
  rcases Nat.lt_or_ge i (trailingCount Digit.three w + 2) with hi2 | hi2
  · -- the bridge
    obtain rfl : i = trailingCount Digit.three w + 1 := by omega
    have hp' := bridge_eq p hp
    subst hp'
    have hB : InH (parentsAt (stripTrailing Digit.three w)).even (x - eBridgePos w plus) := by
      have e := (LTransport.mem_placed_std _ _ _ x).1 hx1
      rw [hdQ, ← htQ] at e
      exact (AltGlueOdd.mem_tEven_iff hpre _).1 e
    rcases hs' with rfl | rfl
    · exact LSepEven.sepE_BHi_one w v plus hvs hp1 hp2 hq1 hq2 m (by omega) x hB hH2
    · exact LSepEven.sepE_BHi_two w v plus hvs hp1 hp2 hq1 hq2 m (by omega) x hB hH2
  · -- two heads
    obtain ⟨m0, rfl⟩ : ∃ m0, i = trailingCount Digit.three w + 2 + m0 := ⟨i - (trailingCount Digit.three w + 2), by omega⟩
    have hH1 := head_bounds D hAB f _ hg v hvlen m0 p hp x hx1
    rcases hs' with rfl | rfl
    · exact LSepEven.sepE_HH2_one w v plus hvs hp1 hp2 hq1 hq2 m0 m (by omega) x hH1 hH2
    · exact LSepEven.sepE_HH2_two w v plus hvs hp1 hp2 hq1 hq2 m0 m (by omega) x hH1 hH2

end FLatticePaper.Tiles.LAdjacencyDirect
