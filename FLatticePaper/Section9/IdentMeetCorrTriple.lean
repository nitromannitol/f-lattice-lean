import FLatticePaper.Section9.IdentMeetCorrOdd
import FLatticePaper.Section9.IdentMeetCorrBase

/-! # The odd L-corrections after `3^(j+1) 2^k` (the proof of Proposition 9.2)

When the prefix of the odd L-correction is `3^(j+1)`, it has no odd register: the bridge is the
zero tile `T_{0/1}` shifted by `oddBridgeShift`, and the first head is exempt at the points of
`A` that lie in the last stem. The stems are copies of the even standard tile of `3^j`, the heads
copies of `T̂_{1/d}`, `d = 2j + 3`. The first head overlaps the last stem: the corner `0` of the
last stem is the point `(1, 1)` of the first head for the sign `-`, and the corner `X + Y + 1 - i`
of the last stem is the point `(3 - d, d - 1)` of the first head for the sign `+`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-- A site of a head of an odd L-correction, off the set `A` of the first head. -/
private theorem oHead_site_gen {f : Word → JSlice} {v u : Word} {plus : Bool} {i : ℕ}
    {s sa x c : Site} (h : (regsAt (Meet.oPre v)).2 = some u)
    (hc : c ∈ (Meet.oHead f v).dom) (hom : c ∉ baseOmit u .H)
    (hA : c ∉ paperStairAltA (2 * ((Meet.oPre v).length : ℤ) + 1))
    (hx : x = s + (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus i)) + c) :
    x ∈ (Meet.cmp s sa (Meet.oHeadL f v plus i)).sites := by
  refine Meet.mem_sites_comp hc hx ?_ (by simpa [Leaf.omit, Meet.oHeadL, regSrc, h] using hom)
  simp only [Meet.oHeadL]
  intro hm
  split_ifs at hm with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨-, rfl⟩ := hcond
    obtain ⟨hA', -⟩ := hm
    apply hA
    have : x - s - (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus 0)) = c := by
      rw [hx]; abel
    rwa [this] at hA'
  · exact hm

/-- The registers of `3^(j+1)`. -/
private theorem regs_threes_succ (j : ℕ) :
    (regsAt (List.replicate (j + 1) Digit.three)).1 = none ∧
      (regsAt (List.replicate (j + 1) Digit.three)).2 = some (List.replicate j Digit.three) := by
  refine ⟨Meet.regsAt_fst_threes _ fun d hd => List.eq_of_mem_replicate hd, ?_⟩
  rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]; rfl

/-- The vector identities inside an L-correction: the coefficients are expanded, both
coordinates by `ring`. -/
local macro "blk_eq" : tactic =>
  `(tactic| (ext <;> simp only [altOff, SurgicalAlt.coeffOff, oddKCoeff, evenKCoeff, Meet.oCB,
    Meet.oHC, LCorrections.oddBridgeShift, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one, zero_add, add_zero] <;>
    ring))

/-- The vector identities inside an odd L-correction after `3^(j+1) 2^k`. -/
local macro "tblk " hp:ident hW:ident htr:ident : tactic =>
  `(tactic| (simp only [Meet.oCB, Meet.oHC, $hW:ident, $htr:ident, $hp:ident]; ext <;>
    simp only [altOff, SurgicalAlt.coeffOff, oddKCoeff, LCorrections.oddBridgeShift, vP1, vP2,
      vQ1, vQ2, texV1Odd, texV1Even, texV2, Meet.parentsAt_threes, Parents.current,
      Parents.combine, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Bool.false_and, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one, zero_add, add_zero,
      Meet.texV1Even_threes] <;> push_cast <;> ring1))

/-- Inside an odd L-correction after `3^(j+1) 2^k` placed in a tile, the stems and the bridge are
joined to the first stem, the heads to the first head, and the first head to the last stem. -/
private theorem oddL_block_triple {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} {t : TileType} {v : Word}
    (plus elong : Bool) (s sa : Site) {j : ℕ}
    (hp : Meet.oPre v = List.replicate (j + 1) Digit.three)
    (hmem : ∀ l ∈ Meet.oddLList f v plus elong, Meet.cmp s sa l ∈ leaves f w t) :
    (∀ jj ≤ Meet.oK v, Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oStemL f v plus jj))) ∧
      Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oBridgeL f v plus)) ∧
      (∀ i < Meet.nh (Meet.oK v) elong, Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oHeadL f v plus 0)) (Meet.cmp s sa (Meet.oHeadL f v plus i))) ∧
      Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oHeadL f v plus 0)) := by
  obtain ⟨r1, r2⟩ := regs_threes_succ j
  have h1 : (regsAt (Meet.oPre v)).1 = none := by rw [hp]; exact r1
  have h2 : (regsAt (Meet.oPre v)).2 = some (List.replicate j Digit.three) := by rw [hp]; exact r2
  have htr : Meet.oTriple v = true := by simp [Meet.oTriple, hp]
  have hW : W1Odd v = false := by
    rw [← JointRot.strip_append_replicate Digit.two v]
    simp only [Meet.oPre] at hp
    rw [hp, Meet.W1Odd_rep2, Meet.W1Odd_threes]
  have hlen : (2 * ((Meet.oPre v).length : ℤ) + 1) = 2 * j + 3 := by
    rw [hp, List.length_replicate]; push_cast; ring
  have dS := Meet.oStem_dom hf h2
  have dB : (Meet.oBridge f v).dom = Standard.zeroTile := by
    simp only [Meet.oBridge, h1, regOdo]; rfl
  have dH : (Meet.oHead f v).dom = PaperAltBase.stairAltF (2 * j + 3) := by
    rw [Meet.oHead_dom hf h2, Meet.altEven_threes]
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners _ qa qb
  have hH : ∀ c : Site, c ∈ PaperAltBase.stairAltF (2 * j + 3) → c ∈ (Meet.oHead f v).dom :=
    fun c hc => dH ▸ hc
  have H0 : ((0 : ℤ), (0 : ℤ)) ∈ (Meet.oHead f v).dom :=
    hH _ (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
  have HX : ((2 * j + 3 : ℤ), (1 : ℤ)) ∈ (Meet.oHead f v).dom :=
    hH _ (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
  have H11 : ((1 : ℤ), (1 : ℤ)) ∈ (Meet.oHead f v).dom :=
    hH _ (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
  have HC : ((-2 * j : ℤ), (2 * j + 2 : ℤ)) ∈ (Meet.oHead f v).dom :=
    hH _ (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
  have om : ∀ c : Site, ((c.1 = 3 → c.2 < 2 * j + 3) ∧ c.1 ≠ -2 * j - 2) → c ∉ baseOmit
      (List.replicate j Digit.three) .H :=
    fun c hc h => by
      rcases Meet.omitH_threes j h with ⟨h', h''⟩ | ⟨h', -⟩
      · have := hc.1 h'; omega
      · exact hc.2 h'
  have hA : ∀ c : Site, ((c.1 = 3 → c.2 < 2 * j + 3) ∧ c.1 ≠ -2 * j - 2) →
      c ∉ paperStairAltA (2 * ((Meet.oPre v).length : ℤ) + 1) := by
    intro c hc h
    rw [hlen] at h
    rcases h with ⟨h', -⟩ | ⟨h', h'', -⟩
    · exact hc.2 (by omega)
    · have := hc.1 h'; omega
  have site := fun {i : ℕ} {x c : Site} (hc : c ∈ (Meet.oHead f v).dom)
      (hcc : (c.1 = 3 → c.2 < 2 * j + 3) ∧ c.1 ≠ -2 * j - 2)
      (hx : x = s + (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus i)) + c) =>
    oHead_site_gen (sa := sa) h2 hc (om c hcc) (hA c hcc) hx
  have mS : ∀ jj ≤ Meet.oK v, Meet.cmp s sa (Meet.oStemL f v plus jj) ∈ leaves f w t :=
    fun jj hj => hmem _ (Meet.mem_oddLList.2 (Or.inl ⟨jj, hj, rfl⟩))
  have mB : Meet.cmp s sa (Meet.oBridgeL f v plus) ∈ leaves f w t :=
    hmem _ (Meet.mem_oddLList.2 (Or.inr (Or.inl rfl)))
  have mH : ∀ i < Meet.nh (Meet.oK v) elong, Meet.cmp s sa (Meet.oHeadL f v plus i) ∈
      leaves f w t :=
    fun i hi => hmem _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have hk : 0 < Meet.nh (Meet.oK v) elong := by cases elong <;> simp [Meet.nh] <;> omega
  -- the stems
  have es : ∀ jj < Meet.oK v, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus jj))
          (Meet.cmp s sa (Meet.oStemL f v plus (jj + 1))) := by
    intro jj hj
    cases plus
    · exact Meet.edge (mS jj (by omega)) (mS (jj + 1) (by omega)) _
        (Meet.oStem_site dS Q1 rfl) (Meet.oStem_site dS QY (by rw [hW]; blk_eq))
    · exact Meet.edge (mS jj (by omega)) (mS (jj + 1) (by omega)) _
        (Meet.oStem_site dS QY rfl) (Meet.oStem_site dS Q1 (by rw [hW]; blk_eq))
  have hs : ∀ jj ≤ Meet.oK v, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oStemL f v plus jj)) := by
    intro jj hj
    induction jj with
    | zero => exact .refl
    | succ jj ih => exact (ih (by omega)).trans (es jj (by omega))
  -- the last stem, the bridge and the first head
  have eb : Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus (Meet.oK v)))
          (Meet.cmp s sa (Meet.oBridgeL f v plus)) := by
    cases plus
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.oStem_site dS QX rfl)
        (Meet.oBridge_site (c := ((0 : ℤ), (2 : ℤ))) dB (by decide) (by tblk hp hW htr))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.oStem_site dS QY rfl)
        (Meet.oBridge_site (c := ((1 : ℤ), (1 : ℤ))) dB (by decide) (by tblk hp hW htr))
  have eh0 : Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus (Meet.oK v)))
          (Meet.cmp s sa (Meet.oHeadL f v plus 0)) := by
    cases plus
    · exact Meet.edge (mS _ le_rfl) (mH 0 hk) _ (Meet.oStem_site dS Q0 rfl)
        (site H11 (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) (by tblk hp hW htr))
    · exact Meet.edge (mS _ le_rfl) (mH 0 hk) _ (Meet.oStem_site dS (QH _ Q0) rfl)
        (site HC (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) (by tblk hp hW htr))
  -- the heads
  have eh : ∀ i, i + 1 < Meet.nh (Meet.oK v) elong → Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oHeadL f v plus i)) (Meet.cmp s sa (Meet.oHeadL f v plus (i + 1))) := by
    intro i hi
    cases plus
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _
        (site H0 (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) rfl)
        (site HX (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) (by tblk hp hW htr))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _
        (site HX (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) rfl)
        (site H0 (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) (by tblk hp hW htr))
  have hh : ∀ i < Meet.nh (Meet.oK v) elong, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oHeadL f v plus 0)) (Meet.cmp s sa (Meet.oHeadL f v plus i)) := by
    intro i hi
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).trans (eh i hi)
  exact ⟨hs, (hs _ le_rfl).trans eb, hh, (hs _ le_rfl).trans eh0⟩

/-- A site of a head of an odd L-correction after `3^(j+1) 2^k`: a point of `T̂_{1/d}` off the
omitted sites and the set `A`. -/
private theorem tHead_site {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v : Word} {j : ℕ} {plus : Bool} {i : ℕ} {s sa x c : Site}
    (hp : Meet.oPre v = List.replicate (j + 1) Digit.three)
    (hc : c ∈ PaperAltBase.stairAltF (2 * j + 3))
    (hcc : (c.1 = 3 → c.2 < 2 * j + 3) ∧ c.1 ≠ -2 * j - 2)
    (hx : x = s + (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus i)) + c) :
    x ∈ (Meet.cmp s sa (Meet.oHeadL f v plus i)).sites := by
  obtain ⟨-, r2⟩ := regs_threes_succ j
  have h2 : (regsAt (Meet.oPre v)).2 = some (List.replicate j Digit.three) := by rw [hp]; exact r2
  have hlen : (2 * ((Meet.oPre v).length : ℤ) + 1) = 2 * j + 3 := by
    rw [hp, List.length_replicate]; push_cast; ring
  refine oHead_site_gen h2 (by rw [Meet.oHead_dom hf h2, Meet.altEven_threes]; exact hc)
    (fun h => ?_) (fun h => ?_) hx
  · rcases Meet.omitH_threes j h with ⟨h', h''⟩ | ⟨h', -⟩
    · have := hcc.1 h'; omega
    · exact hcc.2 h'
  · rw [hlen] at h
    rcases h with ⟨h', -⟩ | ⟨h', h'', -⟩
    · exact hcc.2 (by omega)
    · have := hcc.1 h'; omega

/-- The vector identities of a tile after `3^(j+1) 2^(k+1)`. -/
local macro "tqgeo " hw:ident hv:ident ep:ident ek:ident hW:ident : tactic =>
  `(tactic| (ext <;> simp only [$hw:ident, $hv:ident, $ep:ident, $ek:ident, $hW:ident, q0Off,
    offsetQ0, p0Off, offsetP0, Meet.jSm, Meet.jSp, Meet.aoJ, SurgicalAlt.altP0Coeff, altShifts,
    oddLInitOff, altOff, Meet.qSm, Meet.qSp, SurgicalAlt.coeffOff, oddKCoeff, Meet.oCB, Meet.oHC,
        Meet.nh,
    LCorrections.oddBridgeShift, Meet.W1Odd_rep2, ConnectedAltL.W1Odd_snoc_two, vP1, vP2, vQ1, vQ2,
    texV1Odd, texV1Even, texV2, parentsAt_append_singleton, Meet.parentsAt_rep2,
    Meet.parentsAt_threes, Parents.step, Parents.current, Parents.combine, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg, Bool.false_and, Bool.and_false,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true,
    if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, mul_zero,
    mul_one, zero_add, add_zero, zero_smul, add_tsub_cancel_right] <;> push_cast <;> ring1))

/-- The words, the registers and the prefix of a tile after `3^(j+1) 2^(k+1)`. -/
private theorem tsetup (j k : ℕ) {v w : Word}
    (hv : v = List.replicate (j + 1) Digit.three ++ List.replicate k Digit.two)
    (hw : w = v ++ [Digit.two]) :
    w.dropLast = v ∧ (List.replicate (j + 1) Digit.three).getLast? ≠ some Digit.two ∧
      Meet.oPre v = List.replicate (j + 1) Digit.three ∧ (regsAt w).1 = some v ∧
      (regsAt w).2 = some (List.replicate j Digit.three) ∧ Meet.oTriple v = true ∧
      w.getLast? = some Digit.two := by
  have hpre : (List.replicate (j + 1) Digit.three).getLast? ≠ some Digit.two := by
    rw [List.replicate_succ']; simp
  have ep : Meet.oPre v = List.replicate (j + 1) Digit.three := by
    rw [hv]; exact Meet.stripTrailing_rep _ _ hpre k
  have hrep : ∀ m : ℕ, (regsAt (List.replicate (j + 1) Digit.three ++
      List.replicate m Digit.two)).2 = some (List.replicate j Digit.three) := by
    intro m
    induction m with
    | zero => simpa using (regs_threes_succ j).2
    | succ m ih =>
      rw [show List.replicate (m + 1) Digit.two = List.replicate m Digit.two ++ [Digit.two] from
        List.replicate_succ', ← List.append_assoc, Meet.regsAt_snoc_two_snd, ih]
  refine ⟨by simp [hw], hpre, ep, by rw [hw, JointRot.regsAt_append_singleton]; rfl,
    by rw [hw, Meet.regsAt_snoc_two_snd, hv, hrep], by simp [Meet.oTriple, ep], by simp [hw]⟩

/-- **The leaves of the even standard tile after `3^(j+1) 2^(k+1)` meet.** -/
theorem Meet.meet_Q_triple {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (j k : ℕ) {v w : Word}
    (hv : v = List.replicate (j + 1) Digit.three ++ List.replicate k Digit.two)
    (hw : w = v ++ [Digit.two]) :
    ∀ l ∈ leaves f w .Q, ∀ l' ∈ leaves f w .Q, Relation.ReflTransGen (LeavesMeet f w .Q) l l' := by
  obtain ⟨hvw, hpre, ep', g1, g2, htr, hc⟩ := tsetup j k hv hw
  have ep : stripTrailing Digit.two (List.replicate (j + 1) Digit.three ++
      List.replicate k Digit.two) = List.replicate (j + 1) Digit.three :=
    Meet.stripTrailing_rep _ _ hpre k
  have ek : trailingCount Digit.two (List.replicate (j + 1) Digit.three ++
      List.replicate k Digit.two) = k := Meet.trailingCount_rep _ _ hpre k
  have hW : W1Odd (List.replicate (j + 1) Digit.three) = false := Meet.W1Odd_threes _
  have hL := Meet.leaves_Q_corr f w hc
  rw [hvw, Meet.oddLLeaves_eq, Meet.oddLLeaves_eq] at hL
  have mq : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Meet.qLeaf f w i ∈ leaves f w .Q := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.oddLList f v false false,
      Meet.cmp (Meet.qSm w) (Meet.qAm w) l ∈ leaves f w .Q := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.oddLList f v true false,
      Meet.cmp (Meet.qSp w) (Meet.qAp w) l ∈ leaves f w .Q := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  obtain ⟨sm, bm, hm, lm⟩ := oddL_block_triple hf false false (Meet.qSm w) (Meet.qAm w) ep' hm1
  obtain ⟨sp, bp, hp, lp⟩ := oddL_block_triple hf true false (Meet.qSp w) (Meet.qAp w) ep' hm2
  -- the corners
  obtain ⟨r1, r2⟩ := regs_threes_succ j
  have h2' : (regsAt (Meet.oPre v)).2 = some (List.replicate j Digit.three) := by rw [ep']; exact r2
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners _ qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.oStem_dom hf h2'
  have dB : (Meet.oBridge f v).dom = Standard.zeroTile := by
    simp only [Meet.oBridge, ep', r1, regOdo]; rfl
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners _ sqa sqb
  have mS : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.oddLList f v plus false, Meet.cmp s sa l ∈ leaves f w .Q) →
      Meet.cmp s sa (Meet.oStemL f v plus 0) ∈ leaves f w .Q :=
    fun plus s sa h => h _ (Meet.mem_oddLList.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩))
  have mB1 : Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oBridgeL f v false) ∈ leaves f w .Q :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inl rfl)))
  have hl : 2 * Meet.oK v < Meet.nh (Meet.oK v) false := by simp [Meet.nh]; omega
  have mHl : Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oHeadL f v false (2 * Meet.oK v)) ∈
      leaves f w .Q :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, hl, rfl⟩)))
  have mH0 : Meet.cmp (Meet.qSp w) (Meet.qAp w) (Meet.oHeadL f v true 0) ∈ leaves f w .Q :=
    hm2 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, by simp [Meet.nh]; omega, rfl⟩)))
  -- the edges between the copies and the L-corrections
  have e04 := Meet.edge (mq 0 (by omega)) (mq 4 (by omega)) (q0Off w .p1DPlus + 0)
    (Meet.mem_sites_std hP P0 (by abel) (oP _ _))
    (Meet.mem_sites_std hQ QX (by tqgeo hw hv ep ek hW) (oQ _ _))
  have e4p := Meet.edge (mq 4 (by omega)) (mS true (Meet.qSp w) (Meet.qAp w) hm2)
    (q0Off w .q1Plus + (vQ2 w + (1, 0))) (Meet.mem_sites_std hQ QY (by abel) (oQ _ _))
    (Meet.oStem_site dS SQ1 (by tqgeo hw hv ep ek hW))
  have e35 := Meet.edge (mq 3 (by omega)) (mq 5 (by omega))
    (q0Off w .p1DMinus + vP2 w + (vP1 w + vP2 w + (1, -1) - 0))
    (Meet.mem_sites_std hP (PH _ P0) (by abel) (oP _ _))
    (Meet.mem_sites_std hQ (QH _ QX) (by tqgeo hw hv ep ek hW) (oQ _ _))
  have em5 := Meet.edge (mS false (Meet.qSm w) (Meet.qAm w) hm1) (mq 5 (by omega))
    (q0Off w .q1Minus + ((1, 0) : Site)) (Meet.oStem_site dS SQY (by tqgeo hw hv ep ek hW))
    (Meet.mem_sites_std hQ Q1 (by abel) (oQ _ _))
  have eb0 := Meet.edge mB1 (mq 0 (by omega))
    (q0Off w .p1DPlus + (vP1 w + vP2 w + (1, -1) - ((1, 0) : Site)))
    (Meet.oBridge_site (c := ((1 : ℤ), (0 : ℤ))) dB (by decide)
      (by rw [htr]; tqgeo hw hv ep ek hW))
    (Meet.mem_sites_std hP (PH _ P1) (by abel) (oP _ _))
  have ehh := Meet.edge mHl mH0 _
    (tHead_site (c := ((0 : ℤ), (0 : ℤ))) hf ep'
      (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
      (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) rfl)
    (tHead_site (c := ((2 * j + 3 : ℤ), (1 : ℤ))) hf ep'
      (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
      (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) (by tqgeo hw hv ep ek hW))
  -- every leaf is joined to the first copy
  have toM : Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.qLeaf f w 0)
      (Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oStemL f v false 0)) :=
    (Meet.chain_symm eb0).trans (Meet.chain_symm bm)
  refine Meet.meet_of_hub (Meet.qLeaf f w 0) fun l hl' => ?_
  rw [hL] at hl'
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with (((rfl | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩) | (rfl | rfl | rfl))
  · exact .refl
  · rcases Meet.mem_oddLList.1 hl' with ⟨jj, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toM.trans (sm jj hj)
    · exact toM.trans bm
    · exact toM.trans (lm.trans (hm i hi))
  · rcases Meet.mem_oddLList.1 hl' with ⟨jj, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e04.trans (e4p.trans (sp jj hj))
    · exact e04.trans (e4p.trans bp)
    · exact toM.trans (lm.trans ((hm _ hl).trans (ehh.trans (hp i hi))))
  · exact (toM.trans em5).trans (Meet.chain_symm e35)
  · exact e04
  · exact toM.trans em5

/-- **The leaves of the odd alternate tile after `3^(j+1) 2^(k+1)` meet.** -/
theorem Meet.meet_J_triple {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (j k : ℕ) {v w : Word}
    (hv : v = List.replicate (j + 1) Digit.three ++ List.replicate k Digit.two)
    (hw : w = v ++ [Digit.two]) :
    ∀ l ∈ leaves f w .J, ∀ l' ∈ leaves f w .J, Relation.ReflTransGen (LeavesMeet f w .J) l l' := by
  obtain ⟨hvw, hpre, ep', g1, g2, htr, hc⟩ := tsetup j k hv hw
  have ep : stripTrailing Digit.two (List.replicate (j + 1) Digit.three ++
      List.replicate k Digit.two) = List.replicate (j + 1) Digit.three :=
    Meet.stripTrailing_rep _ _ hpre k
  have ek : trailingCount Digit.two (List.replicate (j + 1) Digit.three ++
      List.replicate k Digit.two) = k := Meet.trailingCount_rep _ _ hpre k
  have hW : W1Odd (List.replicate (j + 1) Digit.three) = false := Meet.W1Odd_threes _
  have hL := Meet.leaves_J_corr f w hc
  rw [hvw, Meet.oddLLeaves_eq, Meet.oddLLeaves_eq] at hL
  have mq : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Meet.jLeaf f w i ∈ leaves f w .J := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.oddLList f v false true,
      Meet.cmp (Meet.jSm w) (Meet.jAm w) l ∈ leaves f w .J := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.oddLList f v true true,
      Meet.cmp (Meet.jSp w) (Meet.jAp w) l ∈ leaves f w .J := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  obtain ⟨sm, bm, hm, lm⟩ := oddL_block_triple hf false true (Meet.jSm w) (Meet.jAm w) ep' hm1
  obtain ⟨sp, bp, hp, lp⟩ := oddL_block_triple hf true true (Meet.jSp w) (Meet.jAp w) ep' hm2
  -- the corners
  obtain ⟨r1, r2⟩ := regs_threes_succ j
  have h2' : (regsAt (Meet.oPre v)).2 = some (List.replicate j Digit.three) := by rw [ep']; exact r2
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners _ qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.oStem_dom hf h2'
  have dB : (Meet.oBridge f v).dom = Standard.zeroTile := by
    simp only [Meet.oBridge, ep', r1, regOdo]; rfl
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners _ sqa sqb
  have mS : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.oddLList f v plus true, Meet.cmp s sa l ∈ leaves f w .J) →
      Meet.cmp s sa (Meet.oStemL f v plus 0) ∈ leaves f w .J :=
    fun plus s sa h => h _ (Meet.mem_oddLList.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩))
  have mB1 : Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oBridgeL f v false) ∈ leaves f w .J :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inl rfl)))
  have hl : 2 * Meet.oK v + 1 < Meet.nh (Meet.oK v) true := by simp [Meet.nh]; omega
  have mHl : Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oHeadL f v false (2 * Meet.oK v + 1)) ∈
      leaves f w .J :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, hl, rfl⟩)))
  have mH0 : Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oHeadL f v true 0) ∈ leaves f w .J :=
    hm2 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, by simp [Meet.nh], rfl⟩)))
  -- the edges between the copies and the L-corrections
  have e04 := Meet.edge (mq 0 (by omega)) (mq 4 (by omega)) (Meet.aoJ w .dsP1Plus + 0)
    (Meet.mem_sites_std hP P0 (by abel) (oP _ _))
    (Meet.mem_sites_std hQ QX (by tqgeo hw hv ep ek hW) (oQ _ _))
  have e4p := Meet.edge (mq 4 (by omega)) (mS true _ _ hm2)
    (Meet.aoJ w .q1Plus + (vQ2 w + (1, 0))) (Meet.mem_sites_std hQ QY (by abel) (oQ _ _))
    (Meet.oStem_site dS SQ1 (by tqgeo hw hv ep ek hW))
  have e35 := Meet.edge (mq 3 (by omega)) (mq 5 (by omega))
    (Meet.aoJ w .dsP1Minus + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1 +
      (vP1 w + vP2 w + (1, -1) - 0))
    (Meet.mem_sites_std hP (PH _ P0) (by abel) (oP _ _))
    (Meet.mem_sites_std hQ (QH _ QX) (by tqgeo hw hv ep ek hW) (oQ _ _))
  have em5 := Meet.edge (mS false _ _ hm1) (mq 5 (by omega))
    (Meet.aoJ w .q1Minus + ((1, 0) : Site)) (Meet.oStem_site dS SQY (by tqgeo hw hv ep ek hW))
    (Meet.mem_sites_std hQ Q1 (by abel) (oQ _ _))
  have ehh := Meet.edge mHl mH0 _
    (tHead_site (c := ((0 : ℤ), (0 : ℤ))) hf ep'
      (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
      (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) rfl)
    (tHead_site (c := ((2 * j + 3 : ℤ), (1 : ℤ))) hf ep'
      (by simp [PaperAltBase.stairAltF, PaperAltBase.boxF]; omega)
      (by refine ⟨fun h => ?_, ?_⟩ <;> simp at * <;> omega) (by tqgeo hw hv ep ek hW))
  -- every leaf is joined to the first copy
  have toP := e04.trans (e4p.trans lp)
  have toM : Relation.ReflTransGen (LeavesMeet f w .J) (Meet.jLeaf f w 0)
      (Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oStemL f v false 0)) :=
    toP.trans ((Meet.chain_symm ehh).trans ((Meet.chain_symm (hm _ hl)).trans (Meet.chain_symm lm)))
  refine Meet.meet_of_hub (Meet.jLeaf f w 0) fun l hl' => ?_
  rw [hL] at hl'
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with (((rfl | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩) | (rfl | rfl | rfl))
  · exact .refl
  · rcases Meet.mem_oddLList.1 hl' with ⟨jj, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toM.trans (sm jj hj)
    · exact toM.trans bm
    · exact toM.trans (lm.trans (hm i hi))
  · rcases Meet.mem_oddLList.1 hl' with ⟨jj, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e04.trans (e4p.trans (sp jj hj))
    · exact e04.trans (e4p.trans bp)
    · exact toP.trans (hp i hi)
  · exact (toM.trans em5).trans (Meet.chain_symm e35)
  · exact e04
  · exact toM.trans em5

end FLatticePaper.Section9.Ident
