import FLatticePaper.Tiles.CorrectedHeadHeights
import FLatticePaper.Tiles.CorrectedTriple

/-! # The two L entries at a base head register: one difference on the head columns

For a word `v` whose prefix `stemPrefix v = w₀ s` has a base word `w₀` (`[]`, `2^t`, `3^(t+1)`), the heads of both L-corrections
of `v` are copies of the base alternate tile `T̂(w₀)` placed along one column of step `b = v_{p,2} + v_{q,2}` of `w₀`. Two
consecutive copies meet, and a copy meets no copy two or more steps away. With the normalization of the heads
(`CorrectedHeadHeights.normalized`) and `AlternatePeriodComparison.two_columns`, the two outer L odometers differ by one
constant at every point of a positive and a negative head. This is the base counterpart of `CorrectedHeadHeights.head_difference`
(whose two-polygon facts are replaced by the explicit base tiles). -/

namespace FLatticePaper.Tiles.CorrectedBaseHeads

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadColumn CorrectedHeadHeights
open FLatticePaper.Tiles.LCorrecProps (altOddT)

/-! ### The base alternate tiles along the column -/

theorem step_twos (t : ℕ) :
    vP2 (List.replicate t Digit.two) + vQ2 (List.replicate t Digit.two) = ((-1 : ℤ), 2 * (t : ℤ) + 3) := by
  simp only [vP2, vQ2, CorrectedTriple.parents_twos, texV2]
  ext <;> simp
  ring

theorem step_threes (j : ℕ) :
    vP2 (List.replicate (j + 1) Digit.three) + vQ2 (List.replicate (j + 1) Digit.three) =
      (-(2 * (j : ℤ) + 3), 2 * (j : ℤ) + 5) := by
  simp only [vP2, vQ2, CorrectedTriple.parents_threes, texV2]
  ext <;> simp <;> ring

/-- Two consecutive copies of a base alternate tile along the column meet. -/
theorem meet_base (u : Word) (hb : IsBase u) :
    ∃ c : Site, c ∈ altOddT u ∧ c + (vP2 u + vQ2 u) ∈ altOddT u := by
  rcases CorrectedTriple.base_cases u hb with ⟨t, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [CorrectedTriple.alt_twos]
      simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · rw [step_twos, CorrectedTriple.alt_twos]
      simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
  · refine ⟨((1 : ℤ), (0 : ℤ)), ?_, ?_⟩
    · rw [CorrectedTriple.alt_threes]
      simp [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · rw [step_threes, CorrectedTriple.alt_threes]
      simp [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega

/-- A copy of a base alternate tile meets no copy two or more steps away along the column. -/
theorem far_base (u : Word) (hb : IsBase u) (n : ℕ) (hn : 2 ≤ n) (y : Site) (h1 : y ∈ altOddT u)
    (h2 : y + (n : ℤ) • (vP2 u + vQ2 u) ∈ altOddT u) : False := by
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨x, z⟩ := y
  rcases CorrectedTriple.base_cases u hb with ⟨t, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (n : ℤ) * (2 * (t : ℤ) + 3) := ⟨_, rfl⟩
    have hN2 : 2 * (2 * (t : ℤ) + 3) ≤ N := by rw [hN]; nlinarith
    have e : (x, z) + (n : ℤ) • (vP2 (List.replicate t Digit.two) + vQ2 (List.replicate t Digit.two)) =
        (x - n, z + N) := by
      rw [step_twos, hN]; ext <;> simp
      ring
    rw [e] at h2
    rw [CorrectedTriple.alt_twos] at h1 h2
    simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h1 h2
    omega
  · obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (n : ℤ) * (2 * (j : ℤ) + 3) := ⟨_, rfl⟩
    have hN2 : 2 * (2 * (j : ℤ) + 3) ≤ N := by rw [hN]; nlinarith
    have e : (x, z) + (n : ℤ) • (vP2 (List.replicate (j + 1) Digit.three) + vQ2 (List.replicate (j + 1) Digit.three)) =
        (x - N, z + N + 2 * n) := by
      rw [step_threes, hN]; ext <;> simp <;> ring
    rw [e] at h2
    rw [CorrectedTriple.alt_threes] at h1 h2
    simp [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    omega

/-! ### One difference on the head columns -/

private abbrev pre (v : Word) := stripTrailing .three v
private abbrev m (v : Word) (long : Bool) := 2 * (trailingCount .three v + 1) - if long then 0 else 1

private abbrev localHead (D : JointData) (f : Word → JSlice) (v : Word) :=
  eHead D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
    (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v

/-- On a head of either sign, the outer L odometer is that head plus a constant (`CorrectedHeadHeights`, private there). -/
theorem on_head (D : JointData) (f : Word → JSlice) (v : Word) (plus long : Bool) (i : ℕ)
    (hv : EvenLDefined v) (hn : ¬IsBase (pre v)) (hJ : IsJointSlice D f v) (hi : i < m v long) :
    ∃ c : ℤ, ∀ z ∈ (head D f v long plus i).placed,
      pieceVal (outer f v plus long) z = pieceVal (head D f v long plus i) z + c := by
  have restrict := (hJ.2.2.2.2 plus long hv).1
  let p := localHead D f v plus i
  have member : p ∈ evenLPieces D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v plus long := by
    rw [evenLPieces_split]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  obtain ⟨c, hc⟩ := restrict.2 p member
  let o := evenOff v plus long
  have dbl : (!(pre v).isEmpty && (pre v).all (fun d => decide (d = Digit.two))) = false := by
    cases h : (!(pre v).isEmpty && (pre v).all (fun d => decide (d = Digit.two))) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact (hn (Or.inr (Or.inr h.2))).elim
  have exc : p.exc = ∅ := by
    change (if (!(pre v).isEmpty && (pre v).all (fun d => decide (d = Digit.two))) && i == 0 then _ else ∅) = ∅
    simp [dbl]
  refine ⟨c - dotS p.aff o, ?_⟩
  intro z h
  have atSite : z - o ∈ p.placed := by
    apply mem_placed.mpr
    have point := mem_placed.mp h
    change z - (p.off + o) ∈ p.odo.dom at point
    rw [show z - o - p.off = z - (p.off + o) by abel]
    exact point
  have value := hc (z - o) atSite (by simp [exc])
  change ((f v).lEven plus long).val (z - o) = _ at value
  change ((f v).lEven plus long).val (z - o) + dotS (outerAff v plus long) z =
    p.odo.val (z - (p.off + o)) + dotS (p.aff + outerAff v plus long) z + (c - dotS p.aff o)
  rw [value, show z - o - p.off = z - (p.off + o) by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **At a base head register, one difference between the two outer L odometers** at every point of a positive head and a
negative head (the negative heads numbered in the positive direction). -/
theorem head_difference_base (D : JointData) (f : Word → JSlice) (v u : Word) (long : Bool)
    (hg : GoodBelow D f (v ++ [Digit.three]).length) (hv : EvenLDefined v)
    (reg : (regsAt (pre v)).1 = some u) (bu : IsBase u) (np : ¬IsBase (pre v)) (hB : PaperAltBdry D) :
    ∃ C : ℤ, ∀ i < m v long, ∀ j, 0 < j → j ≤ m v long → ∀ z ∈ (head D f v long true i).placed,
      z ∈ (head D f v long true j).placed →
      pieceVal (outer f v true long) z - pieceVal (outer f v false long) z = C := by
  let p := head D f v long true
  let b := vP2 u + vQ2 u
  have lu := lt_of_lt_of_le (regsAt_lt (pre v) u (Or.inl reg)) (stripTrailing_length_le .three v)
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  have shorter := hg u (lt_trans lu lv)
  have step : vP2 (pre v) = b := by
    change texV2 (parentsAt (pre v)).odd = _
    rw [← (parents_of_regs (pre v)).1 u reg]
    ext <;> simp [b, vP2, vQ2, Parents.current, Parents.combine, texV2] <;> ring
  have placed (i : ℕ) (z : Site) : z ∈ (p i).placed ↔ z - (p 0).off - (i : ℤ) • b ∈ (f u).aOdd.dom := by
    have off := (stride D f v long true i).1
    simp only [if_true, step] at off
    have odo : (p i).odo = (f u).aOdd := by
      change regOdo D.S _ _ (regsAt (pre v)).1 true = _
      rw [reg]
      exact congrArg JSlice.aOdd (below_of_lt f v u lu)
    rw [mem_placed, odo, show (p i).off = (p 0).off + (i : ℤ) • b from off]
    rw [show z - ((p 0).off + (i : ℤ) • b) = z - (p 0).off - (i : ℤ) • b by abel]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dom, _⟩ := shorter.1.2.2.1
  have eq : (f u).aOdd.dom = altOddT u := dom.trans (hB u).1
  obtain ⟨c, l, r⟩ := meet_base u bu
  have meet (i : ℕ) (_ : i < m v long) : ∃ z, z ∈ (p i).placed ∧ z ∈ (p (i + 1)).placed := by
    let z := (p 0).off + ((i : ℤ) + 1) • b + c
    refine ⟨z, (placed i z).mpr ?_, (placed (i + 1) z).mpr ?_⟩
    · have pos : z - (p 0).off - (i : ℤ) • b = c + b := by dsimp [z]; rw [add_smul, one_smul]; abel
      rw [pos, eq]; exact r
    · have pos : z - (p 0).off - ((i + 1 : ℕ) : ℤ) • b = c := by dsimp [z]; abel
      rw [pos, eq]; exact l
  have inter (z : Site) (i j l : ℕ) (ij : i ≤ j) (jl : j ≤ l)
      (hi : z ∈ (p i).placed) (hl : z ∈ (p l).placed) : z ∈ (p j).placed := by
    have left := (placed i z).mp hi
    have right := (placed l z).mp hl
    rw [eq] at left right
    by_cases far : i + 2 ≤ l
    · exfalso
      refine far_base u bu (l - i) (by omega) _ right ?_
      rw [show z - (p 0).off - (l : ℤ) • b + ((l - i : ℕ) : ℤ) • b = z - (p 0).off - (i : ℤ) • b by
        rw [Nat.cast_sub (by omega), sub_smul]; abel]
      exact left
    · rcases (show j = i ∨ j = l by omega) with rfl | rfl
      · exact hi
      · exact hl
  obtain ⟨k, _, norm⟩ := normalized D f v long hg hv
  apply AlternatePeriodComparison.two_columns p k (m v long) _ _ norm meet inter
  · exact fun i hi => on_head D f v true long i hv np (hg v lv).1 hi
  · intro i pos hi
    have H := on_head D f v false long (m v long - i) hv np (hg v lv).1 (by omega)
    rw [reverse_frame D f v long (m v long - i) (Nat.sub_le _ _), Nat.sub_sub_self hi] at H
    exact H

/-! ### The two L entries at a base head register -/

section Entries
open CorrectedEvenPlacement CorrectedChildColumns LCorrecProps LCorrecRecursion

private abbrev count (v : Word) (long : Bool) := 2*length v-if long then 0 else 1

private theorem data (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length) (hn : ¬IsBase (stemPrefix v)) :
    let t := stemPrefix v
    let O := fun u => (below f v u).tOdd
    let E := fun u => (below f v u).tEven
    let AO := fun u => (below f v u).aOdd
    let AE := fun u => (below f v u).aEven
    (regOdo D.S O E (regsAt t).1 true).dom=stemE t ∧
    (regOdo D.S O E (regsAt t).2 false).dom=bridgeE t ∧
    (regOdo D.S AO AE (regsAt t).1 true).dom=headE t := by
  intro t O E AO AE
  obtain ⟨⟨u,ru⟩,⟨w,rw'⟩⟩ := regs_some t hn
  have bound := stripTrailing_length_le .three v
  have lu := lt_of_lt_of_le (regsAt_lt t u (Or.inl ru)) bound
  have lw := lt_of_lt_of_le (regsAt_lt t w (Or.inr rw')) bound
  have lv : v.length<(v++[Digit.three]).length := by simp
  have u₀ := (hg u (lt_trans lu lv)).1
  have w₀ := (hg w (lt_trans lw lv)).1
  have od := (WeakStepAssembly.slice_domains D f u u₀).1
  have ev := (WeakStepAssembly.slice_domains D f w w₀).2
  rw [hS] at od ev
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dom,_⟩ := u₀.2.2.1
  simp only [stemE,bridgeE,headE,ru,rw',regOdo,O,E,AO,below_of_lt f v u lu,below_of_lt f v w lw,domOdo]
  exact ⟨od,ev,dom.trans (hB u).1⟩

private theorem partition (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.three]).length) (hv : EvenLDefined v)
    (hn : ¬IsBase (stemPrefix v)) (plus long : Bool) (z : Site) (hz : z ∈ (outer f v plus long).placed) :
    z-evenOff v plus long ∈ evenFoot v plus ∨ ∃ i<count v long, z ∈ (head D f v long plus i).placed := by
  obtain ⟨stem,bridge,_⟩ := data D hS hB f v hg hn
  let t := stemPrefix v
  have small : enlarged v=false := by
    cases d : enlarged v with
    | false => rfl
    | true =>
      simp only [enlarged,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at d
      exact (hn (Or.inr (Or.inr d.2))).elim
  have small' : (!(stripTrailing Digit.three v).isEmpty &&
      (stripTrailing Digit.three v).all (fun d => decide (d=Digit.two)))=false := small
  have lv : v.length<(v++[Digit.three]).length := by simp
  have L := (((hg v lv).1.2.2.2).2 plus long hv).1
  have inside : z-evenOff v plus long ∈ ((f v).lEven plus long).dom := mem_placed.mp hz
  rw [L.1,evenLPieces_split,mem_pieceUnion] at inside
  obtain ⟨p,member,placed⟩ := inside
  simp only [List.mem_append] at member
  rcases member with (st|mid)|hd
  · left
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp st
    unfold evenFoot
    apply mem_pieceUnion.mpr
    refine ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩),mem_placed.mpr ?_⟩
    have atSite := mem_placed.mp placed
    change _ ∈ (regOdo D.S _ _ (regsAt (stemPrefix v)).1 true).dom at atSite
    rw [stem] at atSite
    exact atSite
  · left
    have singleton (S : WeakData) (O E : Word → PartialOdometer) :
        eMid S O E v plus=[stdPiece (regOdo S O E (regsAt t).2 false)
          (evenLInitOff v plus+altOff t ((trailingCount Digit.three v : ℤ) • (eK v plus).1+(eK v plus).2.1))
          (evenLInitAff v plus+altAff t ((trailingCount Digit.three v : ℤ) • (eK v plus).1+(eK v plus).2.1))] := by
      simp [t,eMid,stemPrefix,small']
    rw [singleton,List.mem_singleton] at mid
    subst p
    unfold evenFoot
    rw [singleton]
    apply mem_pieceUnion.mpr
    refine ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),mem_placed.mpr ?_⟩
    have atSite := mem_placed.mp placed
    change _ ∈ (regOdo D.S _ _ (regsAt t).2 false).dom at atSite
    rw [bridge] at atSite
    exact atSite
  · right
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    refine ⟨i,List.mem_range.mp hi,mem_placed.mpr ?_⟩
    have atSite := mem_placed.mp placed
    let p := eHead D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v plus i
    change z-(p.off+evenOff v plus long) ∈ p.odo.dom
    rw [show z-(p.off+evenOff v plus long)=z-evenOff v plus long-p.off by abel]
    exact atSite


/-- The two L entries of the corrected children after a `3` (`tOP` for the ordinary length, `aEP` for the elongated one). -/
theorem entries (D : JointData) (f : Word → JSlice) (v : Word) (long : Bool) :
    let w := v ++ [Digit.three]
    (if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w)[if long then 0 else if W1Odd w then 2 else 3]? =
        some (outer f v true long) ∧
      (if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w)[if long then 3 else if W1Odd w then 5 else 4]? =
        some (outer f v false long) := by
  let w := v ++ [Digit.three]
  have lt : v.length < w.length := by simp [w]
  have last : w.getLast? = some Digit.three := by simp [w]
  have drop : w.dropLast = v := by simp [w]
  change (if long then TileStepAssembly.aEP D f w else TileStepAssembly.tOP D f w)[_]? = _ ∧ _
  cases long <;> cases o : W1Odd w
  all_goals simp [TileStepAssembly.aEP, TileStepAssembly.tOP, tileOddPieces, tileAltEvenPieces, outer, evenOff, outerAff,
    ← show w = v ++ [Digit.three] from rfl, o, last, drop, below_of_lt f w v lt]

/-- **The two L entries at a base head register that is not the double prefix** are compatible, in both index orders, given
the three separations of the feet: the two feet do not meet (`S1`), the plus foot misses the first minus head (`S2`), the
minus foot misses the first plus head (`S3`). -/
theorem L_pair_base_regular (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D) (f : Word → JSlice)
    (v w0 : Word) (one long : Bool) (pre' : stemPrefix v = w0 ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w0)
    (nd : ¬IsBase (stemPrefix v)) (hg : GoodBelow D f (v ++ [Digit.three]).length)
    (S1 : ∀ z, z - evenOff v true long ∈ evenFoot v true → z - evenOff v false long ∈ evenFoot v false → False)
    (S2 : ∀ z, z - evenOff v true long ∈ evenFoot v true →
      z - (ConnectedAltL.eHeadPos v false 0 + evenOff v false long) ∈ altOddT w0 → False)
    (S3 : ∀ z, z - evenOff v false long ∈ evenFoot v false →
      z - (ConnectedAltL.eHeadPos v true 0 + evenOff v true long) ∈ altOddT w0 → False) :
    let W := v ++ [Digit.three]
    let ps := if long then TileStepAssembly.aEP D f W else TileStepAssembly.tOP D f W
    let i := if long then 0 else if W1Odd W then 2 else 3
    let j := if long then 3 else if W1Odd W then 5 else 4
    TileCompatInputs.PairCompat ps i j ∧ TileCompatInputs.PairCompat ps j i := by
  have last : CorrectedPlacementFrames.exit one ≠ Digit.three := by cases one <;> decide
  have hv : EvenLDefined v := ⟨w0, CorrectedPlacementFrames.exit one, trailingCount .three v, last,
    by rw [← pre']; exact (strip_append_replicate .three v).symm⟩
  have reg : (regsAt (stemPrefix v)).1 = some w0 := by rw [pre']; exact ConnectedAltL.regs_pre_fst w0 _ last
  obtain ⟨C, hC⟩ := head_difference_base D f v w0 long hg hv reg bw nd hB
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  have lu : w0.length < v.length := lt_of_lt_of_le (regsAt_lt (stemPrefix v) w0 (Or.inl reg))
    (stripTrailing_length_le .three v)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dom, _⟩ := (hg w0 (lt_trans lu lv)).1.2.2.1
  -- a head of either sign, read in the base alternate tile
  have inHead (plus : Bool) (z : Site) (h : z ∈ (head D f v long plus 0).placed) :
      z - (ConnectedAltL.eHeadPos v plus 0 + evenOff v plus long) ∈ altOddT w0 := by
    have H := mem_placed.mp h
    change z - (ConnectedAltL.eHeadPos v plus 0 + evenOff v plus long) ∈
      (regOdo D.S _ _ (regsAt (stemPrefix v)).1 true).dom at H
    rw [reg] at H
    simp only [regOdo, below_of_lt f v w0 lu] at H
    rw [dom, (hB w0).1] at H
    exact H
  have values (z : Site) (plus : z ∈ (outer f v true long).placed) (minus : z ∈ (outer f v false long).placed) :
      pieceVal (outer f v true long) z - pieceVal (outer f v false long) z = C := by
    have pp := partition D hS hB f v hg hv nd true long z plus
    have mm := partition D hS hB f v hg hv nd false long z minus
    have hm : count v long = m v long := rfl
    rcases pp with fp | ⟨a, ha, za⟩ <;> rcases mm with fm | ⟨b, hb, zb⟩
    · exact (S1 z fp fm).elim
    · rw [hm] at hb
      rcases Nat.eq_zero_or_pos b with rfl | b0
      · exact (S2 z fp (inHead false z zb)).elim
      · rw [reverse_frame D f v long b (le_of_lt hb)] at zb
        exact hC (m v long - b) (by omega) (m v long - b) (by omega) (by omega) z zb zb
    · rw [hm] at ha
      rcases Nat.eq_zero_or_pos a with rfl | a0
      · exact (S3 z fm (inHead true z za)).elim
      · exact hC a ha a a0 (by omega) z za za
    · rw [hm] at ha hb
      rw [reverse_frame D f v long b (le_of_lt hb)] at zb
      exact hC a ha (m v long - b) (by omega) (by omega) z za zb
  obtain ⟨ea, eb⟩ := entries D f v long
  constructor
  · intro p q ip iq
    rw [ea, Option.some.injEq] at ip
    rw [eb, Option.some.injEq] at iq
    subst p; subst q
    exact ⟨C, fun z hz hy _ _ => values z hz hy⟩
  · intro p q ip iq
    rw [eb, Option.some.injEq] at ip
    rw [ea, Option.some.injEq] at iq
    subst p; subst q
    exact ⟨-C, fun z hz hy _ _ => by have e := values z hy hz; omega⟩

end Entries

/-! ### The double prefix `2^(t+1)` -/

section Double
open CorrectedEvenPlacement CorrectedChildColumns LCorrecProps LCorrecRecursion

private theorem along_indices {P : ℕ → Prop} (v : ℕ → ℤ)
    (step : ∀ t, P t → P (t+1) → v t = v (t+1))
    (interval : ∀ i j k, i ≤ j → j ≤ k → P i → P k → P j)
    (i j : ℕ) (pi : P i) (pj : P j) : v i = v j := by
  have forward (s t : ℕ) (st : s ≤ t) (ps : P s) (pt : P t) : v s = v t := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le st
    have points (l : ℕ) (hl : l ≤ d) : P (s+l) := interval s (s+l) (s+d) (by omega) (by omega) ps pt
    have path (l : ℕ) (hl : l ≤ d) : v s = v (s+l) := by
      induction l with
      | zero => rfl
      | succ l ih =>
        exact (ih (by omega)).trans (step (s+l) (points l (by omega)) (points (l+1) hl))
    exact path d le_rfl
  rcases le_total i j with ij | ji
  · exact forward i j ij pi pj
  · exact (forward j i ji pj pi).symm

/-- `AlternatePeriodComparison.two_columns` when the heights are prescribed only on good parts of the heads, with meeting points
of consecutive heads in those parts. -/
theorem two_columns_on (p : ℕ → Piece) (k : ℕ → ℤ) (m : ℕ) (F G : Site → ℤ) (good bad : ℕ → Site → Prop)
    (norm : ∀ i z, z ∈ (p i).placed → z ∈ (p (i+1)).placed →
      pieceVal (p i) z + k i = pieceVal (p (i+1)) z + k (i+1))
    (meetP : ∀ i, i + 1 < m → ∃ z, z ∈ (p i).placed ∧ z ∈ (p (i+1)).placed ∧ good i z ∧ good (i+1) z)
    (meetN : ∀ i, 0 < i → i + 1 ≤ m → ∃ z, z ∈ (p i).placed ∧ z ∈ (p (i+1)).placed ∧ bad i z ∧ bad (i+1) z)
    (interval : ∀ z i j l, i ≤ j → j ≤ l → z ∈ (p i).placed → z ∈ (p l).placed → z ∈ (p j).placed)
    (pos : ∀ i < m, ∃ c : ℤ, ∀ z ∈ (p i).placed, good i z → F z = pieceVal (p i) z + c)
    (neg : ∀ i, 0 < i → i ≤ m → ∃ c : ℤ, ∀ z ∈ (p i).placed, bad i z → G z = pieceVal (p i) z + c) :
    ∃ C : ℤ, ∀ i < m, ∀ j, 0 < j → j ≤ m → ∀ z ∈ (p i).placed, z ∈ (p j).placed → good i z → bad j z →
      F z - G z = C := by
  let V := fun i z => pieceVal (p i) z + k i
  have coefficient (Q : Site → ℤ) (I : ℕ → Prop) (R : ℕ → Site → Prop)
      (h : ∀ i, I i → ∃ c : ℤ, ∀ z ∈ (p i).placed, R i z → Q z = pieceVal (p i) z + c) (i : ℕ) :
      ∃ c : ℤ, I i → ∀ z ∈ (p i).placed, R i z → Q z = V i z + c := by
    by_cases hi : I i
    · obtain ⟨a, H⟩ := h i hi
      exact ⟨a - k i, fun _ z hz hr => by dsimp only [V]; rw [H z hz hr]; omega⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose c hc using coefficient F (· < m) good pos
  choose t ht using coefficient G (fun i => 0 < i ∧ i ≤ m) bad (fun i h => neg i h.1 h.2)
  have cp (i : ℕ) (hi : i < m) : c i = c 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨x, l, r, gl, gr⟩ := meetP i hi
      have a := hc i (by omega) x l gl
      have b := hc (i+1) hi x r gr
      have e : V i x = V (i+1) x := norm i x l r
      have prev := ih (by omega)
      omega
  have cn (i : ℕ) (hi : i + 1 ≤ m) : t (i+1) = t 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨x, l, r, gl, gr⟩ := meetN (i+1) (by omega) hi
      have a := ht (i+1) ⟨by omega, by omega⟩ x l gl
      have b := ht (i+2) ⟨by omega, hi⟩ x r gr
      have e : V (i+1) x = V (i+2) x := norm (i+1) x l r
      have prev := ih (by omega)
      show t (i+2) = t 1
      omega
  refine ⟨c 0 - t 1, ?_⟩
  rintro i hi (_ | j) hj hj' z left right gi bj
  · omega
  · have same := along_indices (fun l => V l z) (fun t => norm t z) (interval z) i (j+1) left right
    have a := hc i hi z left gi
    have b := ht (j+1) ⟨hj, hj'⟩ z right bj
    have p' := cp i hi
    have q' := cn j hj'
    omega

/-- On a head, outside its exceptional points, the outer L odometer is that head plus a constant. -/
theorem on_head_on (D : JointData) (f : Word → JSlice) (v : Word) (plus long : Bool) (i : ℕ)
    (hv : EvenLDefined v) (hJ : IsJointSlice D f v) (hi : i < m v long) :
    ∃ c : ℤ, ∀ z ∈ (head D f v long plus i).placed, z - evenOff v plus long ∉ (localHead D f v plus i).exc →
      pieceVal (outer f v plus long) z = pieceVal (head D f v long plus i) z + c := by
  have restrict := (hJ.2.2.2.2 plus long hv).1
  let p := localHead D f v plus i
  have member : p ∈ evenLPieces D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v plus long := by
    rw [evenLPieces_split]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  obtain ⟨c, hc⟩ := restrict.2 p member
  let o := evenOff v plus long
  refine ⟨c - dotS p.aff o, ?_⟩
  intro z h hx
  have atSite : z - o ∈ p.placed := by
    apply mem_placed.mpr
    have point := mem_placed.mp h
    change z - (p.off + o) ∈ p.odo.dom at point
    rw [show z - o - p.off = z - (p.off + o) by abel]
    exact point
  have value := hc (z - o) atSite hx
  change ((f v).lEven plus long).val (z - o) = _ at value
  change ((f v).lEven plus long).val (z - o) + dotS (outerAff v plus long) z =
    p.odo.val (z - (p.off + o)) + dotS (p.aff + outerAff v plus long) z + (c - dotS p.aff o)
  rw [value, show z - o - p.off = z - (p.off + o) by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The exceptional points of a head are points of the set `A` of the head (they occur only at the head `0` of the double
prefix). -/
theorem exc_A (D : JointData) (f : Word → JSlice) (v : Word) (plus : Bool) (i : ℕ) (x : Site)
    (h : x ∈ (localHead D f v plus i).exc) :
    i = 0 ∧ x - (localHead D f v plus i).off + ((0 : ℤ), (1 : ℤ)) ∈
      paperNearStairAltA (2 * ((stripTrailing Digit.three v).length : ℤ) + 1) := by
  simp only [localHead, eHead] at h ⊢
  split_ifs at h with hd
  · simp only [Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨-, rfl⟩ := hd
    exact ⟨rfl, h.1⟩
  · simp at h

/-- The registers of `2^n`: the even register is empty. -/
theorem regs_twos_snd (n : ℕ) : (regsAt (List.replicate n Digit.two)).2 = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]; exact ih

private theorem union_of_placed {ps qs : List Piece} (h : ps.map Piece.placed = qs.map Piece.placed) :
    pieceUnion ps = pieceUnion qs := by
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons q qs => simp at h
  | cons p ps ih => cases qs with
    | nil => simp at h
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at h
      show p.placed ∪ pieceUnion ps = q.placed ∪ pieceUnion qs
      rw [h.1, ih h.2]

/-- The feet of an even L-correction depend only on the domains of its stem and bridge registers. -/
theorem foot_transfer (S S' : WeakData) (pO pE pO' pE' : Word → PartialOdometer) (v : Word) (plus : Bool)
    (hs : (regOdo S pO pE (regsAt (stripTrailing Digit.three v)).1 true).dom =
      (regOdo S' pO' pE' (regsAt (stripTrailing Digit.three v)).1 true).dom)
    (hb : (regOdo S pO pE (regsAt (stripTrailing Digit.three v)).2 false).dom =
      (regOdo S' pO' pE' (regsAt (stripTrailing Digit.three v)).2 false).dom) :
    pieceUnion ((List.range (trailingCount .three v + 1)).map (eStem S pO pE v plus) ++ eMid S pO pE v plus) =
      pieceUnion ((List.range (trailingCount .three v + 1)).map (eStem S' pO' pE' v plus) ++ eMid S' pO' pE' v plus) := by
  apply union_of_placed
  simp only [eMid, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, Piece.placed, eStem,
    stdPiece, hs, hb, apply_ite (List.map Piece.placed)]

/-- At the double prefix, a point of a signed L entry lies outside the exceptional points of a foot piece or of a head. -/
theorem cover_double (D : JointData) (hS : D.S = WeakStepPaper.paperS) (f : Word → JSlice) (v : Word) (t : ℕ)
    (long : Bool) (hg : GoodBelow D f (v ++ [Digit.three]).length) (hv : EvenLDefined v)
    (hpre : stripTrailing Digit.three v = List.replicate (t + 1) Digit.two) (plus : Bool) (z : Site)
    (hz : z ∈ (outer f v plus long).placed) :
    z - evenOff v plus long ∈ evenFoot v plus ∨
      ∃ i < m v long, z ∈ (head D f v long plus i).placed ∧ z - evenOff v plus long ∉ (localHead D f v plus i).exc := by
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  have L := ((hg v lv).1.2.2.2.2 plus long hv).1
  have inside : z - evenOff v plus long ∈ ((f v).lEven plus long).dom := mem_placed.mp hz
  rw [L.1] at inside
  obtain ⟨i0, q, hq, hxq, hxe⟩ := JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _ _ inside
  have hmem := List.mem_of_getElem? hq
  rw [evenLPieces_split] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with foot | hd
  · left
    let u := List.replicate t Digit.two
    have reg : (regsAt (stripTrailing Digit.three v)).1 = some u := by
      rw [hpre, List.replicate_succ']; exact ConnectedAltL.regs_pre_fst u _ (by decide)
    have lu : u.length < v.length := lt_of_lt_of_le (regsAt_lt _ u (Or.inl reg)) (stripTrailing_length_le .three v)
    have od := (WeakStepAssembly.slice_domains D f u (hg u (lt_trans lu lv)).1).1
    rw [hS] at od
    have hs : (regOdo D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
        (regsAt (stripTrailing Digit.three v)).1 true).dom =
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
          (regsAt (stripTrailing Digit.three v)).1 true).dom := by
      rw [reg]; simp only [regOdo, below_of_lt f v u lu, domOdo]; exact od
    have hb : (regOdo D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
        (regsAt (stripTrailing Digit.three v)).2 false).dom =
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
          (regsAt (stripTrailing Digit.three v)).2 false).dom := by
      rw [hpre, regs_twos_snd]; simp only [regOdo]; rw [hS]; rfl
    have e := foot_transfer D.S cellData _ _ _ _ v plus hs hb
    have inD : z - evenOff v plus long ∈ pieceUnion ((List.range (trailingCount .three v + 1)).map
        (eStem D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven) v plus) ++
        eMid D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven) v plus) :=
      JointGlue.mem_pieceUnion.mpr ⟨q, List.mem_append.mpr foot, hxq⟩
    rw [e] at inD
    exact inD
  · right
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    refine ⟨i, List.mem_range.mp hi, mem_placed.mpr ?_, hxe⟩
    have atSite := mem_placed.mp hxq
    let p := eHead D.S (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven) v plus i
    change z - (p.off + evenOff v plus long) ∈ p.odo.dom
    rw [show z - (p.off + evenOff v plus long) = z - evenOff v plus long - p.off by abel]
    exact atSite

/-- **At the double prefix, one difference between the two outer L odometers** at every point of a positive head and a negative
head outside their exceptional points. -/
theorem head_difference_double (D : JointData) (f : Word → JSlice) (v : Word) (t : ℕ) (long : Bool)
    (hg : GoodBelow D f (v ++ [Digit.three]).length) (hv : EvenLDefined v)
    (hpre : stripTrailing Digit.three v = List.replicate (t + 1) Digit.two) (hB : PaperAltBdry D) :
    ∃ C : ℤ, ∀ i < m v long, ∀ j, 0 < j → j ≤ m v long → ∀ z ∈ (head D f v long true i).placed,
      z ∈ (head D f v long true j).placed →
      z - evenOff v true long ∉ (localHead D f v true i).exc →
      z - evenOff v false long ∉ (localHead D f v false (m v long - j)).exc →
      pieceVal (outer f v true long) z - pieceVal (outer f v false long) z = C := by
  let u := List.replicate t Digit.two
  have reg : (regsAt (pre v)).1 = some u := by
    show (regsAt (stripTrailing Digit.three v)).1 = _
    rw [hpre, List.replicate_succ']; exact ConnectedAltL.regs_pre_fst u _ (by decide)
  let p := head D f v long true
  let b := vP2 u + vQ2 u
  have hb : b = ((-1 : ℤ), 2 * (t : ℤ) + 3) := step_twos t
  have lu := lt_of_lt_of_le (regsAt_lt (pre v) u (Or.inl reg)) (stripTrailing_length_le .three v)
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  have shorter := hg u (lt_trans lu lv)
  have step : vP2 (pre v) = b := by
    change texV2 (parentsAt (pre v)).odd = _
    rw [← (parents_of_regs (pre v)).1 u reg]
    ext <;> simp [b, vP2, vQ2, Parents.current, Parents.combine, texV2] <;> ring
  have stride' (i : ℕ) : (p i).off = (p 0).off + (i : ℤ) • b := by
    have off := (stride D f v long true i).1
    simp only [if_true, step] at off
    exact off
  have placed (i : ℕ) (z : Site) : z ∈ (p i).placed ↔ z - (p 0).off - (i : ℤ) • b ∈ (f u).aOdd.dom := by
    have odo : (p i).odo = (f u).aOdd := by
      change regOdo D.S _ _ (regsAt (pre v)).1 true = _
      rw [reg]
      exact congrArg JSlice.aOdd (below_of_lt f v u lu)
    rw [mem_placed, odo, stride' i]
    rw [show z - ((p 0).off + (i : ℤ) • b) = z - (p 0).off - (i : ℤ) • b by abel]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dom, _⟩ := shorter.1.2.2.1
  have eq : (f u).aOdd.dom = altOddT u := dom.trans (hB u).1
  have z0 : (0 : Site) ∈ altOddT u := by
    rw [CorrectedTriple.alt_twos]
    simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have zb : b ∈ altOddT u := by
    rw [hb, CorrectedTriple.alt_twos]
    simp [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  -- the meeting points are not points of `A`
  have notA (y : Site) (hy : y = 0 ∨ y = b) :
      y + ((0 : ℤ), (1 : ℤ)) ∉ paperNearStairAltA (2 * ((stripTrailing Digit.three v).length : ℤ) + 1) := by
    rw [hpre, List.length_replicate]
    rcases hy with rfl | rfl
    · simp [paperNearStairAltA]; omega
    · rw [hb]; simp [paperNearStairAltA]; omega
  have goodAt (plus : Bool) (i : ℕ) (z : Site)
      (hz : z - (head D f v long plus i).off = 0 ∨ z - (head D f v long plus i).off = b) :
      z - evenOff v plus long ∉ (localHead D f v plus i).exc := by
    intro hx
    obtain ⟨-, hA⟩ := exc_A D f v plus i _ hx
    have e : z - evenOff v plus long - (localHead D f v plus i).off = z - (head D f v long plus i).off := by
      change _ = z - ((localHead D f v plus i).off + evenOff v plus long); abel
    rw [e] at hA
    exact notA _ hz hA
  have meetPt (i : ℕ) : let z := (p 0).off + ((i : ℤ) + 1) • b
      z ∈ (p i).placed ∧ z ∈ (p (i + 1)).placed ∧ z - (p i).off = b ∧ z - (p (i + 1)).off = 0 := by
    intro z
    have e1 : z - (p i).off = b := by rw [stride' i]; dsimp [z]; rw [add_smul, one_smul]; abel
    have e2 : z - (p (i + 1)).off = 0 := by rw [stride' (i + 1)]; dsimp [z]; abel
    refine ⟨(placed i z).mpr ?_, (placed (i + 1) z).mpr ?_, e1, e2⟩
    · rw [show z - (p 0).off - (i : ℤ) • b = z - (p i).off by rw [stride' i]; abel, e1, eq]; exact zb
    · rw [show z - (p 0).off - ((i + 1 : ℕ) : ℤ) • b = z - (p (i + 1)).off by rw [stride' (i + 1)]; abel, e2, eq]
      exact z0
  have rev (j : ℕ) (hj : j ≤ m v long) : head D f v long false (m v long - j) = p j := by
    rw [reverse_frame D f v long (m v long - j) (Nat.sub_le _ _), Nat.sub_sub_self hj]
  have inter (z : Site) (i j l : ℕ) (ij : i ≤ j) (jl : j ≤ l)
      (hi : z ∈ (p i).placed) (hl : z ∈ (p l).placed) : z ∈ (p j).placed := by
    have left := (placed i z).mp hi
    have right := (placed l z).mp hl
    rw [eq] at left right
    by_cases far : i + 2 ≤ l
    · exfalso
      refine far_base u (AltRotStep.isBase_replicate_two t) (l - i) (by omega) _ right ?_
      rw [show z - (p 0).off - (l : ℤ) • b + ((l - i : ℕ) : ℤ) • b = z - (p 0).off - (i : ℤ) • b by
        rw [Nat.cast_sub (by omega), sub_smul]; abel]
      exact left
    · rcases (show j = i ∨ j = l by omega) with rfl | rfl
      · exact hi
      · exact hl
  obtain ⟨k, _, norm⟩ := normalized D f v long hg hv
  refine two_columns_on p k (m v long) _ _
    (fun i z => z - evenOff v true long ∉ (localHead D f v true i).exc)
    (fun j z => z - evenOff v false long ∉ (localHead D f v false (m v long - j)).exc) norm ?_ ?_ inter ?_ ?_
  · intro i _
    obtain ⟨m1, m2, e1, e2⟩ := meetPt i
    exact ⟨_, m1, m2, goodAt true i _ (Or.inr e1), goodAt true (i + 1) _ (Or.inl e2)⟩
  · intro i _ hi
    obtain ⟨m1, m2, e1, e2⟩ := meetPt i
    refine ⟨_, m1, m2, goodAt false (m v long - i) _ (Or.inr ?_), goodAt false (m v long - (i + 1)) _ (Or.inl ?_)⟩
    · rw [rev i (by omega)]; exact e1
    · rw [rev (i + 1) hi]; exact e2
  · exact fun i hi => on_head_on D f v true long i hv (hg v lv).1 hi
  · intro i pos hi
    obtain ⟨c, H⟩ := on_head_on D f v false long (m v long - i) hv (hg v lv).1 (by omega)
    refine ⟨c, fun z hz hx => ?_⟩
    rw [← rev i hi] at hz ⊢
    exact H z hz hx

/-- **The two L entries at the double prefix `2^(t+1)`** are compatible, in both index orders, given the three separations of
the feet there. -/
theorem L_pair_base_double (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D) (f : Word → JSlice)
    (v : Word) (t : ℕ) (long : Bool) (hpre : stemPrefix v = List.replicate (t + 1) Digit.two)
    (hg : GoodBelow D f (v ++ [Digit.three]).length)
    (S1 : ∀ z, z - evenOff v true long ∈ evenFoot v true → z - evenOff v false long ∈ evenFoot v false → False)
    (S2 : ∀ z, z - evenOff v true long ∈ evenFoot v true →
      z - (ConnectedAltL.eHeadPos v false 0 + evenOff v false long) ∈ altOddT (List.replicate t Digit.two) → False)
    (S3 : ∀ z, z - evenOff v false long ∈ evenFoot v false →
      z - (ConnectedAltL.eHeadPos v true 0 + evenOff v true long) ∈ altOddT (List.replicate t Digit.two) → False) :
    let W := v ++ [Digit.three]
    let ps := if long then TileStepAssembly.aEP D f W else TileStepAssembly.tOP D f W
    let i := if long then 0 else if W1Odd W then 2 else 3
    let j := if long then 3 else if W1Odd W then 5 else 4
    TileCompatInputs.PairCompat ps i j ∧ TileCompatInputs.PairCompat ps j i := by
  let w0 := List.replicate t Digit.two
  have hp' : stemPrefix v = w0 ++ [Digit.two] := by rw [hpre, List.replicate_succ']
  have hv : EvenLDefined v := ⟨w0, Digit.two, trailingCount .three v, by decide,
    by rw [← hp']; exact (strip_append_replicate .three v).symm⟩
  have reg : (regsAt (stemPrefix v)).1 = some w0 := by rw [hp']; exact ConnectedAltL.regs_pre_fst w0 _ (by decide)
  obtain ⟨C, hC⟩ := head_difference_double D f v t long hg hv hpre hB
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  have lu : w0.length < v.length := lt_of_lt_of_le (regsAt_lt (stemPrefix v) w0 (Or.inl reg))
    (stripTrailing_length_le .three v)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dom, _⟩ := (hg w0 (lt_trans lu lv)).1.2.2.1
  have inHead (plus : Bool) (z : Site) (h : z ∈ (head D f v long plus 0).placed) :
      z - (ConnectedAltL.eHeadPos v plus 0 + evenOff v plus long) ∈ altOddT w0 := by
    have H := mem_placed.mp h
    change z - (ConnectedAltL.eHeadPos v plus 0 + evenOff v plus long) ∈
      (regOdo D.S _ _ (regsAt (stemPrefix v)).1 true).dom at H
    rw [reg] at H
    simp only [regOdo, below_of_lt f v w0 lu] at H
    rw [dom, (hB w0).1] at H
    exact H
  have noexc (plus : Bool) (i : ℕ) (hi : i ≠ 0) (x : Site) : x ∉ (localHead D f v plus i).exc :=
    fun hx => hi (exc_A D f v plus i x hx).1
  have values (z : Site) (plus : z ∈ (outer f v true long).placed) (minus : z ∈ (outer f v false long).placed) :
      pieceVal (outer f v true long) z - pieceVal (outer f v false long) z = C := by
    have pp := cover_double D hS f v t long hg hv hpre true z plus
    have mm := cover_double D hS f v t long hg hv hpre false z minus
    rcases pp with fp | ⟨a, ha, za, ga⟩ <;> rcases mm with fm | ⟨b, hb, zb, gb⟩
    · exact (S1 z fp fm).elim
    · rcases Nat.eq_zero_or_pos b with rfl | b0
      · exact (S2 z fp (inHead false z zb)).elim
      · rw [reverse_frame D f v long b (le_of_lt hb)] at zb
        refine hC (m v long - b) (by omega) (m v long - b) (by omega) (by omega) z zb zb
          (noexc true _ (by omega) _) ?_
        rw [Nat.sub_sub_self (le_of_lt hb)]; exact gb
    · rcases Nat.eq_zero_or_pos a with rfl | a0
      · exact (S3 z fm (inHead true z za)).elim
      · exact hC a ha a a0 (by omega) z za za ga (noexc false _ (by omega) _)
    · rw [reverse_frame D f v long b (le_of_lt hb)] at zb
      refine hC a ha (m v long - b) (by omega) (by omega) z za zb ga ?_
      rw [Nat.sub_sub_self (le_of_lt hb)]; exact gb
  obtain ⟨ea, eb⟩ := entries D f v long
  constructor
  · intro p q ip iq
    rw [ea, Option.some.injEq] at ip
    rw [eb, Option.some.injEq] at iq
    subst p; subst q
    exact ⟨C, fun z hz hy _ _ => values z hz hy⟩
  · intro p q ip iq
    rw [eb, Option.some.injEq] at ip
    rw [ea, Option.some.injEq] at iq
    subst p; subst q
    exact ⟨-C, fun z hz hy _ _ => by have e := values z hy hz; omega⟩

end Double

end FLatticePaper.Tiles.CorrectedBaseHeads
