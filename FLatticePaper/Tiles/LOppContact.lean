import FLatticePaper.Tiles.CorrectedLQOppStd2
import FLatticePaper.Tiles.CorrectedCellsBands
import FLatticePaper.Tiles.LDisjointArith
import FLatticePaper.Tiles.LOpp2Short

/-! # A common site of the two sub-copies of the opposite even tile

After a trailing `3`, the even register has at least twice the numerator and more than
twice the denominator of the odd register. The two sub-copies of the opposite even tile
share an origin-cell vertex of the odd sub-copy, translated by its vertical period for
the negative sign. -/

namespace FLatticePaper.Tiles.LOppContact

open FLatticePaper.Farey FLatticePaper.Construction
open CorrectedCellsBands JointFamily
open LCorrecProps (cellData domOdo evenLCells)
open SurgicalWeak (regOdo regsAt)
open CorrectedLQOpp (oppSub)
open CorrectedLQOppStd2 (pSubOff)
open CorrectedLQOppStd (oppStd)

private theorem band_of_odd_site (d n k : ℤ) (z : Site) (hpar : oddSite z = true)
    (hlo : -(k*d) ≤ cross (k*d,k*n) z)
    (hhi : cross (k*d,k*n) z ≤ k*(d*d+2*d*n-n*n)-k*n)
    (hleft : (if d ≤ 2*n then d-n else 3*n-d) ≤ cross z (n-d,n+d))
    (hright : cross z (n-d,n+d) ≤
      (if d ≤ 2*n then k*(d*d+2*d*n-n*n)+3*n-d else k*(d*d+2*d*n-n*n)+d-n)) :
    Band (k*d,k*n) (n-d,n+d) 0 0 z := by
  unfold Band allowances
  have hs : 3 * -(n-d) ≤ n+d ↔ d ≤ 2*n := by omega
  rw [hpar]
  simp only [probe, Bool.not_true, if_true, Bool.false_eq_true, if_false, hs,
    Int.natCast_zero, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hlo using 1
    simp [cross]
  · convert hhi using 1
    simp [cross]
    ring
  · split_ifs at hleft ⊢ <;> convert hleft using 1 <;> simp [cross, mulI]
    all_goals ring
  · split_ifs at hright ⊢ <;> convert hright using 1 <;> simp [cross, mulI] <;> ring

private theorem one_add_v_band (k : ℤ) (hk : 1 ≤ k) (q : Fraction) (hq : q.InUnitInterval) (top : Bool) :
    Band (k • texV1Even q) (texV2 q) 0 0 ((1, 0) + if top then texV2 q else 0) := by
  rcases q with ⟨n, d⟩
  obtain ⟨hd, hn, hnd⟩ := hq
  change 0 < d at hd
  change 0 ≤ n at hn
  change n ≤ d at hnd
  let A : Site := (k*d,k*n)
  let B : Site := (n-d,n+d)
  let z : Site := (1,0) + if top then B else 0
  have hzpar : oddSite z = true := by
    cases top <;> simp [z, B, oddSite]
    omega
  have hcross : cross A z = (if top then k*(d*d+2*d*n-n*n) else 0) - k*n := by
    cases top <;> simp [z, A, B, cross]
    ring
  have hcross' : cross z B = n+d := by
    cases top <;> simp [z, B, cross]
    ring
  have harea : d*d+n*n ≤ d*d+2*d*n-n*n := by
    nlinarith only [mul_nonneg hn (sub_nonneg.mpr hnd)]
  have hzero' : 0 ≤ d*d+2*d*n-n*n := (by positivity : 0 ≤ d*d+n*n).trans harea
  have hzero : 0 ≤ k*(d*d+2*d*n-n*n) := mul_nonneg (by omega) hzero'
  have hdn : k*n ≤ k*d := mul_le_mul_of_nonneg_left hnd (by omega)
  have hpoly : d*d+n*n ≤ k*(d*d+2*d*n-n*n) :=
    harea.trans (le_mul_of_one_le_left hzero' hk)
  change Band A B 0 0 z
  apply band_of_odd_site d n k z hzpar
  · change -(k*d) ≤ cross A z
    rw [hcross]
    split_ifs <;> linarith
  · change cross A z ≤ k*(d*d+2*d*n-n*n)-k*n
    rw [hcross]
    split_ifs <;> linarith
  · change _ ≤ cross z B
    rw [hcross']
    split_ifs <;> omega
  · change cross z B ≤ _
    rw [hcross']
    split_ifs with h
    · by_cases hsmall : d = 1
      · have eq : n = 1 := by omega
        omega
      · nlinarith only [hpoly, mul_nonneg (show 0 ≤ d-2 by omega) hd.le, sq_nonneg n, hn]
    · nlinarith only [hpoly, sq_nonneg (n-1), mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ d+1 by omega)]

private theorem q_contact_band (p q : Fraction) (hp : p.InUnitInterval) (hq : q.InUnitInterval)
    (he : q.Even) (hdiff : 2 * p.den < q.den) (hnum : 2 * p.num ≤ q.num)
    (hdet : p.det q = if odd then 1 else -1) (plus : Bool) :
    Band (texV1Even q) (texV2 q) 0 0
      ((1, 0) + (if plus then texV2 q else 0) +
        (if plus == odd then texV1Even q - texV1Odd p else 0)) := by
  by_cases hs : plus == odd
  · have heq : plus = odd := beq_iff_eq.mp hs
    subst odd
    rcases p with ⟨n, d⟩
    rcases q with ⟨g, f⟩
    obtain ⟨hd, hn, _⟩ := hp
    obtain ⟨_, hg, hgf⟩ := hq
    change 0 < d at hd
    change 0 ≤ n at hn
    change 0 ≤ g at hg
    change g ≤ f at hgf
    change (g + f) % 2 = 0 at he
    change n * f - g * d = _ at hdet
    change 2 * d < f at hdiff
    change 2 * n ≤ g at hnum
    let U : Site := (f,g)
    let V : Site := (g-f,g+f)
    let A : Site := (2*d,2*n)
    let z : Site := (1,0) + (if plus then V else 0) + (U-A)
    have hzpar : oddSite z = true := by
      cases plus <;> simp [z, U, V, A, oddSite] <;> omega
    have hzY : cross U z = (if plus then f*f+2*f*g-g*g-2 else 2)-g := by
      cases plus <;> simp [z, U, V, A, cross] at hdet ⊢ <;> linarith only [hdet]
    have hzX : cross z V = (f-2*d)*(g+f)+(g-2*n)*(f-g)+g+f := by
      cases plus <;> simp [z, U, V, A, cross] <;> ring
    have hc : 0 ≤ (f-2*d)*(g+f)+(g-2*n)*(f-g) :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    have hc' : 2*(g+f) ≤ 2*d*(g+f)+2*n*(f-g) := by
      nlinarith only [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ g + f by omega),
        mul_nonneg hn (show 0 ≤ f - g by omega)]
    have hsq : 2 ≤ f*f+2*f*g-g*g := by
      nlinarith only [mul_nonneg (show 0 ≤ f - 2 by omega) (show 0 ≤ f by omega), sq_nonneg g,
        mul_nonneg hg (sub_nonneg.mpr hgf), show 3 ≤ f by omega]
    suffices hb : Band U V 0 0 z by
      simpa [hs, U,V,A,z,texV1Even,texV1Odd,texV2] using hb
    have hband := band_of_odd_site f g 1 z hzpar
    simp only [one_mul] at hband
    refine hband ?_ ?_ ?_ ?_
    · change -f ≤ cross U z
      rw [hzY]
      split_ifs <;> linarith
    · change cross U z ≤ f*f+2*f*g-g*g-g
      rw [hzY]
      split_ifs <;> linarith
    · change _ ≤ cross z V
      rw [hzX]
      split_ifs <;> linarith
    · change cross z V ≤ _
      rw [hzX]
      split_ifs <;> nlinarith only [hc', hg, hgf]
  · simpa [hs] using one_add_v_band 1 (le_refl _) q hq plus


/-- The two sub-copies of the opposite even tile share a site after a trailing `3`. -/
theorem opposite_subcopies_meet (v : Word) (hn : ¬ Standard.IsBase (v ++ [Digit.three]))
    (plus : Bool) :
    let u := v ++ [Digit.three]
    ∃ z : Site, z - q0Off u (oppSub plus) ∈
        (regOdo cellData (fun x => domOdo (Standard.oddTile x)) (fun x => domOdo (Standard.evenTile x))
          (regsAt u).2 false).dom ∧
      z - pSubOff u plus ∈
        (regOdo cellData (fun x => domOdo (Standard.oddTile x)) (fun x => domOdo (Standard.evenTile x))
          (regsAt u).1 true).dom := by
  let u := v ++ [Digit.three]
  change ∃ z : Site, _ ∧ _
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := JointRot.regs_some u hn
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let x : Site := (1,0) + if plus then 0 else texV2 p
  have hP : SiteInduction.curO U = p := (JointRot.parents_of_regs u).1 U hU
  have hQ : SiteInduction.curE V = q := (JointRot.parents_of_regs u).2 V hV
  change (regsAt u).1 = some U at hU
  change (regsAt u).2 = some V at hV
  refine ⟨pSubOff u plus + x, ?_, ?_⟩
  · rw [hV]
    change pSubOff u plus + x - q0Off u (oppSub plus) ∈ Standard.evenTile V
    rw [CorrectedCellsBands.even_band, hQ]
    have hqv := (parentsAt_valid v).even_bounds.1
    have hnv := (parentsAt_valid v).even_bounds.2.1
    have hden : 2*p.den < q.den := by
      dsimp only [p,q,u]
      rw [parentsAt_append_singleton]
      simp only [Parents.step, Parents.current, Parents.combine, one_mul]
      omega
    have hnum : 2*p.num ≤ q.num := by
      dsimp only [p,q,u]
      rw [parentsAt_append_singleton]
      simp only [Parents.step, Parents.current, Parents.combine, one_mul]
      omega
    have hz := q_contact_band p q (parentsAt_valid u).odd_bounds (parentsAt_valid u).even_bounds
      (parentsAt_valid u).even_parity hden hnum (LDisjointArith.det_u u) plus
    convert hz using 1
    cases plus <;> cases h : W1Odd u <;>
      simp [pSubOff, q0Off, oppSub, SurgicalDict.offsetQ0, x, p, q, vP1, vP2, vQ1, vQ2, h] <;> abel
  · rw [hU]
    change pSubOff u plus + x - pSubOff u plus ∈ Standard.oddTile U
    rw [add_comm (pSubOff u plus) x, add_sub_cancel_right, CorrectedCellsBands.odd_band, hP]
    have hx := one_add_v_band 2 (by decide) p (parentsAt_valid u).odd_bounds (!plus)
    cases plus <;> simpa [x, texV1Odd, texV1Even, Prod.smul_mk, zsmul_eq_mul] using hx

/-- At a non-base head register after a `2`, the two sub-copies cover the opposite overlap
and share a site when the word ends in `3`. -/
theorem opp_sub_std2_of_nonbase_head (x : Digit) (xs u : Word) (base : ¬ Standard.IsBase (x :: xs))
    (pre : CorrectedEvenPlacement.stemPrefix u = (x :: xs) ++ [CorrectedPlacementFrames.exit false])
    (hn : ¬ Standard.IsBase u) (h3 : u.getLast? = some Digit.three) (plus : Bool) :
    (∀ y ∈ evenLCells u plus false, y - oppStd (u ++ [Digit.three]) plus ∈ Standard.evenTile u →
      y - oppStd (u ++ [Digit.three]) plus - q0Off u (oppSub plus) ∈
        (regOdo cellData (fun x => domOdo (Standard.oddTile x)) (fun x => domOdo (Standard.evenTile x))
          (regsAt u).2 false).dom ∨
      y - oppStd (u ++ [Digit.three]) plus - pSubOff u plus ∈
        (regOdo cellData (fun x => domOdo (Standard.oddTile x)) (fun x => domOdo (Standard.evenTile x))
          (regsAt u).1 true).dom) ∧
    ∃ z : Site, z - q0Off u (oppSub plus) ∈
        (regOdo cellData (fun x => domOdo (Standard.oddTile x)) (fun x => domOdo (Standard.evenTile x))
          (regsAt u).2 false).dom ∧
      z - pSubOff u plus ∈
        (regOdo cellData (fun x => domOdo (Standard.oddTile x)) (fun x => domOdo (Standard.evenTile x))
          (regsAt u).1 true).dom := by
  refine ⟨?_, ?_⟩
  · intro y hy hd
    exact LOpp2Short.opp_sub2 x xs u base pre plus y hy hd
  · obtain ⟨v, rfl⟩ : ∃ v, u = v ++ [Digit.three] :=
      ⟨u.dropLast, (List.dropLast_append_getLast? _ h3).symm⟩
    exact opposite_subcopies_meet v hn plus

end FLatticePaper.Tiles.LOppContact
