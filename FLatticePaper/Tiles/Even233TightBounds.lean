import FLatticePaper.Tiles.Even233TightReader

/-! Bounding-box reduction for attaching the literal even [two,three,three] tight cells. -/
namespace FLatticePaper.Tiles.Even233TightBounds
open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open SiteInduction Even233CoreConnectivity Even233TightReader

/-- Coarse arithmetic bounds for the actual odd parent. -/
theorem odd_bounds (z : GInt) (h : InH (⟨1,2⟩ : Fraction) z) :
    -1 ≤ z.1 ∧ z.1 ≤ 5 ∧ 0 ≤ z.2 ∧ z.2 ≤ 5 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

/-- Coarse arithmetic bounds for the actual even parent. -/
theorem even_bounds (z : GInt) (h : InH (⟨5,9⟩ : Fraction) z) :
    -4 ≤ z.1 ∧ z.1 ≤ 10 ∧ 0 ≤ z.2 ∧ z.2 ≤ 20 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

/-- The six placed parent reads lie in a finite site box. -/
theorem site_bounds (z : GInt) (h : siteProp z) :
    -15 ≤ z.1 ∧ z.1 ≤ 14 ∧ -2 ≤ z.2 ∧ z.2 ≤ 25 := by
  simp only [siteProp] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := odd_bounds _ h | have hh := even_bounds _ h
  all_goals try simp only [Prod.fst_sub,Prod.snd_sub] at hh
  all_goals omega

/-- Every actual tight cell lies in the corresponding bounded box. -/
theorem tight_bounds (c : GInt) (hc : c ∈ tight) :
    -15 ≤ c.1 ∧ c.1 ≤ 13 ∧ -2 ≤ c.2 ∧ c.2 ≤ 24 := by
  have h := (tight_iff c).mp hc
  simp only [cellRead,Bool.and_eq_true,siteRead,decide_eq_true_eq,and_assoc] at h
  have h0 := site_bounds c h.1
  have h3 := site_bounds (c + (gOne + gI)) h.2.2.2
  simp only [Prod.fst_add,Prod.snd_add,gOne,gI] at h3
  omega

end FLatticePaper.Tiles.Even233TightBounds
