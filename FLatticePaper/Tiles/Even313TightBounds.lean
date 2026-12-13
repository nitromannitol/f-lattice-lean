import FLatticePaper.Tiles.Even313TightReader

/-! Bounding-box reduction for attaching the literal even [three,one,three] tight cells. -/
namespace FLatticePaper.Tiles.Even313TightBounds
open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open SiteInduction Even313CoreConnectivity Even313TightReader

/-- Coarse arithmetic bounds for the actual odd parent. -/
theorem odd_bounds (z : GInt) (h : InH (⟨1,4⟩ : Fraction) z) :
    -3 ≤ z.1 ∧ z.1 ≤ 9 ∧ 0 ≤ z.2 ∧ z.2 ≤ 6 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

/-- Coarse arithmetic bounds for the actual even parent. -/
theorem even_bounds (z : GInt) (h : InH (⟨3,13⟩ : Fraction) z) :
    -10 ≤ z.1 ∧ z.1 ≤ 14 ∧ 0 ≤ z.2 ∧ z.2 ≤ 18 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

/-- The six placed parent reads lie in a finite site box. -/
theorem site_bounds (z : GInt) (h : siteProp z) :
    -13 ≤ z.1 ∧ z.1 ≤ 32 ∧ 0 ≤ z.2 ∧ z.2 ≤ 33 := by
  simp only [siteProp] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := odd_bounds _ h | have hh := even_bounds _ h
  all_goals try simp only [Prod.fst_sub,Prod.snd_sub] at hh
  all_goals omega

/-- Every actual tight cell lies in the corresponding bounded box. -/
theorem tight_bounds (c : GInt) (hc : c ∈ tight) :
    -13 ≤ c.1 ∧ c.1 ≤ 31 ∧ 0 ≤ c.2 ∧ c.2 ≤ 32 := by
  have h := (tight_iff c).mp hc
  simp only [cellRead,Bool.and_eq_true,siteRead,decide_eq_true_eq,and_assoc] at h
  have h0 := site_bounds c h.1
  have h3 := site_bounds (c + (gOne + gI)) h.2.2.2
  simp only [Prod.fst_add,Prod.snd_add,gOne,gI] at h3
  omega

end FLatticePaper.Tiles.Even313TightBounds
