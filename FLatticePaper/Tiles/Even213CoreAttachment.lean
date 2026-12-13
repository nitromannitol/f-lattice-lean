import FLatticePaper.Tiles.Even213TightReader

/-! Bounding-box reduction for attaching the literal even [two,one,three] tight cells. -/
namespace FLatticePaper.Tiles.Even213CoreAttachment
open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open SiteInduction Even213CoreConnectivity Even213TightReader

/-- Coarse arithmetic bounds for the actual odd parent. -/
theorem odd_bounds (z : GInt) (h : InH (⟨2,3⟩ : Fraction) z) :
    -1 ≤ z.1 ∧ z.1 ≤ 7 ∧ 0 ≤ z.2 ∧ z.2 ≤ 10 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

/-- Coarse arithmetic bounds for the actual even parent. -/
theorem even_bounds (z : GInt) (h : InH (⟨7,11⟩ : Fraction) z) :
    -4 ≤ z.1 ∧ z.1 ≤ 12 ∧ 0 ≤ z.2 ∧ z.2 ≤ 26 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

/-- The six placed parent reads lie in a finite site box. -/
theorem site_bounds (z : GInt) (h : siteProp z) :
    -5 ≤ z.1 ∧ z.1 ≤ 28 ∧ 0 ≤ z.2 ∧ z.2 ≤ 47 := by
  simp only [siteProp] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := odd_bounds _ h | have hh := even_bounds _ h
  all_goals try simp only [Prod.fst_sub,Prod.snd_sub] at hh
  all_goals omega

/-- Every actual tight cell lies in the corresponding bounded box. -/
theorem tight_bounds (c : GInt) (hc : c ∈ tight) :
    -5 ≤ c.1 ∧ c.1 ≤ 27 ∧ 0 ≤ c.2 ∧ c.2 ≤ 46 := by
  have h := (tight_iff c).mp hc
  simp only [cellRead,Bool.and_eq_true,siteRead,decide_eq_true_eq,and_assoc] at h
  have h0 := site_bounds c h.1
  have h3 := site_bounds (c + (gOne + gI)) h.2.2.2
  simp only [Prod.fst_add,Prod.snd_add,gOne,gI] at h3
  omega

/-- Test one bounded block of rows for attachment to the core. -/
def checkRows (start count : ℕ) : Bool :=
  (List.range count).all fun y => (List.range 33).all fun x =>
    neighborCheck (((x : ℤ) - 5), (((start + y : ℕ) : ℤ)))

/-- A passing block attaches every actual tight cell in its rows. -/
theorem checkRows_sound (start count : ℕ) (hblock : checkRows start count = true)
    (c : GInt) (hc : c ∈ tight) (hlo : (start : ℤ) ≤ c.2)
    (hhi : c.2 < ((start + count : ℕ) : ℤ)) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  obtain ⟨u,v⟩ := c
  have hb := tight_bounds (u,v) hc
  let x : ℕ := (u + 5).toNat
  let y : ℕ := (v - (start : ℤ)).toNat
  have hx : x < 33 := by dsimp [x]; omega
  have hy : y < count := by dsimp [y]; simp only [Nat.cast_add] at hhi; omega
  have heq : ((x : ℤ) - 5, ((start + y : ℕ) : ℤ)) = (u,v) := by
    simp only [Prod.mk.injEq,Nat.cast_add]
    constructor <;> dsimp [x,y] <;> omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hblock y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx)
  change neighborCheck ((x : ℤ) - 5, ((start + y : ℕ) : ℤ)) = true at h
  rw [heq] at h
  exact neighborCheck_sound (u,v) hc h

end FLatticePaper.Tiles.Even213CoreAttachment
