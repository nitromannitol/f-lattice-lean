import FLatticePaper.Tiles.CorrectedAlternatePolygons

/-! Consecutive head indices at a fixed site of a column of alternate tiles. -/

namespace FLatticePaper.Tiles.AlternateHeadIntervals

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands CorrectedAlternatePolygons

private theorem even_shift (z b g : Site) (j : ℤ)
    (hb : (b.1+b.2)%2=0) (hg : (g.1+g.2)%2=0) :
    oddSite (z-j • b-g) = oddSite z := by
  have e : (z-j • b-g).1+(z-j • b-g).2 = z.1+z.2-j*(b.1+b.2)-(g.1+g.2) := by
    change z.1-j*b.1-g.1+(z.2-j*b.2-g.2)=_; ring
  simp only [oddSite,e,Int.sub_emod,Int.mul_emod,hb,hg,mul_zero,Int.zero_emod,sub_zero,Int.emod_emod]

private theorem chart (z a b g : Site) (j : ℤ)
    (hb : (b.1+b.2)%2=0) (hg : (g.1+g.2)%2=0) :
    let t := allowances a b (oddSite z)
    Band a b 0 0 (z-j • b-g) ↔
      t.1 ≤ cross a z-j*cross a b-cross a g ∧ cross a z-j*cross a b-cross a g ≤ t.2.1 ∧
      t.2.2.1 ≤ cross z b-cross g b ∧ cross z b-cross g b ≤ t.2.2.2 := by
  intro t
  have h₁ : cross a (z-j • b-g) = cross a z-j*cross a b-cross a g := by
    change a.1*(z.2-j*b.2-g.2)-a.2*(z.1-j*b.1-g.1)=_; dsimp [cross]; ring
  have h₂ : cross (z-j • b-g) b = cross z b-cross g b := by
    change (z.1-j*b.1-g.1)*b.2-(z.2-j*b.2-g.2)*b.1=_; dsimp [cross]; ring
  simp only [Band,even_shift z b g j hb hg,h₁,h₂,Nat.cast_zero,zero_mul,add_zero,t]

private theorem next_site {a b g z : Site} (hb : (b.1+b.2)%2=0)
    (hg : (g.1+g.2)%2=0) (lo : 0 ≤ cross a g) (hi : cross a g ≤ cross a b) :
    let inside := fun j : ℤ => Band a b 0 0 (z-j • b) ∨ Band a b 0 0 (z-j • b-g)
    ∀ i j k, i≤j → j≤k → inside i → inside k → inside j := by
  intro inside i j k ij jk start finish
  rcases eq_or_lt_of_le jk with rfl|jk
  · exact finish
  let gap := fun t : Bool => if t then g else 0
  have rep (l : ℤ) : inside l ↔ ∃ t, Band a b 0 0 (z-l • b-gap t) := by
    constructor
    · rintro (h|h)
      · exact ⟨false,by simpa [gap] using h⟩
      · exact ⟨true,h⟩
    · rintro ⟨t,h⟩
      cases t
      · exact Or.inl (by simpa [gap] using h)
      · exact Or.inr h
  have parity (t : Bool) : ((gap t).1+(gap t).2)%2=0 := by cases t <;> simp [gap,hg]
  have bound (t : Bool) : 0≤cross a (gap t) ∧ cross a (gap t)≤cross a b := by
    cases t
    · simpa [gap,cross] using (show 0≤(0:ℤ) ∧ 0≤cross a b from ⟨le_rfl,lo.trans hi⟩)
    · exact ⟨lo,hi⟩
  obtain ⟨t,first⟩ := (rep i).mp start
  obtain ⟨u,last⟩ := (rep k).mp finish
  obtain ⟨_,upper,l,r⟩ := (chart z a b (gap t) i hb (parity t)).mp first
  have lower := ((chart z a b (gap u) k hb (parity u)).mp last).1
  have m := lo.trans hi
  have ii := mul_le_mul_of_nonneg_right ij m
  have kk := mul_le_mul_of_nonneg_right (show j+1≤k by omega) m
  rw [add_mul,one_mul] at kk
  apply (rep j).mpr
  refine ⟨t,(chart z a b (gap t) j hb (parity t)).mpr ⟨?_,?_,l,r⟩⟩
  · linarith only [kk,lower,(bound t).2,(bound u).1]
  · linarith only [ii,upper]

private theorem offset {w : Word} (hn : ¬ IsBase w) :
    let a := vP1 w+vQ1 w
    let b := vP2 w+vQ2 w
    let e := -(parentsAt w).odd.det (parentsAt w).even
    let g := vP2 w+e • vQ1 w
    (b.1+b.2)%2=0 ∧ (g.1+g.2)%2=0 ∧ 0≤cross a g ∧ cross a g≤cross a b := by
  intro a b e g
  obtain ⟨pn,pd,qn,qd⟩ := SiteScope.proper_of_not_base w hn
  have even := (parentsAt_valid w).even_parity
  have q : cross a (e • vQ1 w)=2 := by
    have det := (parentsAt_valid w).unit_det
    rcases det with d|d
    all_goals dsimp only [e]; rw [d]
    all_goals simp [a,vP1,vQ1,texV1Odd,texV1Even,cross,Fraction.det] at d ⊢
    all_goals linarith only [d]
  have xs : 2≤a.1 ∧ 0≤a.2 := by
    dsimp [a,vP1,vQ1,texV1Odd,texV1Even]; omega
  have side (t : Fraction) (n : 0<t.num) (d : t.num<t.den) : 2≤cross a (texV2 t) := by
    have y := mul_le_mul_of_nonneg_left (show 1≤t.num+t.den by omega) (show 0≤a.1 by omega)
    have x := mul_nonpos_of_nonneg_of_nonpos xs.2 (show t.num-t.den≤0 by omega)
    change 2≤a.1*(t.num+t.den)-a.2*(t.num-t.den)
    linarith only [y,x,xs.1]
  have p := side _ pn pd
  have q' := side _ qn qd
  have G : cross a g = cross a (vP2 w)+2 := by
    change cross a (vP2 w+e • vQ1 w) = _
    rw [←q]; unfold cross; simp only [Prod.fst_add,Prod.snd_add]; ring
  have B : cross a b = cross a (vP2 w)+cross a (vQ2 w) := by
    dsimp only [b,cross,Prod.fst_add,Prod.snd_add]; ring
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [b,vP2,vQ2,texV2]; omega
  · rcases (parentsAt_valid w).unit_det with d|d
    all_goals simp [g,e,d,vP2,vQ1,texV2,texV1Even] at ⊢
    all_goals change ((parentsAt w).even.num+(parentsAt w).even.den)%2=0 at even
    all_goals omega
  · rw [G]; change 2≤cross a (vP2 w) at p; omega
  · rw [G,B]; change 2≤cross a (vQ2 w) at q'; omega

/-- If a site lies in two copies of an odd alternate in its transverse column, it lies in
every copy between them. -/
theorem intermediate (w : Word) (hn : ¬IsBase w) (mixed : MixedAt w false) (z : Site)
    (i j k : ℤ) (ij : i≤j) (jk : j≤k) :
    let b := vP2 w+vQ2 w
    z-i • b ∈ altOddT w → z-k • b ∈ altOddT w → z-j • b ∈ altOddT w := by
  intro b first last
  obtain ⟨hb,hg,lo,hi⟩ := offset hn
  exact (mixed _).mpr (next_site hb hg lo hi i j k ij jk ((mixed _).mp first) ((mixed _).mp last))

end FLatticePaper.Tiles.AlternateHeadIntervals
