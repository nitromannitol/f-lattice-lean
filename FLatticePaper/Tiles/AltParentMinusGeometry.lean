import FLatticePaper.Tiles.AltParentMinusOneGrade
import FLatticePaper.Tiles.AltParentMinusTwoGrade
import FLatticePaper.Tiles.AltParentMinusOneBounds
import FLatticePaper.Tiles.AltParentMinusTwoBounds
import FLatticePaper.Tiles.AltParentReflectedGrade

/-! The two common subtiles and the vertical-string test at the actual negative even interface. -/

namespace FLatticePaper.Tiles.AltParentMinusGeometry

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles JointFamily Standard
open CorrectedCellsBands CorrectedPlacementFrames CorrectedWordCoverage CorrectedRegisterWords
open CorrectedDomainLattice CorrectedPlacedDiagram AltParentMinusFrame AltParentMinusBounds
open FLatticePaper.Tiles.AltParentReflectedGrade (raw raw_image raw_det raw_add raw_sub)

def reflect (b : Bool) (a v z : Site) := if b then a+v+(1,-1)-z else z

def cutoff (par : Bool) : Site := if par then (1,0) else (1,1)

/-- Subtract an even corner without changing the checkerboard. -/
theorem parity (z c : Site) (hc : (c.1+c.2)%2=0) : oddSite (z-c)=oddSite z := by
  have h : (z-c).1+(z-c).2=(z.1+z.2)-(c.1+c.2) := by change z.1-c.1+(z.2-c.2)=_; ring
  simp only [oddSite,h,Int.sub_emod,hc,sub_zero,Int.emod_emod]

theorem physical (x : Digit) (xs : Word) (one : Bool) (hw : ¬ IsBase (x::xs)) (z : Site) :
    let w := x::xs
    let t := w++[exit one]
    let e := -(parentsAt w).odd.det (parentsAt w).even
    let B := block one (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) e
    (B 0).mem z → ((B 1).mem z ∨ (B 2).mem z) →
      ((B 3).mem z ∧ cross (reflect (right one e) (B 3).a (B 3).b (z-(B 3).c)-
          cutoff (oddSite (z-(B 3).c))) (B 3).b<0) ∨ (B 4).mem z := by
  intro w t e B hs heads
  let p := (parentsAt w).current .odd
  let Z := chart p (representative z)
  let r := register (parentsAt w) one 1 Z
  let par := oddSite z
  let sec := firstSector x
  obtain ⟨reg,sg,mult,lat,test,proj⟩ := at_site x xs one hw z
  have frame : AltParentMinusBounds.Frame one r e par sec := ⟨reg,mult,lat⟩
  have cover : AltParentSharedFrame.Cover (fun i => (shape one r e i).contains r par sec) := by
    cases one
    · exact AltParentMinusTwoBounds.cover _ _ _ _ reg sg mult lat
    · exact AltParentMinusOneBounds.cover _ _ _ _ reg sg mult lat
  have bounds := cover ((test 0).mp hs) (heads.imp (test 1).mp (test 2).mp)
  rcases bounds with g|q
  · left
    refine ⟨(test 3).mpr g,?_⟩
    have gr : signed one r e par<level one r e par*width one r := by
      cases one
      · exact AltParentMinusTwoGrade.bound _ _ _ _ frame sg ((test 0).mp hs)
          (heads.imp (test 1).mp (test 2).mp) g
      · exact AltParentMinusOneGrade.bound _ _ _ _ frame sg ((test 0).mp hs)
          (heads.imp (test 1).mp (test 2).mp) g
    have ic : Image p (B 3).c (shape one r e 3).corner := (proj 3).corner
    have ia : Image p (B 3).a (shape one r e 3).a := (proj 3).horizontal
    have iv : Image p (B 3).b (shape one r e 3).b := (proj 3).vertical
    let G := shape one r e 3
    let u := reflect (right one e) (B 3).a (B 3).b (z-(B 3).c)-cutoff (oddSite (z-(B 3).c))
    have coord : raw p u=testPoint one r e par := by
      have base : Image p (representative z) Z := ⟨representative_even z,rfl⟩
      have shift := raw_image base
      change raw p (z-CorrectedBandFaces.reference z)=(2*Z.1,Z.2) at shift
      rw [raw_sub] at shift
      have hz := sub_eq_iff_eq_add.mp shift
      have point : raw p (z-(B 3).c)=doubleX ((r.X,r.Y)-G.corner)+pixel r (if par then (1,0) else 0) := by
        rw [raw_sub,hz,raw_image ic]
        change (2*r.X,r.Y)+pixel r (if par then (1,0) else 0)-(2*G.corner.1,G.corner.2)=_
        ext <;> simp [doubleX] <;> ring
      dsimp only [u,reflect]
      rw [parity z (B 3).c ic.even,raw_sub]
      by_cases b : right one e=true
      · simp only [b,if_true,raw_sub,raw_add,raw_image ia,raw_image iv,point,testPoint]
        change (2*G.a.1,G.a.2)+(2*G.b.1,G.b.2)+raw p (1,-1)-
            (doubleX ((r.X,r.Y)-G.corner)+pixel r (if par then (1,0) else 0))-raw p (cutoff par) =
          doubleX (G.a+G.b)+pixel r (1,-1)-
            (doubleX ((r.X,r.Y)-G.corner)+pixel r (if par then (1,0) else 0))-pixel r (cutoff par)
        ext <;> by_cases hp : par=true <;>
          simp [hp,doubleX,pixel,raw,cutoff,show r.n=p.num from rfl,show r.d=p.den from rfl] <;> ring
      · simp only [b,Bool.false_eq_true,↓reduceIte,point,testPoint]
        all_goals rfl
    have col : raw p (B 3).b=(-(2*e),width one r) := by
      rw [raw_image iv]
      cases one <;> ext <;> simp [shape,directions,AltParentSharedFrame.shape,AltParentSharedFrame.block,
        CorrectedRegisterDiagram.orientation,width]
    have eq := raw_det p u (B 3).b
    rw [coord,col] at eq
    have m : 0<scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) reg.scale
    have key : scale p*cross u (B 3).b<0 := by
      rw [eq]
      change (testPoint one r e par).1*width one r-(testPoint one r e par).2* -(2*e)<0
      dsimp only [signed,level] at gr
      linarith only [gr]
    change cross u (B 3).b<0
    by_contra hc
    have nn := mul_nonneg m.le (not_lt.mp hc)
    linarith only [nn,key]
  · exact Or.inr ((test 4).mpr q)

end FLatticePaper.Tiles.AltParentMinusGeometry
