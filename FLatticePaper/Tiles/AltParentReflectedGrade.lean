import FLatticePaper.Tiles.AltParentSharedGrade

/-! Conversion of the strict register inequality to a reflected horizontal grade in the physical tile. -/

namespace FLatticePaper.Tiles.AltParentReflectedGrade

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles JointFamily Standard
open CorrectedCellsBands CorrectedWordCoverage CorrectedPlacementFrames CorrectedPlacedDiagram
open CorrectedRegisterDiagram CorrectedRegisterWords CorrectedDomainLattice AltParentSharedFrame

/-- The horizontal coordinate is doubled so the map is linear on both checkerboards. -/
def raw (p : Fraction) (v : Site) : Site :=
  ((p.den+p.num)*v.1+(p.den-p.num)*v.2,p.den*v.2-p.num*v.1)

theorem raw_add (p : Fraction) (v w : Site) : raw p (v+w)=raw p v+raw p w := by
  ext <;> simp [raw] <;> ring

theorem raw_sub (p : Fraction) (v w : Site) : raw p (v-w)=raw p v-raw p w := by
  ext <;> simp [raw] <;> ring

theorem raw_image {p : Fraction} {v V : Site} (h : Image p v V) :
    raw p v=(2*V.1,V.2) := by
  rw [←h.eqn]
  exact Prod.ext (twice_first p v h.even).symm rfl

theorem raw_det (p : Fraction) (u v : Site) :
    scale p*cross u v=cross (raw p u) (raw p v) := by
  simp only [scale,cross,raw]
  ring

private theorem raw_displacement (p : Fraction) (z c v C : Site) (e T : ℤ)
    (ic : Image p c C) (iv : Image p v (e,2*T)) :
    let Z := chart p (representative z)
    let par := oddSite z
    raw p (z-c-v-(1,-1)) =
      (2*(Z.1-C.1-e)+(if par then 0 else -(p.den+p.num))+(p.den-p.num),
       Z.2-C.2-2*T+p.den+(if par then 0 else p.num)) := by
  intro Z par
  have base : Image p (representative z) Z := ⟨representative_even z,rfl⟩
  have shift := raw_image base
  change raw p (z-CorrectedBandFaces.reference z)=(2*Z.1,Z.2) at shift
  rw [raw_sub] at shift
  have hz : raw p z=(2*Z.1,Z.2)+raw p (CorrectedBandFaces.reference z) := sub_eq_iff_eq_add.mp shift
  rw [raw_sub,raw_sub,raw_sub,hz,raw_image ic,raw_image iv]
  cases h : oddSite z <;> ext <;> simp [par,h,raw,CorrectedBandFaces.reference] <;> ring

/-- On the portion of a head in the even grandparent alone, the reflected grade is positive. -/
theorem physical (x : Digit) (xs : Word) (hw : ¬ IsBase (x::xs)) (z : Site) :
    let w := x::xs
    let t := w++[Digit.two]
    let e := -(parentsAt w).odd.det (parentsAt w).even
    let B := block false (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) e
    ((B 1).mem z ∨ (B 2).mem z) → (B 4).mem z → ¬(B 3).mem z →
      0<cross (B 4).a (z-(B 4).c-(B 4).b-(1,-1)) := by
  intro w t e B heads hz ng
  let p := (parentsAt w).current .odd
  let r := register (parentsAt w) false 1 (chart p (representative z))
  let par := oddSite z
  obtain ⟨reg,sign,mult,lat,test,proj⟩ := at_site x xs false hw z
  have bound := AltParentSharedGrade.positive r e par (firstSector x) ⟨reg,mult,lat⟩ sign
    (heads.imp (test 1).mp (test 2).mp) ((test 4).mp hz) (fun h => ng ((test 3).mpr h))
  let S := shape false r e 4
  have ic : Image p (B 4).c S.corner := (proj 4).corner
  have iu : Image p (B 4).a (r.T,e) := (proj 4).horizontal
  have iv : Image p (B 4).b (e,2*r.T) := (proj 4).vertical
  have m : 0<scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) reg.scale
  have prod := raw_det p (B 4).a (z-(B 4).c-(B 4).b-(1,-1))
  rw [raw_image iu,raw_displacement p z _ _ _ e r.T ic iv] at prod
  change scale p*cross (B 4).a (z-(B 4).c-(B 4).b-(1,-1)) =
    2*r.T*AltParentSharedBounds.height r e par-AltParentSharedBounds.horizontal r e par at prod
  exact (mul_pos_iff_of_pos_left m).mp (prod.symm ▸ sub_pos.mpr bound)

end FLatticePaper.Tiles.AltParentReflectedGrade
