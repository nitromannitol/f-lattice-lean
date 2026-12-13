import FLatticePaper.Tiles.CorrectedMixedPlacement

/-! The positive even grandparent and its vertical translate at a two exit. -/

namespace FLatticePaper.Tiles.AltParentLowerFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open CorrectedEvenPlacement CorrectedDomainLattice CorrectedRegisterDiagram CorrectedRegisterWords
open CorrectedRegisterLattice CorrectedPlacementFrames CorrectedPlacedDiagram CorrectedWordCoverage

/-- The standard copy is the even grandparent at a two exit. At a one exit the
standard copy is the odd child, and both adjacent even grandparents are needed. -/
inductive Contact where
  | afterTwo
  | afterOne (upper : Bool)

/-- The standard copy, the two polygons of the alternate head, and the selected grandparent. -/
def block (kind : Contact) (a b u v : Site) (e : ℤ) (i : ℕ) : Block :=
  let top := a+b-u
  let h := match kind with
    | .afterTwo => if e=1 then v else u+u+v
    | .afterOne _ => if e=1 then top else b+u
  match i with
  | 0 => match kind with
    | .afterTwo => ⟨if e=1 then 0 else a,u,v,0,0⟩
    | .afterOne _ => ⟨if e=1 then 0 else a-u,a,b,0,0⟩
  | 1 => ⟨h,a-u,b,0,0⟩
  | 2 => ⟨h+(b-v)+e • u,a-u,b,0,0⟩
  | _ => match kind with
    | .afterTwo => ⟨(if e=1 then 0 else a)+v,u,v,0,0⟩
    | .afterOne high => ⟨if high then top else top-v,u,v,0,0⟩

def shape (kind : Contact) (r : Register) (e : ℤ) (i : ℕ) : Shape :=
  let q := block kind (r.M,0) (0,r.M) (r.T,e) (e,2*r.T) e i
  ⟨q.c,q.a,q.b,0,0⟩

private theorem all_contacts (P : Contact → Prop) (t : P .afterTwo)
    (lo : P (.afterOne false)) (hi : P (.afterOne true)) : ∀ c, P c
  | .afterTwo => t
  | .afterOne false => lo
  | .afterOne true => hi

private theorem images (kind : Contact) (p : Fraction) (g : Periods) (r : Register) (e : ℤ) (F : Frame p r e g 1) (i : Fin 4) :
    Projects p (block kind g.a g.b g.u g.v e i.val) (shape kind r e i.val) := by
  revert kind
  apply all_contacts <;> fin_cases i <;> constructor
  all_goals dsimp [block,shape,-Prod.mk_add_mk,-Prod.mk_sub_mk,-Prod.smul_mk]
  all_goals try split_ifs
  all_goals try simp only [Nat.cast_zero,zero_smul]
  all_goals repeat' first | exact F.a | exact F.b | exact F.u | exact F.v | exact Image.zero _
                          | apply Image.add | apply Image.sub | apply Image.smul

private theorem periods (kind : Contact) (i : Fin 4) : FromPeriods false (fun r e => shape kind r e i.val) := by
  revert kind
  apply all_contacts <;> intro L r e a b u v _ _
  all_goals change ((r.T,e) : Site) ∈ L at u
  all_goals change ((e,2*r.T) : Site) ∈ L at v
  all_goals fin_cases i <;> constructor
  all_goals dsimp [shape,block,-Prod.mk_add_mk,-Prod.mk_sub_mk,-Prod.smul_mk]
  all_goals try split_ifs
  all_goals repeat' first | assumption | exact L.zero_mem | apply L.add_mem | apply L.sub_mem | apply L.zsmul_mem

private theorem fits (kind : Contact) (r : Register) (e : ℤ) (sign : e=1 ∨ e= -1) (par : Bool) (sec : Fin 3)
    (h : Regular r false sec) (i : Fin 4) : CorrectedRegisterFaces.Fits ((shape kind r e i.val).probe r par sec) := by
  have hn := h.num
  have hd := h.den
  obtain ⟨t,c⟩ := CorrectedRegisterWidths.register_widths h
  refine CorrectedRegisterWidths.fits _ _ hn (by omega) ?_ par sec
  revert kind
  apply all_contacts <;> fin_cases i <;> rcases sign with rfl|rfl <;> constructor
  all_goals norm_num [shape,block] <;> omega

def Cover (P : ℕ → Prop) : Prop := P 0 → (P 1 ∨ P 2) → P 3

/-- An implication on the four register polygons gives the same implication at the physical site. -/
theorem physical (kind : Contact) (x : Digit) (xs : Word) (hw : ¬ IsBase (x::xs)) (z : Site)
    (arithmetic : ∀ (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3),
      Regular r false sec → (e=1 ∨ e= -1) → r.M ∣ r.S →
      (∀ i : Fin 4, (shape kind r e i.val).lattice r e par sec) →
      Cover (fun i => (shape kind r e i).contains r par sec)) :
    let v := (x::xs)++[Digit.two]
    let e := -(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even
    Cover (fun i => (block kind (vP1 v) (vP2 v) (vQ1 v) (vQ2 v) e i).mem z) := by
  intro v e
  let P := parentsAt (x::xs)
  let p := P.current .odd
  let r := register P false 1 (chart p (representative z))
  let g := CorrectedEvenPlacement.periods v
  let par := CorrectedCellsBands.oddSite z
  let sec := firstSector x
  have h : Regular r false sec := regular x xs hw false 1 (by decide) _
  have sg : e=1 ∨ e= -1 := by rcases (parentsAt_valid (x::xs)).unit_det with a|a <;> simp [e,a]
  have ht := arithmetic r e par sec h sg (dvd_mul_left r.M (1:ℤ)) (fun i =>
    CorrectedRegisterLattice.from_periods (x::xs) false par sec 1 (representative z) (representative_even z)
      (fun R E => shape kind R E i.val) (periods kind i))
  have pre : stemPrefix v=v := CorrectedMixedPlacement.stem_at_exit (x::xs) false
  have F := CorrectedPlacementFrames.word v (x::xs) false pre (chart p (representative z))
  dsimp only at F
  rw [show length v=1 from CorrectedMixedPlacement.run (x::xs) false] at F
  have hm : 0<scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) h.scale
  have eq (i : Fin 4) : (block kind g.a g.b g.u g.v e i.val).mem z ↔ (shape kind r e i.val).contains r par sec := by
    have P₀ : CorrectedPhysicalFaces.Aligned g.a g.b sec := CorrectedMixedPlacement.aligned x xs false true e 1
    have Q : CorrectedPhysicalFaces.Aligned g.u g.v sec := CorrectedMixedPlacement.aligned x xs false true e 3
    have H : CorrectedPhysicalFaces.Aligned (g.a-g.u) g.b sec := CorrectedMixedPlacement.aligned x xs false true e 7
    have aligned : CorrectedPhysicalFaces.Aligned (block kind g.a g.b g.u g.v e i.val).a
        (block kind g.a g.b g.u g.v e i.val).b sec := by
      cases kind with
      | afterTwo => fin_cases i; exacts [Q,H,H,Q]
      | afterOne _ => fin_cases i; exacts [P₀,H,H,Q]
    exact (Projects.band_iff (r := r) z sec (images kind p g r e F i) aligned hm rfl).trans
      (CorrectedRegisterFaces.shape_iff _ _ _ _ (fits kind r e sg par sec h i))
  have gv : g.a=vP1 v ∧ g.b=vP2 v ∧ g.u=vQ1 v ∧ g.v=vQ2 v := by
    simp only [g,CorrectedEvenPlacement.periods,pre,and_self]
  change Cover (fun i => (block kind (vP1 v) (vP2 v) (vQ1 v) (vQ2 v) e i).mem z)
  rw [←gv.1,←gv.2.1,←gv.2.2.1,←gv.2.2.2]
  exact fun q h₀ => (eq 3).mpr (ht ((eq 0).mp q) (h₀.imp (eq 1).mp (eq 2).mp))

end FLatticePaper.Tiles.AltParentLowerFrame
