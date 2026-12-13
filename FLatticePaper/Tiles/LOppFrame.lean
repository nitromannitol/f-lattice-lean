import FLatticePaper.Tiles.LSlotFrame

/-! # The short L entry against the opposite full copy, in the register frame

In the odd standard child of `v 3`, after a `1`, the short even L entry of sign `±` meets the full copy of `T(q_1)` opposite
to it only inside one sub-copy of that copy: the even register tile of `v` at the offset `q0Off v (q₁^±)` of the even
standard decomposition of `v`. The pieces of the L entry are those of `LSlotFrame` (`0`-`3`); the opposite copy (`4`) is a
full copy of the corrected diagram and the sub-copy (`5`) has the periods `v_{q,1}`, `v_{q,2}` of `v`. Register
implications give the same implications between the physical blocks (`physical`). -/

namespace FLatticePaper.Tiles.LOppFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedEvenPlacement CorrectedPlacementFrames CorrectedRegisterLattice

/-- The pieces of the short L entry (`0`-`3`), the opposite full copy (`4`) and its sub-copy (`5`), in register
coordinates. -/
def shape (r : Register) (one : Bool) (previous : ℤ) (odd plus : Bool) (i : ℕ) : Shape :=
  let e := orientation one previous
  let C := CorrectedRegisterDiagram.corrected r one previous false
  let a : Site := (r.M,0)
  let b : Site := (0,r.M)
  let F := C (if plus then 1 else 2)
  let off : Site := if plus then (if odd then a else 0) else (if odd then b+b else a+b+b)
  match i with
  | 4 => F
  | 5 => ⟨F.corner+off,((r.S+r.T,e) : Site)-a,((e,2*(r.S+r.T)) : Site)-b-b,0,0⟩
  | _ => LSlotFrame.shape r one previous odd plus i

/-- The same blocks in the common physical frame of the corrected diagram. -/
def block (g : Periods) (N : ℕ) (one : Bool) (prev : ℤ) (odd plus : Bool) (i : ℕ) : Block :=
  let B := diagram g N one prev false
  let F := B (if plus then 1 else 2)
  let off := if plus then (if odd then g.a else 0) else (if odd then g.b+g.b else g.a+g.b+g.b)
  match i with
  | 4 => F
  | 5 => ⟨F.c+off,g.fullU-g.a,g.fullV-g.b-g.b,0,0⟩
  | _ => LSlotFrame.block g N one prev odd plus i

/-! ### Projections, widths, sides and lattice -/

theorem opp_projects {p : Fraction} {r : Register} {g : Periods} {N : ℕ} (one : Bool) (prev : ℤ) (odd plus : Bool)
    (F : Frame p r (orientation one prev) g N) (pos : 0 < N) (S : r.S=(N : ℤ)*r.M) (i : Fin 6) :
    Projects p (block g N one prev odd plus i.val) (shape r one prev odd plus i.val) := by
  have pr (j : Fin 10) := CorrectedPlacedDiagram.projects one false prev F pos S j
  have sl (j : Fin 5) := LSlotFrame.slot_projects one prev odd plus F pos S j
  have z0 := Image.zero p
  have zs (a : Site) : Image p (((0 : ℕ) : ℤ) • a) 0 := by simpa using z0
  fin_cases i
  · exact sl 0
  · exact sl 1
  · exact sl 2
  · exact sl 3
  · cases plus
    · exact pr 2
    · exact pr 1
  · have s1 := F.fullU.sub F.a
    have s2 := (F.fullV.sub F.b).sub F.b
    cases odd <;> cases plus
    · exact ⟨(pr 2).corner.add ((F.a.add F.b).add F.b),s1,s2,zs _,zs _⟩
    · exact ⟨(pr 1).corner.add z0,s1,s2,zs _,zs _⟩
    · exact ⟨(pr 2).corner.add (F.b.add F.b),s1,s2,zs _,zs _⟩
    · exact ⟨(pr 1).corner.add F.a,s1,s2,zs _,zs _⟩

private theorem sizes_sub (r : Register) (h1 : 1 ≤ r.n) (h2 : r.n < r.d) (ht : 2*r.d+r.n ≤ r.T) (hm : r.M ≤ r.S)
    (e : ℤ) (he : |e| ≤ 1) (c : Site) :
    CorrectedRegisterWidths.Sizes r ⟨c,((r.S+r.T,e) : Site)-(r.M,0),((e,2*(r.S+r.T)) : Site)-(0,r.M)-(0,r.M),0,0⟩ := by
  have := abs_le.mp he
  constructor <;> norm_num <;> (try rw [abs_le]) <;> omega

theorem fits (r : Register) (one par : Bool) (prev : ℤ) (sec : Fin 3) (odd plus : Bool) (h : Regular r one sec)
    (hp : prev=1 ∨ prev= -1) (i : Fin 6) :
    CorrectedRegisterFaces.Fits ((shape r one prev odd plus i.val).probe r par sec) := by
  have f (j : Fin 5) := LSlotFrame.fits r one par prev sec odd plus h hp j
  have c (j : Fin 10) := CorrectedDiagramWidths.corrected_fits r one false par prev sec h hp j
  fin_cases i
  · exact f 0
  · exact f 1
  · exact f 2
  · exact f 3
  · cases plus
    · exact c 2
    · exact c 1
  · have n := h.num
    have d := h.den
    obtain ⟨t,_⟩ := CorrectedRegisterWidths.register_widths h
    have he : |orientation one prev| ≤ 1 := by rcases hp with rfl|rfl <;> cases one <;> simp [orientation]
    exact CorrectedRegisterWidths.fits _ _ n (by omega)
      (sizes_sub r n (by omega) t h.run (orientation one prev) he _) par sec

/-- The sides `v_{q,1} = v_{q_1,1} - v_{p,1}` and `v_{q,2} = v_{q_1,2} - 2 v_{p,2}` of the sub-copy are aligned. -/
theorem aligned (x : Digit) (xs v : Word) (one : Bool) (prev : ℤ) (odd plus : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (i : Fin 6) :
    CorrectedPhysicalFaces.Aligned (block (periods v) (length v) one prev odd plus i.val).a
      (block (periods v) (length v) one prev odd plus i.val).b (firstSector x) := by
  have l (j : Fin 5) := LSlotFrame.aligned x xs v one prev odd plus pre j
  have w (j : Fin 10) := CorrectedPlacedSectors.word x xs v one false prev pre j
  fin_cases i
  · exact l 0
  · exact l 1
  · exact l 2
  · exact l 3
  · cases plus
    · exact w 2
    · exact w 1
  · have r3 : CorrectedPhysicalFaces.Aligned (periods v).a (periods v).b (firstSector x) := w 3
    have r5 : CorrectedPhysicalFaces.Aligned (periods v).u (periods v).v (firstSector x) := w 5
    obtain ⟨ha,hb⟩ := r3
    obtain ⟨hu,hv⟩ := r5
    have k : (1 : ℤ) ≤ (length v : ℤ) := by simp [length]
    have eU : (periods v).fullU-(periods v).a = (periods v).u+((length v : ℤ)-1) • (periods v).a := by
      simp only [CorrectedEvenPlacement.periods, sub_smul, one_smul]; abel
    have eV : (periods v).fullV-(periods v).b-(periods v).b =
        (periods v).v+(2*((length v : ℤ)-1)) • (periods v).b := by
      simp only [CorrectedEvenPlacement.periods, mul_sub, mul_one, sub_smul, two_smul]; abel
    change CorrectedPhysicalFaces.Aligned ((periods v).fullU-(periods v).a)
      ((periods v).fullV-(periods v).b-(periods v).b) (firstSector x)
    rw [eU, eV]
    unfold CorrectedPhysicalFaces.Aligned
    have m1 : (0 : ℤ) ≤ (length v : ℤ)-1 := by omega
    have m2 : (0 : ℤ) ≤ 2*((length v : ℤ)-1) := by omega
    constructor
    · split_ifs at ha hu ⊢ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        nlinarith [mul_nonneg m1 (sub_nonneg.mpr ha)]
    · split_ifs at hb hv ⊢ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        nlinarith [mul_nonneg m2 (sub_nonneg.mpr hb)]

set_option maxHeartbeats 400000 in
private theorem placed (L : AddSubgroup Site) (r : Register) (one odd plus : Bool) (prev : ℤ)
    (ha : ((r.M,0) : Site) ∈ L) (hb : ((0,r.M) : Site) ∈ L)
    (hu : ((r.T,orientation one prev) : Site) ∈ L)
    (hv : ((orientation one prev,2*r.T) : Site) ∈ L)
    (hs : ((r.S,0) : Site) ∈ L) (ht : ((0,r.S) : Site) ∈ L) (i : ℕ) (hi : i = 4 ∨ i = 5) :
    Placed L (shape r one prev odd plus i) := by
  let e := orientation one prev
  have fu : ((r.S+r.T,e) : Site) ∈ L := by simpa [e] using L.add_mem hs hu
  have tv : ((0,2*r.S) : Site) ∈ L := by
    convert L.add_mem ht ht using 1
    apply Prod.ext <;> dsimp
    ring
  have fv : ((e,2*(r.S+r.T)) : Site) ∈ L := by
    convert L.add_mem hv tv using 1
    apply Prod.ext <;> dsimp [e] <;> ring
  dsimp only [e] at fu fv
  rcases hi with rfl|rfl <;> cases odd <;> cases plus <;> constructor
  all_goals simp only [shape,CorrectedRegisterDiagram.corrected,Bool.false_eq_true,if_true,if_false]
  all_goals
    repeat' first
      | assumption
      | exact L.zero_mem
      | apply L.add_mem
      | apply L.sub_mem
      | apply L.neg_mem
      | apply L.zsmul_mem
      | split

/-- The shapes are made of the periods. -/
theorem periods_mem (one plus : Bool) (i : ℕ) :
    FromPeriods one (fun r prev => shape r one prev (decide (orientation one prev ≠ 1)) plus i) := by
  intro L r prev ha hb hu hv hs ht
  rcases i with _|_|_|_|_|_|i
  · exact LSlotFrame.periods_mem one plus 0 L r prev ha hb hu hv hs ht
  · exact LSlotFrame.periods_mem one plus 1 L r prev ha hb hu hv hs ht
  · exact LSlotFrame.periods_mem one plus 2 L r prev ha hb hu hv hs ht
  · exact LSlotFrame.periods_mem one plus 3 L r prev ha hb hu hv hs ht
  · exact placed L r one _ plus prev ha hb hu hv hs ht 4 (Or.inl rfl)
  · exact placed L r one _ plus prev ha hb hu hv hs ht 5 (Or.inr rfl)
  · exact LSlotFrame.periods_mem one plus (i+6) L r prev ha hb hu hv hs ht

/-! ### The physical implication -/

/-- At every register point, a piece meets the opposite copy only inside its sub-copy. -/
def Arith (one plus : Bool) : Prop :=
  ∀ (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3), Regular r one sec → (prev=1 ∨ prev= -1) → r.M ∣ r.S →
    (∀ i : Fin 6, (shape r one prev (decide (orientation one prev ≠ 1)) plus i.val).lattice r (orientation one prev)
      par sec) →
    ∀ i : Fin 4, (shape r one prev (decide (orientation one prev ≠ 1)) plus i.val).contains r par sec →
      (shape r one prev (decide (orientation one prev ≠ 1)) plus 4).contains r par sec →
      (shape r one prev (decide (orientation one prev ≠ 1)) plus 5).contains r par sec

/-- **The register implication at the physical site**, at a non-base head word. -/
theorem physical (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one plus : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (arith : Arith one plus) (z : Site) (i : Fin 4) :
    let e := -(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even
    let o := decide (orientation one e ≠ 1)
    let B := block (periods v) (length v) one e o plus
    (B i.val).mem z → (B 4).mem z → (B 5).mem z := by
  intro e o B
  let P := parentsAt (x::xs)
  let p := P.current .odd
  let r := register P one (length v) (chart p (representative z))
  let sec := firstSector x
  let par := CorrectedCellsBands.oddSite z
  have N : 0<length v := Nat.succ_pos _
  have hr : Regular r one sec := regular x xs base one (length v) N _
  have hm : 0 < scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) hr.scale
  have sign : e=1 ∨ e= -1 := by
    rcases (parentsAt_valid (x::xs)).unit_det with h|h <;> simp [e,h]
  have F := CorrectedPlacementFrames.word v (x::xs) one pre (chart p (representative z))
  have lat (k : Fin 6) : (shape r one e o plus k.val).lattice r (orientation one e) par sec :=
    CorrectedRegisterLattice.from_periods (x::xs) one par sec (length v) (representative z) (representative_even z)
      (fun R E => shape R one E (decide (orientation one E ≠ 1)) plus k.val) (periods_mem one plus k.val)
  have toReg (k : Fin 6) : (B k.val).mem z ↔ (shape r one e o plus k.val).contains r par sec := by
    have pr := opp_projects one e o plus F N (show r.S=(length v : ℤ)*r.M from rfl) k
    have eq := Projects.band_iff (r := r) z sec pr (aligned x xs v one e o plus pre k) hm rfl
    exact eq.trans (CorrectedRegisterFaces.shape_iff _ _ _ _ (fits r one par e sec o plus hr sign k))
  intro hi h4
  exact (toReg 5).mpr (arith r e par sec hr sign (dvd_mul_left r.M (length v : ℤ)) lat i
    ((toReg ⟨i.val, by omega⟩).mp hi) ((toReg 4).mp h4))

end FLatticePaper.Tiles.LOppFrame
