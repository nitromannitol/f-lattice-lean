import FLatticePaper.Tiles.CorrectedFootSeparation

/-! # The pieces of an elongated L entry, the Q slot it replaces and its two translates, in the register frame

In the even alternate child of `v 3` the elongated even L entry of sign `±` takes the place of a full copy of `T(q_1)`.
Its pieces are blocks of the elongated corrected diagram: the stems, the bridge, and the first `2 N` (sign `+`) or the
last `2 N` (sign `-`) copies of the two head polygons. With the replaced copy (`4`), its translate by the alternate shift
`adjAlt` (`5`) and by the standard shift `± v_{q_1,1}` (`6`) they are given in register coordinates (`shape`) and in
physical coordinates (`block`); register implications give the same implications between the blocks (`physical`). -/

namespace FLatticePaper.Tiles.LAltFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords CorrectedWordCoverage
open CorrectedPlacedDiagram CorrectedEvenPlacement CorrectedPlacementFrames CorrectedRegisterLattice

/-- The pieces of the elongated L entry of sign `plus` (`0` the stems, `1` the bridge, `2` and `3` the head polygons),
the Q slot it replaces (`4`) and its translates by `adjAlt` (`5`) and by the standard shift (`6`), in register coordinates;
`odd` is the phase of the word (`e ≠ 1`). -/
def shape (r : Register) (one : Bool) (previous : ℤ) (odd plus : Bool) (i : ℕ) : Shape :=
  let e := orientation one previous
  let C := CorrectedRegisterDiagram.corrected r one previous true
  let a : Site := (r.M,0)
  let b : Site := (0,r.M)
  let u : Site := (r.T,e)
  let run : Site := (r.S,0)
  let fullU : Site := (r.S+r.T,e)
  let row := C (if plus then 3 else 4)
  let first : Site := if plus then (if odd then a else 0) else (if odd then 0 else a)
  let shift : Site := if plus then 0 else b
  let slot : Site := if odd then (if plus then a-run else b+u+b) else (if plus then 0 else a-run+b-u+b)
  let two : Site := if odd then fullU+b else -fullU+b
  let d : Site := if plus then two else -two
  let eps : Site := if plus then (if odd then fullU else -fullU) else (if odd then -fullU else fullU)
  match i with
  | 0 => ⟨row.corner+first,row.a,row.b,row.extraA-row.a,0⟩
  | 1 => C (if plus then 5 else 6)
  | 2 => ⟨(C 7).corner+shift,(C 7).a,(C 7).b,0,(C 7).extraB-(C 7).b⟩
  | 3 => ⟨(C 8).corner+shift,(C 8).a,(C 8).b,0,(C 8).extraB-(C 8).b⟩
  | 4 => ⟨slot,fullU,(e,2*(r.S+r.T)),0,0⟩
  | 5 => ⟨slot+d,fullU,(e,2*(r.S+r.T)),0,0⟩
  | _ => ⟨slot+eps,fullU,(e,2*(r.S+r.T)),0,0⟩

/-- The corner of the replaced Q copy in the common physical frame. -/
def slotCorner (g : Periods) (odd plus : Bool) : Site :=
  if odd then (if plus then g.a-g.runA else g.b+g.u+g.b) else (if plus then 0 else g.a-g.runA+g.b-g.u+g.b)

/-- The alternate shift `adjAlt` and the standard shift in the common physical frame. -/
def shiftAlt (g : Periods) (odd plus : Bool) : Site :=
  let two := if odd then g.fullU+g.b else -g.fullU+g.b
  if plus then two else -two

def shiftStd (g : Periods) (odd plus : Bool) : Site :=
  if plus then (if odd then g.fullU else -g.fullU) else (if odd then -g.fullU else g.fullU)

/-- The same pieces, the Q slot and its translates in the common physical frame of the elongated corrected diagram. -/
def block (g : Periods) (N : ℕ) (one : Bool) (prev : ℤ) (odd plus : Bool) (i : ℕ) : Block :=
  let B := diagram g N one prev true
  let row := B (if plus then 3 else 4)
  let first := if plus then (if odd then g.a else 0) else (if odd then 0 else g.a)
  let shift := if plus then 0 else g.b
  match i with
  | 0 => ⟨row.c+first,row.a,row.b,N-1,0⟩
  | 1 => B (if plus then 5 else 6)
  | 2 => ⟨(B 7).c+shift,(B 7).a,(B 7).b,0,2*N-1⟩
  | 3 => ⟨(B 8).c+shift,(B 8).a,(B 8).b,0,2*N-1⟩
  | 4 => ⟨slotCorner g odd plus,g.fullU,g.fullV,0,0⟩
  | 5 => ⟨slotCorner g odd plus+shiftAlt g odd plus,g.fullU,g.fullV,0,0⟩
  | _ => ⟨slotCorner g odd plus+shiftStd g odd plus,g.fullU,g.fullV,0,0⟩

/-! ### The projections -/

private theorem pred_smul (N : ℕ) (pos : 0 < N) (a : Site) : ((N-1 : ℕ) : ℤ) • a = (N : ℤ) • a-a := by
  have h : ((N-1 : ℕ) : ℤ) = (N : ℤ)-1 := by omega
  rw [h, sub_smul, one_smul]

private theorem pred2_smul (N : ℕ) (pos : 0 < N) (a : Site) :
    ((2*N-1 : ℕ) : ℤ) • a = ((2*N : ℕ) : ℤ) • a-a := by
  have h : ((2*N-1 : ℕ) : ℤ) = ((2*N : ℕ) : ℤ)-1 := by omega
  rw [h, sub_smul, one_smul]

/-- Every piece and the slot project to their register shapes. -/
theorem slot_projects {p : Fraction} {r : Register} {g : Periods} {N : ℕ} (one : Bool) (prev : ℤ) (odd plus : Bool)
    (F : Frame p r (orientation one prev) g N) (pos : 0 < N) (S : r.S=(N : ℤ)*r.M) (i : Fin 7) :
    Projects p (block g N one prev odd plus i.val) (shape r one prev odd plus i.val) := by
  have pr (j : Fin 10) := CorrectedPlacedDiagram.projects one true prev F pos S j
  have z0 := Image.zero p
  have zs (a : Site) : Image p (((0 : ℕ) : ℤ) • a) 0 := by simpa using z0
  have stems (j : Fin 10) (hj : j.val = 3 ∨ j.val = 4) (c C : Site) (hc : Image p c C) :
      Projects p ⟨(diagram g N one prev true j.val).c+c,(diagram g N one prev true j.val).a,
          (diagram g N one prev true j.val).b,N-1,0⟩
        ⟨(CorrectedRegisterDiagram.corrected r one prev true j.val).corner+C,(CorrectedRegisterDiagram.corrected r one prev true j.val).a,
          (CorrectedRegisterDiagram.corrected r one prev true j.val).b,
          (CorrectedRegisterDiagram.corrected r one prev true j.val).extraA-(CorrectedRegisterDiagram.corrected r one prev true j.val).a,0⟩ := by
    have q := pr j
    have hh : (diagram g N one prev true j.val).h = N := by rcases hj with h|h <;> simp [diagram,h]
    refine ⟨q.corner.add hc,q.horizontal,q.vertical,?_,zs _⟩
    change Image p (((N-1 : ℕ) : ℤ) • (diagram g N one prev true j.val).a) _
    rw [pred_smul N pos]
    have e := q.extraH
    rw [hh] at e
    exact e.sub q.horizontal
  have heads (j : Fin 10) (hj : j.val = 7 ∨ j.val = 8) (c C : Site) (hc : Image p c C) :
      Projects p ⟨(diagram g N one prev true j.val).c+c,(diagram g N one prev true j.val).a,
          (diagram g N one prev true j.val).b,0,2*N-1⟩
        ⟨(CorrectedRegisterDiagram.corrected r one prev true j.val).corner+C,(CorrectedRegisterDiagram.corrected r one prev true j.val).a,
          (CorrectedRegisterDiagram.corrected r one prev true j.val).b,0,
          (CorrectedRegisterDiagram.corrected r one prev true j.val).extraB-(CorrectedRegisterDiagram.corrected r one prev true j.val).b⟩ := by
    have q := pr j
    have hv : (diagram g N one prev true j.val).v = 2*N := by rcases hj with h|h <;> simp [diagram,h]
    refine ⟨q.corner.add hc,q.horizontal,q.vertical,zs _,?_⟩
    change Image p (((2*N-1 : ℕ) : ℤ) • (diagram g N one prev true j.val).b) _
    rw [pred2_smul N pos]
    have e := q.extraV
    rw [hv] at e
    exact e.sub q.vertical
  have slot : Image p (slotCorner g odd plus) (shape r one prev odd plus 4).corner := by
    cases odd <;> cases plus
    · exact (((F.a.sub F.runA).add F.b).sub F.u).add F.b
    · exact z0
    · exact (F.b.add F.u).add F.b
    · exact F.a.sub F.runA
  fin_cases i <;> cases odd <;> cases plus
  · exact stems 4 (Or.inr rfl) _ _ F.a
  · exact stems 3 (Or.inl rfl) _ _ z0
  · exact stems 4 (Or.inr rfl) _ _ z0
  · exact stems 3 (Or.inl rfl) _ _ F.a
  all_goals first
    | exact pr 6
    | exact pr 5
    | exact heads 7 (Or.inl rfl) _ _ F.b
    | exact heads 7 (Or.inl rfl) _ _ z0
    | exact heads 8 (Or.inr rfl) _ _ F.b
    | exact heads 8 (Or.inr rfl) _ _ z0
    | exact ⟨slot,F.fullU,F.fullV,zs _,zs _⟩
    | exact ⟨slot.add ((F.fullU.add F.b)),F.fullU,F.fullV,zs _,zs _⟩
    | exact ⟨slot.add ((F.fullU.neg.add F.b)),F.fullU,F.fullV,zs _,zs _⟩
    | exact ⟨slot.add ((F.fullU.add F.b).neg),F.fullU,F.fullV,zs _,zs _⟩
    | exact ⟨slot.add ((F.fullU.neg.add F.b).neg),F.fullU,F.fullV,zs _,zs _⟩
    | exact ⟨slot.add F.fullU,F.fullU,F.fullV,zs _,zs _⟩
    | exact ⟨slot.add F.fullU.neg,F.fullU,F.fullV,zs _,zs _⟩

/-! ### Widths, sides and lattice -/

private structure Widths (r : Register) : Prop where
  num : 1 ≤ r.n
  den : r.n < r.d
  period : 2*r.d+r.n ≤ r.T
  complement : 2*r.d+r.n ≤ r.M-r.T
  run : r.M ≤ r.S

private theorem sizes_row (r : Register) (W : Widths r) (c : Site) :
    CorrectedRegisterWidths.Sizes r ⟨c,(r.M,0),(0,r.M),((r.S,0) : Site)-(r.M,0),0⟩ := by
  obtain ⟨n,d,t,m,s⟩ := W
  constructor <;> norm_num <;> omega

private theorem sizes_bridge (r : Register) (W : Widths r) (e : ℤ) (he : |e| ≤ 1) (c : Site) :
    CorrectedRegisterWidths.Sizes r ⟨c,(r.T,e),(e,2*r.T),0,0⟩ := by
  obtain ⟨n,d,t,m,s⟩ := W
  have := abs_le.mp he
  constructor <;> norm_num <;> (try rw [abs_le]) <;> omega

private theorem sizes_head (r : Register) (W : Widths r) (sib : Site) (h1 : 2*r.d+r.n ≤ sib.1) (h2 : |sib.2| ≤ 1)
    (c X : Site) (hX : X = ((0,2*r.S-r.M) : Site)) :
    CorrectedRegisterWidths.Sizes r ⟨c,sib,(0,r.M),0,X⟩ := by
  obtain ⟨n,d,t,m,s⟩ := W
  subst hX
  have := abs_le.mp h2
  constructor <;> norm_num <;> (try rw [abs_le]) <;> omega

private theorem sizes_slot (r : Register) (W : Widths r) (e : ℤ) (he : |e| ≤ 1) (c : Site) :
    CorrectedRegisterWidths.Sizes r ⟨c,(r.S+r.T,e),(e,2*(r.S+r.T)),0,0⟩ := by
  obtain ⟨n,d,t,m,s⟩ := W
  have := abs_le.mp he
  constructor <;> norm_num <;> (try rw [abs_le]) <;> omega

/-- The shapes meet the cutoff estimates. -/
theorem fits (r : Register) (one par : Bool) (prev : ℤ) (sec : Fin 3) (odd plus : Bool) (h : Regular r one sec)
    (hp : prev=1 ∨ prev= -1) (i : Fin 7) :
    CorrectedRegisterFaces.Fits ((shape r one prev odd plus i.val).probe r par sec) := by
  have n := h.num
  have d := h.den
  obtain ⟨t,c⟩ := CorrectedRegisterWidths.register_widths h
  have W : Widths r := ⟨n,by omega,t,c,h.run⟩
  have he : |orientation one prev| ≤ 1 := by rcases hp with rfl|rfl <;> cases one <;> simp [orientation]
  have sz : CorrectedRegisterWidths.Sizes r (shape r one prev odd plus i.val) := by
    cases one <;> fin_cases i <;> cases plus
    all_goals first
      | exact sizes_row r W _
      | exact sizes_bridge r W (orientation _ prev) he _
      | exact sizes_slot r W (orientation _ prev) he _
      | exact sizes_head r W (((r.M,0) : Site)-(r.T,orientation false prev)) (by simp; omega)
          (by simpa using he) _ _ (by ext <;> simp [CorrectedRegisterDiagram.corrected])
      | exact sizes_head r W (r.T,orientation true prev) (by simp; omega) (by simpa using he) _ _
          (by ext <;> simp [CorrectedRegisterDiagram.corrected])
  exact CorrectedRegisterWidths.fits _ _ n (by omega) sz par sec

/-- The sides of each piece are those of a block of the corrected diagram. -/
theorem aligned (x : Digit) (xs v : Word) (one : Bool) (prev : ℤ) (odd plus : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (i : Fin 7) :
    CorrectedPhysicalFaces.Aligned (block (periods v) (length v) one prev odd plus i.val).a
      (block (periods v) (length v) one prev odd plus i.val).b (firstSector x) := by
  have w (j : Fin 10) := CorrectedPlacedSectors.word x xs v one true prev pre j
  fin_cases i
  · cases plus
    · exact w 4
    · exact w 3
  · cases plus
    · exact w 6
    · exact w 5
  · exact w 7
  · exact w 8
  · exact w 1
  · exact w 1
  · exact w 1

set_option maxHeartbeats 400000 in
private theorem placed (L : AddSubgroup Site) (r : Register) (one odd plus : Bool) (prev : ℤ)
    (ha : ((r.M,0) : Site) ∈ L) (hb : ((0,r.M) : Site) ∈ L)
    (hu : ((r.T,orientation one prev) : Site) ∈ L)
    (hv : ((orientation one prev,2*r.T) : Site) ∈ L)
    (hs : ((r.S,0) : Site) ∈ L) (ht : ((0,r.S) : Site) ∈ L) (i : ℕ) :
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
  have tb : ((0,2*r.S-r.M) : Site) ∈ L := by simpa using L.sub_mem tv hb
  dsimp only [e] at fu fv
  rcases i with _|_|_|_|_|_|i <;> cases odd <;> cases plus <;> constructor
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
    FromPeriods one (fun r prev => shape r one prev (decide (orientation one prev ≠ 1)) plus i) :=
  fun L r prev ha hb hu hv hs ht => placed L r one _ plus prev ha hb hu hv hs ht i

/-! ### The physical implications -/

/-- At every register point: a piece meets the translated slot only inside the slot, and the slot meets the translated
slot only inside its standard translate. -/
def Arith (one plus : Bool) : Prop :=
  ∀ (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3), Regular r one sec → (prev=1 ∨ prev= -1) → r.M ∣ r.S →
    (∀ i : Fin 7, (shape r one prev (decide (orientation one prev ≠ 1)) plus i.val).lattice r (orientation one prev)
      par sec) →
    (∀ i : Fin 4, (shape r one prev (decide (orientation one prev ≠ 1)) plus i.val).contains r par sec →
      (shape r one prev (decide (orientation one prev ≠ 1)) plus 5).contains r par sec →
      (shape r one prev (decide (orientation one prev ≠ 1)) plus 4).contains r par sec) ∧
    ((shape r one prev (decide (orientation one prev ≠ 1)) plus 4).contains r par sec →
      (shape r one prev (decide (orientation one prev ≠ 1)) plus 5).contains r par sec →
      (shape r one prev (decide (orientation one prev ≠ 1)) plus 6).contains r par sec)

/-- **The register implications at the physical site**, at a non-base head word. -/
theorem physical (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one plus : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (arith : Arith one plus) (z : Site) :
    let e := -(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even
    let o := decide (orientation one e ≠ 1)
    let B := block (periods v) (length v) one e o plus
    (∀ i : Fin 4, (B i.val).mem z → (B 5).mem z → (B 4).mem z) ∧ ((B 4).mem z → (B 5).mem z → (B 6).mem z) := by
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
  have lat (k : Fin 7) : (shape r one e o plus k.val).lattice r (orientation one e) par sec :=
    CorrectedRegisterLattice.from_periods (x::xs) one par sec (length v) (representative z) (representative_even z)
      (fun R E => shape R one E (decide (orientation one E ≠ 1)) plus k.val) (periods_mem one plus k.val)
  have toReg (k : Fin 7) : (B k.val).mem z ↔ (shape r one e o plus k.val).contains r par sec := by
    have pr := slot_projects one e o plus F N (show r.S=(length v : ℤ)*r.M from rfl) k
    have eq := Projects.band_iff (r := r) z sec pr (aligned x xs v one e o plus pre k) hm rfl
    exact eq.trans (CorrectedRegisterFaces.shape_iff _ _ _ _ (fits r one par e sec o plus hr sign k))
  obtain ⟨h1,h2⟩ := arith r e par sec hr sign (dvd_mul_left r.M (length v : ℤ)) lat
  refine ⟨fun i hi h5 => (toReg 4).mpr (h1 i ((toReg ⟨i.val, by omega⟩).mp hi) ((toReg 5).mp h5)),
    fun h4 h5 => (toReg 6).mpr (h2 ((toReg 4).mp h4) ((toReg 5).mp h5))⟩

end FLatticePaper.Tiles.LAltFrame
