import FLatticePaper.Tiles.JointRot
import FLatticePaper.Tiles.TileCompatInputs

/-! Heights on consecutive translates of one alternate tile and on common subtiles. -/

namespace FLatticePaper.Tiles.AlternatePeriodComparison

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily JointInduction JointGlue TileCompatInputs SurgicalDict

/-- The same period constant, expressed at the physical placement of the second copy. -/
theorem placed_difference {o : PartialOdometer} {v a : Site} {K : ℤ}
    (h : ∀ y ∈ o.dom, y + v ∈ o.dom → o.val (y + v) - o.val y - dotS a y = K)
    (p q : Piece) (ep : p.odo = o) (eq : q.odo = o) (ev : q.off = p.off + v)
    (ea : q.aff = p.aff + a) (z : Site) (hp : z ∈ p.placed) (hq : z ∈ q.placed) :
    pieceVal p z - pieceVal q z = K - dotS a q.off := by
  have e : z-q.off+v = z-p.off := by rw [ev]; abel
  have h₁ := JointRot.mem_placed.mp hp
  have h₂ := JointRot.mem_placed.mp hq
  rw [ep] at h₁
  rw [eq] at h₂
  have H := h _ h₂ (e.symm ▸ h₁)
  rw [e] at H
  simp only [pieceVal,ep,eq,ea,dotS,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at H ⊢
  linear_combination H

/-- The additive constants with initial constant zero for an entire ordered column. -/
def constants (K : ℤ) (a : Site) (p : ℕ → Piece) : ℕ → ℤ
  | 0 => 0
  | i+1 => constants K a p i + (K - dotS a (p (i+1)).off)

/-- One choice of constants works on all consecutive overlaps, for any column length. -/
theorem column {o : PartialOdometer} {v a : Site} (h : LatticeSelfCompatible o v a)
    (p : ℕ → Piece) (ho : ∀ i, (p i).odo = o) (hv : ∀ i, (p (i+1)).off = (p i).off+v)
    (ha : ∀ i, (p (i+1)).aff = (p i).aff+a) :
    ∃ k : ℕ → ℤ, k 0 = 0 ∧ ∀ i z, z ∈ (p i).placed → z ∈ (p (i+1)).placed →
      pieceVal (p i) z + k i = pieceVal (p (i+1)) z + k (i+1) := by
  obtain ⟨K,H⟩ := h
  refine ⟨constants K a p,rfl,?_⟩
  intro i z hp hq
  have d := placed_difference H _ _ (ho i) (ho (i+1)) (hv i) (ha i) z hp hq
  rw [constants]
  omega

private theorem along_indices {P : ℕ → Prop} (v : ℕ → ℤ)
    (step : ∀ t, P t → P (t+1) → v t=v (t+1))
    (interval : ∀ i j k, i≤j → j≤k → P i → P k → P j)
    (i j : ℕ) (pi : P i) (pj : P j) : v i=v j := by
  have forward (s t : ℕ) (st : s≤t) (ps : P s) (pt : P t) : v s=v t := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le st
    have points (l : ℕ) (hl : l≤d) : P (s+l) := interval s (s+l) (s+d) (by omega) (by omega) ps pt
    have path (l : ℕ) (hl : l≤d) : v s=v (s+l) := by
      induction l with
      | zero => rfl
      | succ l ih =>
        exact (ih (by omega)).trans (step (s+l) (points l (by omega)) (points (l+1) hl))
    exact path d le_rfl
  rcases le_total i j with ij|ji
  · exact forward i j ij pi pj
  · exact (forward j i ji pj pi).symm

/-- Heights prescribed by the same normalized heads on the index ranges
`[0,m)` and `(0,m]` have a single difference on the entire intersection of those ranges'
placed domains. Consecutive copies meet, and the indices containing each site form an interval. -/
theorem two_columns (p : ℕ → Piece) (k : ℕ → ℤ) (m : ℕ) (F G : Site → ℤ)
    (norm : ∀ i z, z ∈ (p i).placed → z ∈ (p (i+1)).placed →
      pieceVal (p i) z+k i=pieceVal (p (i+1)) z+k (i+1))
    (meet : ∀ i < m, ∃ z, z ∈ (p i).placed ∧ z ∈ (p (i+1)).placed)
    (interval : ∀ z i j l, i≤j → j≤l → z ∈ (p i).placed → z ∈ (p l).placed → z ∈ (p j).placed)
    (pos : ∀ i < m, ∃ c : ℤ, ∀ z ∈ (p i).placed, F z=pieceVal (p i) z+c)
    (neg : ∀ i, 0 < i → i ≤ m → ∃ c : ℤ, ∀ z ∈ (p i).placed, G z=pieceVal (p i) z+c) :
    ∃ C : ℤ, ∀ i < m, ∀ j, 0 < j → j ≤ m → ∀ z ∈ (p i).placed, z ∈ (p j).placed → F z-G z=C := by
  let V := fun i z => pieceVal (p i) z+k i
  have coefficient (Q : Site → ℤ) (I : ℕ → Prop)
      (h : ∀ i, I i → ∃ c : ℤ, ∀ z ∈ (p i).placed, Q z=pieceVal (p i) z+c) (i : ℕ) :
      ∃ c : ℤ, I i → ∀ z ∈ (p i).placed, Q z=V i z+c := by
    by_cases hi : I i
    · obtain ⟨a,H⟩ := h i hi
      exact ⟨a-k i,fun _ z hz => by dsimp only [V]; rw [H z hz]; omega⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose c hc using coefficient F (· < m) pos
  choose t ht using coefficient G (fun i => 0 < i ∧ i ≤ m) (fun i h => neg i h.1 h.2)
  have cp (i : ℕ) (hi : i<m) : c i=c 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨x,l,r⟩ := meet i (by omega)
      have a := hc i (by omega) x l
      have b := hc (i+1) hi x r
      have e : V i x=V (i+1) x := norm i x l r
      have prev := ih (by omega)
      omega
  have cn (i : ℕ) (hi : i+1≤m) : t (i+1)=t 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨x,l,r⟩ := meet (i+1) (by omega)
      have a := ht (i+1) ⟨by omega,by omega⟩ x l
      have b := ht (i+2) ⟨by omega,hi⟩ x r
      have e : V (i+1) x=V (i+2) x := norm (i+1) x l r
      have prev := ih (by omega)
      show t (i+2)=t 1
      omega
  refine ⟨c 0-t 1,?_⟩
  rintro i hi (_|j) hj hj' z left right
  · omega
  · have same := along_indices (fun l => V l z) (fun t => norm t z) (interval z) i (j+1) left right
    have a := hc i hi z left
    have b := ht (j+1) ⟨hj,hj'⟩ z right
    have p' := cp i hi
    have q' := cn j hj'
    omega

/-- A common inner piece gives one constant on the entire overlap of those two inner placements. -/
theorem common_piece {P Q : PartialOdometer} {ps qs : List Piece} (hp : RespectsPieces P ps)
    (hq : RespectsPieces Q qs) {p q : Piece} (ep : p ∈ ps) (eq : q ∈ qs) (hodo : p.odo = q.odo)
    (c d s t : Site) (hoff : c+p.off = d+q.off) (haff : s+p.aff = t+q.aff) :
    ∃ K : ℤ, ∀ x, x-c ∈ p.placed → x-d ∈ q.placed → x-c ∉ p.exc → x-d ∉ q.exc →
      pieceVal (stdPiece P c s) x-pieceVal (stdPiece Q d t) x = K := by
  obtain ⟨bp,hp'⟩ := hp.2 p ep
  obtain ⟨bq,hq'⟩ := hq.2 q eq
  refine ⟨bp-bq-dotS p.aff c+dotS q.aff d,?_⟩
  intro x h₁ h₂ a b
  have hP := hp' (x-c) h₁ a
  have hQ := hq' (x-d) h₂ b
  have hev : x-c-p.off = x-d-q.off := by rw [sub_sub, sub_sub, hoff]
  rw [hodo,hev] at hP
  have e : t = s+p.aff-q.aff := by rw [haff]; abel
  change P.val (x-c)+dotS s x-(Q.val (x-d)+dotS t x) = _
  rw [hP,hQ,e]
  simp only [dotS,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

/-- The upper and lower occurrences of one grandparent give an outer comparison
when their period and affine increment match the two placements. -/
theorem adjacent_pieces {H S G : PartialOdometer} {hs ss : List Piece}
    (hH : RespectsPieces H hs) (hS : RespectsPieces S ss) (p q : Piece) (ip : p ∈ hs) (iq : q ∈ ss)
    (op : p.odo=G) (oq : q.odo=G) (c d s t v a : Site) (period : LatticeSelfCompatible G v a)
    (off : c+p.off=d+q.off+v) (aff : s+p.aff=t+q.aff+a)
    (cover : ∀ z ∈ (stdPiece H c s).placed, z ∈ (stdPiece S d t).placed →
      z-c ∈ p.placed ∧ z-d ∈ q.placed ∧ z-c ∉ p.exc ∧ z-d ∉ q.exc) :
    ∃ K : ℤ, ∀ z ∈ (stdPiece H c s).placed, z ∈ (stdPiece S d t).placed →
      pieceVal (stdPiece H c s) z-pieceVal (stdPiece S d t) z=K := by
  obtain ⟨b,hb⟩ := hH.2 p ip
  obtain ⟨b',hb'⟩ := hS.2 q iq
  obtain ⟨K,hK⟩ := period
  refine ⟨b-b'-K+dotS a (c+p.off)-dotS p.aff c+dotS q.aff d,?_⟩
  intro z hz hy
  obtain ⟨l,r,le,re⟩ := cover z hz hy
  have hp := hb _ l le
  have hq := hb' _ r re
  have hp' := JointRot.mem_placed.mp l
  have hq' := JointRot.mem_placed.mp r
  rw [op] at hp hp'
  rw [oq] at hq hq'
  have step : z-c-p.off+v=z-d-q.off := by rw [sub_sub z c p.off,off]; abel
  have k := hK (z-c-p.off) hp' (step.symm ▸ hq')
  rw [step] at k
  change H.val (z-c)+dotS s z-(S.val (z-d)+dotS t z)=_
  have slope : s=t+q.aff+a-p.aff := by rw [←aff]; abel
  rw [slope,hp,hq]
  simp only [dotS,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at k ⊢
  linear_combination -k

/-- Two common subtiles whose good parts meet at a point determine one difference across both.
The alternate tile is first translated by its transverse period. -/
theorem two_subtiles {H S : PartialOdometer} {v a c d s t : Site}
    (period : LatticeSelfCompatible H v a) {hs ss : List Piece}
    (hH : RespectsPieces H hs) (hS : RespectsPieces S ss) (p q : Bool → Piece)
    (hp : ∀ i, p i ∈ hs) (hq : ∀ i, q i ∈ ss) (ho : ∀ i, (p i).odo = (q i).odo)
    (off : ∀ i, c-v+(p i).off = d+(q i).off) (aff : ∀ i, s-a+(p i).aff = t+(q i).aff)
    (R : Bool → Set Site)
    (inner : ∀ i z, z ∈ R i → z-(c-v) ∈ (p i).placed ∧ z-d ∈ (q i).placed ∧
      z-(c-v) ∉ (p i).exc ∧ z-d ∉ (q i).exc)
    (anchor : ∃ z, z ∈ R false ∧ z ∈ R true)
    (cover : ∀ z ∈ (stdPiece H c s).placed, z ∈ (stdPiece S d t).placed →
      z ∈ R false ∨ z ∈ R true) :
    ∃ K : ℤ, ∀ z ∈ (stdPiece H c s).placed, z ∈ (stdPiece S d t).placed →
      pieceVal (stdPiece H c s) z-pieceVal (stdPiece S d t) z = K := by
  obtain ⟨K,hK⟩ := period
  choose b he using fun i => common_piece hH hS (hp i) (hq i) (ho i) (c-v) d (s-a) t (off i) (aff i)
  have value (i : Bool) (z : Site) (hz : z ∈ R i) :
      pieceVal (stdPiece H (c-v) (s-a)) z-pieceVal (stdPiece S d t) z=b i := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inner i z hz
    exact he i z h₁ h₂ h₃ h₄
  obtain ⟨z₀,h₀,h₁⟩ := anchor
  have same : b true = b false := (value true z₀ h₁).symm.trans (value false z₀ h₀)
  refine ⟨b false-K+dotS a c,?_⟩
  intro z hz hy
  obtain ⟨i,hi⟩ : ∃ i, z ∈ R i := (cover z hz hy).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have e := value i z hi
  have bi : b i = b false := by cases i <;> first | rfl | exact same
  rw [bi] at e
  have mem := (inner i z hi).1
  have hz' : z ∈ (stdPiece H (c-v) (s-a)).placed := by
    apply JointRot.mem_placed.mpr
    change _ ∈ H.dom
    rw [hH.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨p i,hp i,mem⟩
  have step := placed_difference hK (stdPiece H (c-v) (s-a)) (stdPiece H c s) rfl rfl
    (show c=c-v+v by abel) (show s=s-a+a by abel) z hz' hz
  change _ = K-dotS a c at step
  omega

end FLatticePaper.Tiles.AlternatePeriodComparison
