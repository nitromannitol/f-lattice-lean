import FLatticePaper.Tiles.AlternatePeriodComparison

/-! Transfer of the additive constants of a full or a shortened common subtile to its outer parents. -/

namespace FLatticePaper.Tiles.AltParentLocalDifferences

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily JointRot JointGlue AlternatePeriodComparison SurgicalDict

/-- Two regions meeting at an anchor give one difference after translating the first outer tile by a period. -/
theorem translate {H S : PartialOdometer} {c d s t v a : Site} (period : LatticeSelfCompatible H v a)
    (R : Bool → Set Site)
    (values : ∀ i, ∃ b : ℤ, ∀ z ∈ R i, z ∈ (stdPiece H (c-v) (s-a)).placed ∧
      pieceVal (stdPiece H (c-v) (s-a)) z-pieceVal (stdPiece S d t) z=b)
    (anchor : ∃ z, z ∈ R false ∧ z ∈ R true)
    (cover : ∀ z ∈ (stdPiece H c s).placed, z ∈ (stdPiece S d t).placed → z ∈ R false ∨ z ∈ R true) :
    ∃ b : ℤ, ∀ z ∈ (stdPiece H c s).placed, z ∈ (stdPiece S d t).placed →
      pieceVal (stdPiece H c s) z-pieceVal (stdPiece S d t) z=b := by
  obtain ⟨k,hk⟩ := period
  choose b hb using values
  obtain ⟨z₀,h₀,h₁⟩ := anchor
  have same := ((hb true z₀ h₁).2).symm.trans (hb false z₀ h₀).2
  refine ⟨b false-k+dotS a c,?_⟩
  intro z hz hS
  obtain ⟨i,hi⟩ : ∃ i, z ∈ R i := (cover z hz hS).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨hz',eq⟩ := hb i z hi
  have bi : b i=b false := by cases i <;> first | rfl | exact same
  have step := placed_difference hk (stdPiece H (c-v) (s-a)) (stdPiece H c s) rfl rfl
    (show c=c-v+v by abel) (show s=s-a+a by abel) z hz' hz
  change _=k-dotS a c at step
  omega

/-- Local odometers whose difference is constant on the retained sites supply one region of the comparison. -/
theorem from_subpieces {H S : PartialOdometer} {hs ss : List Piece} (hH : RespectsPieces H hs)
    (hS : RespectsPieces S ss) (p q : Piece) (hp : p ∈ hs) (hq : q ∈ ss)
    (ep : p.exc=∅) (eq : q.exc=∅) (c d s t C : Site) (cp : c+p.off=C) (cq : d+q.off=C)
    (slopes : s+p.aff=t+q.aff) (R : Set Site) (k : ℤ)
    (localValues : ∀ u ∈ R, u ∈ p.odo.dom ∧ u ∈ q.odo.dom ∧ p.odo.val u-q.odo.val u=k) :
    ∃ b : ℤ, ∀ z, z-C ∈ R → z ∈ (stdPiece H c s).placed ∧
      pieceVal (stdPiece H c s) z-pieceVal (stdPiece S d t) z=b := by
  obtain ⟨b,hb⟩ := hH.2 p hp
  obtain ⟨b',hb'⟩ := hS.2 q hq
  refine ⟨k+b-b'-dotS p.aff c+dotS q.aff d,?_⟩
  intro z h
  obtain ⟨left,right,val⟩ := localValues _ h
  have e₁ : z-c-p.off=z-C := by rw [sub_sub,cp]
  have e₂ : z-d-q.off=z-C := by rw [sub_sub,cq]
  have P : z-c ∈ p.placed := mem_placed.mpr (e₁.symm ▸ left)
  have Q : z-d ∈ q.placed := mem_placed.mpr (e₂.symm ▸ right)
  have l := hb _ P (by simp [ep])
  have r := hb' _ Q (by simp [eq])
  rw [e₁] at l
  rw [e₂] at r
  have slope : s=t+q.aff-p.aff := by rw [←slopes]; abel
  constructor
  · apply mem_placed.mpr
    change z-c ∈ H.dom
    rw [hH.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨p,hp,P⟩
  · change H.val (z-c)+dotS s z-(S.val (z-d)+dotS t z)=_
    rw [l,r,slope]
    simp only [dotS,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    linear_combination val

end FLatticePaper.Tiles.AltParentLocalDifferences
