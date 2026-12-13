import FLatticePaper.Section9.IdentCoverOmitTiles

/-! # The omitted sites are supplied (the proof of Proposition 9.2)

The alternate parent `T̂(p_1)` of `H` at `1` is the alternate odd tile of the empty word; its
omitted sites are sites of the first and fourth copies of the even register. With the tiles of
the other types this proves `LeafOmitCover`, hence `CoverStatement`.
-/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-! ### The alternate parent `J` at `1` -/

/-- A physical word with the alternate parent `p_1` whose odd register is the empty word is
`1`. -/
private theorem altJ_word {w : Word} (hph : Physical w) (hu : (regsAt w).1 = some [])
    {c : SurgicalAlt.AltCoeff}
    (hc : (SurgicalAlt.altTypeOf w).bind (fun ty => SurgicalAlt.altP1Coeff (W1Odd w) ty) =
      some c) : w = [Digit.one] := by
  obtain ⟨d, m, hd, he⟩ := SwapRegsShape.regsAt_fst_shape _ [] hu
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hl : w.getLast? = some Digit.three := by
      rw [he, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
    simp only [SurgicalAlt.altTypeOf, hl, Option.bind_some, SurgicalAlt.altP1Coeff] at hc
    split_ifs at hc <;> simp_all
  subst hm
  simp only [List.replicate_zero, List.append_nil, List.nil_append] at he
  subst he
  rw [Cover.one_of_physical hd (by simpa using hph)]

private theorem leaves_H_three (f : Word → JSlice) (v : Word) :
    leaves f (v ++ [Digit.three]) .H =
      expand (tileAltEvenPieces JointFamilyPaper.paperJointData.S
          (fun u => (below f (v ++ [Digit.three]) u).tOdd)
          (fun u => (below f (v ++ [Digit.three]) u).tEven)
          (fun u => (below f (v ++ [Digit.three]) u).aOdd)
          (fun u => (below f (v ++ [Digit.three]) u).aEven)
          (fun u => (below f (v ++ [Digit.three]) u).lEven) (v ++ [Digit.three]))
        [.corr (evenLLeaves f v true true),
          .plain (regSrc (regsAt (v ++ [Digit.three])).2 .Q),
          .plain (regSrc (regsAt (v ++ [Digit.three])).2 .Q),
          .corr (evenLLeaves f v false true),
          .plain (regSrc (regsAt (v ++ [Digit.three])).1 .P),
          .plain (regSrc (regsAt (v ++ [Digit.three])).1 .P)] := by
  simp only [leaves, List.getLast?_concat, decide_true, ↓reduceIte, List.dropLast_concat,
    SurgicalAlt.altTypeOf, Option.bind_some, SurgicalAlt.altP1Coeff]
  split_ifs <;> simp_all

private theorem w1Odd_one : W1Odd [Digit.one] = true := rfl

private theorem altJ_offs :
    altOff [Digit.one] (0, 1, 1, 0) = (2, 4) ∧
      altOff [Digit.one] (SurgicalAlt.altQ0Coeff true .dsQ1Plus) = (4, 2) ∧
      altOff [Digit.one] (SurgicalAlt.altQ0Coeff true .dsQ1Minus) +
        (SurgicalDict.altShifts true (vP2 [Digit.one]) (vQ1 [Digit.one])).2 = (1, 7) := by
  refine ⟨rfl, rfl, rfl⟩

private theorem coverH {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hph : Physical w) {l : Leaf}
    (hl : l ∈ leaves f w .H) {x : Site}
    (hx : x - l.piece.off ∈ l.omit) : ∃ l' ∈ leaves f w .H, x ∈ l'.sites := by
  by_cases hc : w.getLast? = some Digit.three
  · obtain ⟨v, rfl⟩ : ∃ v, w = v ++ [Digit.three] :=
      ⟨w.dropLast, (List.dropLast_append_getLast? _ hc).symm⟩
    rw [leaves_H_three] at hl ⊢
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · exfalso
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs <;> subst hs <;>
        simp [Cover.omit_P, Cover.omit_Q] at hx
    · rw [Cover.omit_cmpLeaf] at hx
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hs
      all_goals
        subst hs
        simp only [tileAltEvenPieces, List.cons_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        refine Cover.evenColumnW (InT := fun l' => l' ∈ _)
          (A := fun σ => if σ then altAff (v ++ [Digit.three])
              (SurgicalAlt.altQ0Coeff (W1Odd (v ++ [Digit.three])) .dsQ1Plus)
            else altAff (v ++ [Digit.three])
              (SurgicalAlt.altQ0Coeff (W1Odd (v ++ [Digit.three])) .dsQ1Minus) +
                aP2 (v ++ [Digit.three]))
          hf hph ?_ _ l₀ hl₀ x hx
        intro σ l hl
        cases σ
        · exact Cover.expand_corr' (i := 3) (by simp [tileAltEvenPieces]) (by rfl) hl
        · exact Cover.expand_corr' (i := 0) (by simp [tileAltEvenPieces]) (by rfl) hl
  · have hc' : decide (w.getLast? = some Digit.three) = false := by simpa using hc
    simp only [leaves, hc', Bool.false_eq_true, ↓reduceIte] at hl ⊢
    obtain ⟨i, p, s, hp, hs, hcase⟩ := Cover.mem_expand hl
    rcases hcase with ⟨src, rfl, rfl⟩ | ⟨ls, rfl, l₀, hl₀, rfl⟩
    · rcases i with _ | _ | _ | _ | _ | _ | _ | i
      · simp at hs; subst hs; simp [Cover.omit_Q] at hx
      · simp at hs; subst hs; simp [Cover.omit_Q] at hx
      · simp at hs; subst hs; simp [Cover.omit_Q] at hx
      · simp at hs; subst hs; simp [Cover.omit_Q] at hx
      · simp at hs; subst hs; simp [Cover.omit_P] at hx
      · simp at hs; subst hs; simp [Cover.omit_P] at hx
      · simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append,
          tileAltEvenPieces] at hs hp
        rcases hm : ((SurgicalAlt.altTypeOf w).bind fun ty =>
            SurgicalAlt.altP1Coeff (W1Odd w) ty) with _ | c
        · rw [hm] at hs
          simp at hs
        rw [hm] at hs hp
        simp only [List.getElem?_cons_zero, Option.some.injEq, Slot.plain.injEq] at hs hp
        subst hs hp
        rcases hu : (regsAt w).1 with _ | u
        · simp [Leaf.omit, hu, regSrc] at hx
        have hx' : x - altOff w c ∈ baseOmit u .J := by
          simpa [Leaf.omit, hu, regSrc, stdPiece] using hx
        have hu0 := Cover.nil_of_omit_J hx'
        subst hu0
        have hw := altJ_word hph hu hm
        subst hw
        have hc1 : c = (0, 1, 1, 0) := by
          have : ((SurgicalAlt.altTypeOf [Digit.one]).bind fun ty =>
              SurgicalAlt.altP1Coeff (W1Odd [Digit.one]) ty) = some (0, 1, 1, 0) := rfl
          rw [this] at hm
          exact (Option.some.inj hm).symm
        subst hc1
        obtain ⟨o1, o2, o3⟩ := altJ_offs
        rw [o1] at hx'
        have hz := Cover.mem_baseOmit_J_nil hx'
        have hlast : decide ([Digit.one].getLast? = some Digit.three) = false := rfl
        have hQ : ∀ j : ℕ, (hj : j = 0 ∨ j = 3) → ∀ y : Site,
            y - ((tileAltEvenPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f [Digit.one] u).tOdd)
              (fun u => (below f [Digit.one] u).tEven)
              (fun u => (below f [Digit.one] u).aOdd)
              (fun u => (below f [Digit.one] u).aEven)
              (fun u => (below f [Digit.one] u).lEven) [Digit.one])[j]'(by
                rcases hj with rfl | rfl <;> simp [tileAltEvenPieces])).off ∈
              Standard.stairF 3 →
            ∃ l' ∈ expand (tileAltEvenPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f [Digit.one] u).tOdd)
              (fun u => (below f [Digit.one] u).tEven)
              (fun u => (below f [Digit.one] u).aOdd)
              (fun u => (below f [Digit.one] u).aEven)
              (fun u => (below f [Digit.one] u).lEven) [Digit.one])
            ([Slot.plain (regSrc (regsAt [Digit.one]).2 TileType.Q),
              Slot.plain (regSrc (regsAt [Digit.one]).2 TileType.Q),
              Slot.plain (regSrc (regsAt [Digit.one]).2 TileType.Q),
              Slot.plain (regSrc (regsAt [Digit.one]).2 TileType.Q),
              Slot.plain (regSrc (some []) TileType.P), Slot.plain (regSrc (some []) TileType.P)] ++
            match (some (0, 1, 1, 0) : Option SurgicalAlt.AltCoeff) with
            | none => []
            | some _ => [Slot.plain (regSrc (some []) TileType.J)]),
              y ∈ l'.sites := by
          intro j hj y hy
          refine ⟨_, Cover.expand_plain' (i := j)
            (by rcases hj with rfl | rfl <;> simp [tileAltEvenPieces])
            (by rcases hj with rfl | rfl <;> rfl), ?_⟩
          rw [Cover.mem_sites_iff]
          refine ⟨?_, ?_, ?_⟩
          · rcases hj with rfl | rfl <;>
            · simp only [tileAltEvenPieces, List.cons_append, List.getElem_cons_succ,
                List.getElem_cons_zero, stdPiece, hlast, Bool.false_eq_true, ↓reduceIte,
                Cover.regsAt_one, regOdo] at hy ⊢
              rw [JointRot.below_of_lt f _ _ (by simp)]
              have h3 := Cover.tEven_dom_threes hf 0
              simp only [List.replicate_zero, CharP.cast_eq_zero, mul_zero, zero_add] at h3
              rw [h3]
              exact hy
          · rcases hj with rfl | rfl <;> simp [tileAltEvenPieces, stdPiece]
          · simp [Leaf.omit, regSrc, Cover.regsAt_one, baseOmit, baseOmitListed]
        have e0 : ((tileAltEvenPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f [Digit.one] u).tOdd)
              (fun u => (below f [Digit.one] u).tEven)
              (fun u => (below f [Digit.one] u).aOdd)
              (fun u => (below f [Digit.one] u).aEven)
              (fun u => (below f [Digit.one] u).lEven) [Digit.one])[0]'(by
                simp [tileAltEvenPieces])).off =
              (4, 2) := rfl
        have e3 : ((tileAltEvenPieces JointFamilyPaper.paperJointData.S
              (fun u => (below f [Digit.one] u).tOdd)
              (fun u => (below f [Digit.one] u).tEven)
              (fun u => (below f [Digit.one] u).aOdd)
              (fun u => (below f [Digit.one] u).aEven)
              (fun u => (below f [Digit.one] u).lEven) [Digit.one])[3]'(by
                simp [tileAltEvenPieces])).off =
              (1, 7) := rfl
        have k0 : ∀ y : Site, y - (4, 2) = (y - (2, 4)) + ((-2 : ℤ), (2 : ℤ)) := by
          intro y; ext <;> simp <;> ring
        have k3 : ∀ y : Site, y - (1, 7) = (y - (2, 4)) + ((1 : ℤ), (-3 : ℤ)) := by
          intro y; ext <;> simp <;> ring
        rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
        · refine hQ 0 (Or.inl rfl) x ?_
          rw [e0, k0, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 0 (Or.inl rfl) x ?_
          rw [e0, k0, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 0 (Or.inl rfl) x ?_
          rw [e0, k0, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 0 (Or.inl rfl) x ?_
          rw [e0, k0, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 0 (Or.inl rfl) x ?_
          rw [e0, k0, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 3 (Or.inr rfl) x ?_
          rw [e3, k3, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 3 (Or.inr rfl) x ?_
          rw [e3, k3, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 3 (Or.inr rfl) x ?_
          rw [e3, k3, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 3 (Or.inr rfl) x ?_
          rw [e3, k3, hz]
          exact Cover.stairF_three _ (by norm_num)
        · refine hQ 3 (Or.inr rfl) x ?_
          rw [e3, k3, hz]
          exact Cover.stairF_three _ (by norm_num)
      · exfalso
        simp only [List.cons_append, List.getElem?_cons_succ] at hs
        split at hs <;> simp at hs
    · exfalso
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp at hs
      all_goals (split at hs <;> simp at hs)

/-! ### The cover -/

/-- Every omitted site of a leaf of the decomposition of a tile odometer at a physical non-base
word, placed in the tile, is a site of a leaf of the same decomposition (the proof of Proposition 9.2). -/
theorem leafOmitCover : LeafOmitCover := by
  intro f hf w hph hnb t l hl x _ _ hx
  cases t with
  | P => exact Cover.coverP hf hph hl hx
  | Q => exact Cover.coverQ hf hph hl hx
  | J => exact Cover.coverJ hf hph hnb hl hx
  | H => exact coverH hf hph hl hx

/-- The tile `t.tile w` is covered by the sites of the leaves of its decomposition. -/
theorem coverStatement : CoverStatement := coverStatement_of_leafOmitCover leafOmitCover

end FLatticePaper.Section9.Ident
