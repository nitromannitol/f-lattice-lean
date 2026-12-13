import FLatticePaper.Section9.IdentMeet
import FLatticePaper.Section9.IdentMeetBase
import FLatticePaper.Section9.IdentMeetCorr

/-! # The leaves meet at every physical nonbase word (the proof of Proposition 9.2)

The cases by tile type and last letter: the standard tiles without correction
(`Meet.meet_P_plain`, `Meet.meet_Q_plain`), the alternate tiles without correction after a nonbase
word (`Meet.meet_J_plain`, `Meet.meet_H_plain`) or after a base word (`Meet.meet_J_base`,
`Meet.meet_H_base`), and the corrected tiles (`Meet.meet_P_corr`, `Meet.meet_Q_corr`,
`Meet.meet_J_corr`,
`Meet.meet_H_corr`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-- **Lemma "Meet"**: the leaves of a tile decomposition at a physical nonbase word are joined by
chains of leaves with a common site. -/
theorem meetStatement : MeetStatement := by
  intro f hf w hp hb t
  have hne : w ≠ [] := by
    rintro rfl
    exact hb (by simp [Standard.IsBase])
  obtain ⟨v, d, hw⟩ : ∃ v d, w = v ++ [d] :=
    ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hlast : w.getLast? = some d := by simp [hw]
  cases t with
  | P =>
    by_cases hd : d = Digit.three
    · exact Meet.meet_P_corr hf hp hb (hd ▸ hlast)
    · exact Meet.meet_P_plain hf hb (by rw [hlast]; simpa using hd)
  | Q =>
    by_cases hd : d = Digit.two
    · exact Meet.meet_Q_corr hf hp hb (hd ▸ hlast)
    · exact Meet.meet_Q_plain hf hb (by rw [hlast]; simpa using hd)
  | J =>
    by_cases hd : d = Digit.two
    · exact Meet.meet_J_corr hf hp hb (hd ▸ hlast)
    · by_cases hv : Standard.IsBase v
      · exact Meet.meet_J_base hf hw hd hv hp hb
      · exact Meet.meet_J_plain hf hw hd hv
  | H =>
    by_cases hd : d = Digit.three
    · exact Meet.meet_H_corr hf hp hb (hd ▸ hlast)
    · by_cases hv : Standard.IsBase v
      · exact Meet.meet_H_base hf hw hd hv hp hb
      · exact Meet.meet_H_plain hf hw hd hv

end FLatticePaper.Section9.Ident
