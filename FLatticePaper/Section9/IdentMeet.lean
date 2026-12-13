import FLatticePaper.Section9.IdentMeetStd
import FLatticePaper.Section9.IdentMeetAlt

/-! # The leaves of a tile decomposition meet (the proof of Proposition 9.2)

The leaves of the decomposition of a tile odometer at a physical word that is not a base word are
joined by chains of leaves with a common site (`MeetStatement`). The common sites are corners of
the standard tiles: the origin, `1`, the periods `X`, `Y + 1` and their half-turns about the centre
`X + Y + (1,-1)` ("the standard corners `0, 1, X - i, X, Y + 1, X + Y - i`", the proof of Proposition 9.2).

* `IdentMeetStd`: the odd and even standard tiles without correction
  (`Meet.meet_P_plain`, `Meet.meet_Q_plain`).
* `IdentMeetAlt`: the odd and even alternate tiles without correction, when the word before the
  last letter is not a base word (`Meet.meet_J_plain`, `Meet.meet_H_plain`). -/
