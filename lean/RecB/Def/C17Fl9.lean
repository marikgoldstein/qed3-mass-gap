import ShipBase.B3

set_option autoImplicit false

noncomputable section

open Classical

namespace RecB.Def.C17Fl9

abbrev d : ℕ := 3

abbrev L : ℕ := 5

instance instNeZeroD : NeZero d := ⟨by decide⟩

instance instNeZeroL : NeZero L := ⟨by decide⟩

end RecB.Def.C17Fl9

end
