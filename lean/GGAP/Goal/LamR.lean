module

public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

/-- The ratio `κ = λ / e²` of the quartic coupling and the square of the charge: a fixed positive number, a parameter of the model. -/
class LamR where
  /-- the ratio `κ` -/
  lamR : ℝ
  /-- it is positive -/
  pos : 0 < lamR

export LamR (lamR)

end
