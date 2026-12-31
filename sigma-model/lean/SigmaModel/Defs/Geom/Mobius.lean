module

public import SigmaModel.Defs.Dynamics

/-!
# b.del.mobius, P2:L4094–4108

The sphere maps in the upper half-space chart, used in the proof of the joining lemma
(deviation V67). Literal formulas, including at the pole.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SigmaModel

noncomputable section

/-- Denominator of the half-space chart action. The north pole is (0,0,1). -/
def halfSpaceMobiusDenom (y : E2) (η : ℝ) (w : Amb 3) : ℝ :=
  let σ := 1 - w 2
  let u : E2 := WithLp.toLp 2 ![w 0, w 1]
  2 - σ - 2 * inner ℝ u y + (‖y‖ ^ 2 + η ^ 2) * σ

/-- Stereographic action ζ ↦ (ζ-y)/η, η > 0. -/
def halfSpaceMobius (y : E2) (η : ℝ) (w : Amb 3) : Amb 3 :=
  let d := halfSpaceMobiusDenom y η w
  let σ := 1 - w 2
  WithLp.toLp 2 ![2 * η * (w 0 - y 0 * σ) / d,
    2 * η * (w 1 - y 1 * σ) / d, (d - 2 * η ^ 2 * σ) / d]

/-- Squared dilation in the half-space chart, also at the north pole. -/
def halfSpaceMobiusDilation (y : E2) (η : ℝ) (w : Amb 3) : ℝ :=
  4 * η ^ 2 / (halfSpaceMobiusDenom y η w) ^ 2

end
end SigmaModel
