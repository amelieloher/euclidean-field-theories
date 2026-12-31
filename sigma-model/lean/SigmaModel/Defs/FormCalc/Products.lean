module

public import SigmaModel.Defs.FormCalc.Hodge
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# x.s1213.norm, x.s1011.labels: wedges, extension by zero, and the energy of a form

(Paper, L4326–L4336, L4836, L5895–L5900.)

* `wedgeArr X Y` are the components of the wedge of two one-forms, in the convention of
  `Bg.wedgeCoeffs`: `X_a Y_b - X_b Y_a`.
* `extendOne s W` extends a one-form on the sites `κ` by zero along an injection `s : κ → ι`.
* `hodgeEnergy w V` is `ℰ_h(V) = ‖V‖² + (h²/β) ⟨V, ℋ V⟩` of L5897 for the constant speed `w = h/√β`,
  and infinite off the form domain. The norm `‖V‖_{p,h}²` of L5896 is
  `‖minPair (hodgeGraph 𝕜 ν w _) V‖²`; the two are dual (`FormCalc.HodgeNormDual`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FormCalc

/-- The components of the wedge of two one-forms. -/
def wedgeArr {ι : Type*} {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (X Y : ι × Fin n → 𝕜) : Idx ι n 2 → 𝕜 :=
  fun I => Bg.wedgeCoeffs X Y (I 0) (I 1)

/-- Extension by zero of the components of a one-form along `s`. -/
noncomputable def extendOne {ι κ : Type*} {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (s : κ → ι)
    (W : Idx κ n 1 → 𝕜) : ι × Fin n → 𝕜 :=
  Function.extend (Prod.map s id) (fun b => W fun _ => b) 0

variable {ι : Type*} [Fintype ι] {n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] {ν : Measure (Config ι n)}

/-- The energy `‖V‖² + ‖δ_w V‖² + ‖d_w V‖²`, infinite off `Dom δ_w ∩ Dom d_w`. -/
noncomputable def hodgeEnergy (w : ι → ℝ) (V : FormSp 𝕜 ν (p + 1)) : ℝ≥0∞ :=
  ⨅ (P : WithLp 2 (FormSp 𝕜 ν (p + 1) × PairSp 𝕜 ν p)) (_ : P ∈ hodgeGraph 𝕜 ν w p)
    (_ : P.fst = V), ENNReal.ofReal (‖P‖ ^ 2)

end SigmaModel.FormCalc
