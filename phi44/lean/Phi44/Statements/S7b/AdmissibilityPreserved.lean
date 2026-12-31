module

public import Phi44.Defs.S7b.ModeShift
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.13 (`p.adm`, paper line 1401): admissibility is preserved

The proof in the paper has about 2500 words. Besides `ModeShift.Stmt` (Step 1) there are three intermediate statements:
`StepImage.Regular.Stmt` (Step 8), `AdmissibilityPreserved.OrdersTwoToFour.Stmt` (Steps 2–5, with the preliminary bound of order three of
Step 7) and `AdmissibilityPreserved.OrderFive.Stmt` (Step 6). Step 7 and the choice of the constants remain for the proposition.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- `w̄` of e.mode (paper line 1405): the capacity e.cap for `D = H''(φ⋆) - H''(0)` and the weight `w`. -/
noncomputable def modeWeight (b : ℕ) [NeZero b] {N' : ℕ} [NeZero N'] (ϱ δ : ℝ) (H : TorusField (b * N') → ℝ)
    (φs w : TorusField (b * N')) : TorusField N' :=
  capacityWeight b ϱ δ (hessian H φs - hessian H 0) w

/-- **Intermediate statement for Proposition 7.13** (Step 8, paper line 1534): *the image `H'` is even and smooth and has the symmetries
of the lattice*, and its derivatives of every order `k ≥ 2` are bounded. The step is in its domain (`StepDomain b N' H` of
`S7`: the density is integrable at every `φ'`), so `rgStep` is the paper's `H'`. -/
def StepImage.Regular.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (ε : ℝ) (H : TorusField (b * N') → ℝ),
    ε ≤ ε₀ → IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε H →
      StepDomain b N' H ∧ IsRegularEnergy (rgStep b N' H)

/-- **Intermediate statement for Proposition 7.13** (Steps 2–5, paper lines 1437–1505, and the preliminary bound of Step 7, line 1518). At
every `φ'`, with the mode `φ⋆`, a weight `w` of `H` at `φ⋆` and `w̄ = modeWeight`: clause (ii) at level `m + 1`; the preliminary
`|∂³H'(φ')| ≤ C(b) ε ⟦√w̄⟧_{4ϱ'}`; and the two bounds of order four in clause (iii) at the size `ε'`. Clause (i) for `H'` is not needed here.

`C(b)` is chosen after `b` and before `θ`, `Λ'`, `ς`: Step 7 takes `ς` small depending on it (lines 1532 and 1538). The conclusion
asserts that the step is in its domain (`StepDomain`), as it reads `rgStep b N' H`, and that the infimum in `modeWeight` is
attained (`CapacityAttained`, D8: `w̄` is the minimum of e.cap; `CapacityNormalization.Stmt`, as `e.curv` at `φ⋆` gives
`D - δΔ_w ≥ γw ≥ 0`). -/
def AdmissibilityPreserved.OrdersTwoToFour.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b in atTop, ∃ Cb > (0 : ℝ),
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (ε ε' : ℝ) (H : TorusField (b * N') → ℝ),
    ε ≤ ε₀ → 9 / 10 * ε ≤ ε' → ε' ≤ ε₀ → IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε H →
    ∀ (φ' : TorusField N') (φs w : TorusField (b * N')), IsMode b H φ' φs → IsWeight w →
    AdmAtField ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ ε H φs w →
      StepDomain b N' H ∧
      CapacityAttained b ϱ δ (hessian H φs - hessian H 0) w ∧
      IsWeight (modeWeight b ϱ δ H φs w) ∧
      CurvatureBounds (κ * δ) δ Λ ϱ (hessian (rgStep b N' H) φ' - hessian (rgStep b N' H) 0) (modeWeight b ϱ δ H φs w) ∧
      (∀ xs : Fin 3 → TorusSite N', |derivEntry 3 (rgStep b N' H) φ' xs| ≤
        Cb * ε * env (4 * ϱ') (fun x => √(modeWeight b ϱ δ H φs w x)) xs) ∧
      (∀ xs : Fin 4 → TorusSite N', |derivEntry 4 (rgStep b N' H) φ' xs - derivEntry 4 (rgStep b N' H) 0 xs| ≤
        Λ' * ε' ^ 2 * env ϱ' (modeWeight b ϱ δ H φs w) xs) ∧
      ∀ f : TorusField N',
        iteratedFDeriv ℝ 4 (rgStep b N' H) φ' (fun _ => f) - iteratedFDeriv ℝ 4 (rgStep b N' H) 0 (fun _ => f) ≤
          ς * ε' ^ 2 * ∑ x, ∑ y, modeWeight b ϱ δ H φs w x * Real.exp (-ϱ' * torusDist x y) * f y ^ 4

/-- **Intermediate statement for Proposition 7.13** (Step 6, paper lines 1507–1516): clause (iv) at level `m + 1` at the size `ε'`, at every `φ'`,
with the mode `φ⋆`, a weight `w` of `H` at `φ⋆` and `w̄ = modeWeight`. The conclusion asserts `StepDomain` and `CapacityAttained`
. -/
def AdmissibilityPreserved.OrderFive.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (ε ε' : ℝ) (H : TorusField (b * N') → ℝ),
    ε ≤ ε₀ → 9 / 10 * ε ≤ ε' → ε' ≤ ε₀ → IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε H →
    ∀ (φ' : TorusField N') (φs w : TorusField (b * N')), IsMode b H φ' φs → IsWeight w →
    AdmAtField ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ ε H φs w →
    StepDomain b N' H ∧
    CapacityAttained b ϱ δ (hessian H φs - hessian H 0) w ∧
    ∀ (z' : TorusField N') (xs : Fin 5 → TorusSite N'),
      |derivEntry 5 (oddIncrement (rgStep b N' H) φ') z' xs| ≤
        ε' ^ 2 * √ε' * envGrowth ϱ' (fun x => √(modeWeight b ϱ δ H φs w x)) xs z' ∧
      |derivEntry 5 (evenIncrement (rgStep b N' H) φ') z' xs| ≤
        ε' ^ 2 * √ε' * envGrowth ϱ' (modeWeight b ϱ δ H φs w) xs z'

/-- **Proposition 7.13** (`p.adm`, paper lines 1400–1407, proof 1345–1475).

Paper: *Let the constants be as in Section 7.2, and let `ε_0 > 0` be small depending on them. Let `H` be admissible of size `ε ≤ ε_0` at level
`m < M`, with `t ≤ b⁻²θ` in (i). Let `H'` be its image under (e.Rmap), and let `9/10 ε ≤ ε' ≤ ε_0`. If `H'` satisfies (i) at level `m + 1` with the
size `ε'`, then `H'` is admissible of size `ε'`. Its weight at `φ'` is given by (e.cap) with (e.mode) `D = H''(φ⋆) - H''(0)`, `w = w(φ⋆)`,
`φ⋆ = argmin_φ (H(φ) + ½|Tφ - φ'|²)`.*

Order of the constants: the order of Section 7.2, `ε₀` last. `c₀` and `ζ` enter only the proof and are omitted, as in `WeightRenewal.Stmt`.

Form of the Lean statement.
* `H' = rgStep b N' H`. Added: the step is in its domain, `StepDomain b N' H` (`S7`; the density is integrable at every `φ'`),
  so `H'` is the true image. The hypothesis "`H'` satisfies (i)" reads `rgStep b N' H` too; the paper takes it for the true
  image, and the conclusion `StepDomain` makes it so.
* Added: the mode exists and is unique (the paper's first lines of Step 1, implicit in `argmin`).
* "Its weight at `φ'` is given by …": for every weight `w` with which `H` satisfies (ii)–(iv) at `φ⋆`, the function `w̄ = modeWeight` is a weight and `H'`
  satisfies (ii)–(iv) with it. So a weight may be chosen at each level from any one of the level before, as Section 7.7 and
  line 4017 ("choose the weights successively") need.
* Added: the infimum in `modeWeight` is attained (`CapacityAttained`), so that `w̄` is the minimum of e.cap. -/
def AdmissibilityPreserved.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (ε ε' : ℝ) (H : TorusField (b * N') → ℝ),
    ε ≤ ε₀ → 9 / 10 * ε ≤ ε' → ε' ≤ ε₀ → IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε H →
    (∃ ν t, AdmBase ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N' ε' (rgStep b N' H) ν t) →
      StepDomain b N' H ∧
      IsAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N' ε' (rgStep b N' H) ∧
      ∀ φ' : TorusField N', (∃! φs, IsMode b H φ' φs) ∧
        ∀ φs w : TorusField (b * N'), IsMode b H φ' φs → IsWeight w →
          AdmAtField ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ ε H φs w →
            CapacityAttained b ϱ δ (hessian H φs - hessian H 0) w ∧
            IsWeight (modeWeight b ϱ δ H φs w) ∧
            AdmAtField ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ ε' (rgStep b N' H) φ' (modeWeight b ϱ δ H φs w)

end Phi44
