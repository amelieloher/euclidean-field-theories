module

public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The step differentiated in the bare mass: `Ḣ_m`, `z_m`, `z°_m`, `E_m` (paper, lines 2185–2193)

"Suppose that the coordinates of `H_m` with mass `t_m` are continuously differentiable in `λ`, and let
`z_m = ℓ_m⁻² ∂_λ(ν_m r_m)`. With `C_m = C_m(ν_m, t_m)` let `Ḣ_m = ℓ_m⁻² ∂_λ H_m` and
`z°_m = \overline{E_{ν_m,t_m}[Ḣ_m''(φ_m)]} / \overline{∂_t C_m⁻¹}`. The derivative remainder `E_m` is the least `ε ≥ 0` such that,
for all sites `x` and fields `φ`, `∑_y e^{ϱ'|x-y|} |E_{ν_m,t_m}[Ḣ_m''(φ_m)] - z°_m ∂_t C_m⁻¹|(x,y) ≤ ε` and
`|∂³Ḣ_m(φ)| ≤ ε ⟦1⟧_{ϱ'}(·; φ)`. Here only the energy is differentiated in `λ`, and not the reference or the coordinates."

Encoding.
* `bareDeriv b m Hfam λ = Ḣ_m = ℓ_m⁻² ∂_λ H_m` for a family `Hfam : ℝ → TorusField N → ℝ` of energies indexed by the bare mass,
  pointwise in the field (`deriv`, a literal formula; junk `0` where `l ↦ Hfam l φ` is not differentiable). For the flow the
  family is differentiable in `λ` at every field and every `λ` (`g > 0`; Step 1 of the proof of Proposition 8.13, line 2213):
  this is the background statement `FlowBareDerivative.Stmt` (`Statements/Background/FlowDomain.lean`), and every
  statement that reads `bareDeriv` of the flow also concludes this differentiability. The additive constants of `H_m` (which
  may depend on `λ`) do not enter: only derivatives of `Ḣ_m` in the field of order two and three are read.
* `zCoord b m ν r λ = z_m = ℓ_m⁻² ∂_λ(ν_m r_m)` for coordinate functions `ν, r : ℝ → ℝ` of the bare mass.
* `zCirc b m N ν t Ḣ = z°_m`, at the stiffness `ν` and the mass `t` of the coordinates.
* `DerivRemainderLE ϱ' b m N ν t Ḣ ε`: "`E_m ≤ ε`". The paper's `E_m` reads `Ḣ_m''` under the reference and `∂³Ḣ_m` at all
  fields, so the predicate contains the domain where these are the paper's objects: the
  reference is the paper's (`ν ∈ [1/2, 2]`, `t > 0`, `C_m(ν, t)` positive definite, `\overline{∂_t C_m⁻¹} > 0`), `Ḣ` is `C³`
  and the entries of `Ḣ''` are integrable under the reference. Without this a discontinuous `Ḣ` (Lean's total derivative is `0` at a
  jump) would satisfy it with `ε = 0`. On this domain the set of `ε` satisfying the two bounds is closed and upward closed, so
  `E_m ≤ ε` iff `ε` satisfies them; statements about `E_m` are written with this predicate (`E_{m+1} ≤ ½E_m + Cg_mz_m`
  becomes: every `ε` with `E_m ≤ ε` has `E_{m+1} ≤ ε/2 + Cg_mz_m`), never with an infimum. That `E_m` is finite (some `ε`
  satisfies the predicate) is asserted by `FlowBareDerivative.Stmt` for the flow, and by the statements that read `E_m`.
-/

@[expose] public section

namespace Phi44

variable (b : ℕ) [NeZero b] (m : ℕ)

/-- `Ḣ_m = ℓ_m⁻² ∂_λ H_m` (paper line 2187), for a family of energies indexed by the bare mass, at the bare mass `mass`. -/
noncomputable def bareDeriv {N : ℕ} (Hfam : ℝ → TorusField N → ℝ) (mass : ℝ) : TorusField N → ℝ :=
  fun φ => ((b : ℝ) ^ m) ⁻¹ ^ 2 * deriv (fun l => Hfam l φ) mass

/-- `z_m = ℓ_m⁻² ∂_λ(ν_m r_m)` (paper line 2185), for coordinate functions `ν`, `r` of the bare mass. -/
noncomputable def zCoord (ν r : ℝ → ℝ) (mass : ℝ) : ℝ :=
  ((b : ℝ) ^ m) ⁻¹ ^ 2 * deriv (fun l => ν l * r l) mass

variable (N : ℕ) [NeZero N]

/-- `z°_m = \overline{E_{ν,t}[Ḣ''(φ_m)]} / \overline{∂_t C_m⁻¹(ν, t)}` (paper line 2187). -/
noncomputable def zCirc (ν t : ℝ) (Hdot : TorusField N → ℝ) : ℝ :=
  matrixTotal (refAvgHessian b m N ν t Hdot) / matrixTotal (refInvDerivT b m N ν t)

/-- The derivative remainder is at most `ε` (paper lines 2189–2191): the reference is the paper's (`ν ∈ [1/2, 2]`, `t > 0`,
`C_m(ν, t)` positive definite, so `refLaw` is the Gaussian `E_{ν,t}` of line 592, and the denominator
`\overline{∂_t C_m⁻¹}` of `z°` is positive), `Ḣ` is `C³` and the entries of `Ḣ''` are integrable under the
reference `E_{ν,t}` (the domain of the paper's `E_m`), and for all sites and fields
`∑_y e^{ϱ'|x-y|} |E_{ν,t}[Ḣ''(φ_m)] - z° ∂_t C_m⁻¹|(x, y) ≤ ε` and `|∂³Ḣ(φ)| ≤ ε ⟦1⟧_{ϱ'}(·; φ)`. The first four fields hold
at every `ν ∈ [1/2, 2]`, `t > 0` (`C_m` is positive definite for `ν, t > 0`, `Background/ReferenceInvertible`; the constant
field is an eigenvector of `C_m` with eigenvalue `1/t + τ_m`, so `\overline{∂_t C_m⁻¹} = t⁻²(1/t + τ_m)⁻² > 0`); every
statement of `S8b` reads the predicate at a stiffness of coordinates and a scheduled mass, where they hold. -/
def DerivRemainderLE (ϱ' ν t : ℝ) (Hdot : TorusField N → ℝ) (ε : ℝ) : Prop :=
  ν ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ 0 < t ∧
    (refCov b m N ν t).PosDef ∧ 0 < matrixTotal (refInvDerivT b m N ν t) ∧
    ContDiff ℝ 3 Hdot ∧
    (∀ x y, MeasureTheory.Integrable (fun φ => hessian Hdot φ x y) (refLaw b m N ν t)) ∧
    (∀ x, ∑ y, Real.exp (ϱ' * torusDist x y) *
      |refAvgHessian b m N ν t Hdot x y - zCirc b m N ν t Hdot * refInvDerivT b m N ν t x y| ≤ ε) ∧
    ∀ (φ : TorusField N) (xs : Fin 3 → TorusSite N), |derivEntry 3 Hdot φ xs| ≤ ε * envGrowth ϱ' 1 xs φ

/-- Check of the definition: `E_m ≤ ε` is monotone in `ε` (the paper's `E_m` is a least element). -/
theorem DerivRemainderLE.mono {ϱ' ν t ε ε' : ℝ} {Hdot : TorusField N → ℝ}
    (h : DerivRemainderLE b m N ϱ' ν t Hdot ε) (hε : ε ≤ ε') : DerivRemainderLE b m N ϱ' ν t Hdot ε' := by
  obtain ⟨hν, ht, hC, hd, h3, hi, h2, h4⟩ := h
  refine ⟨hν, ht, hC, hd, h3, hi, fun x => (h2 x).trans hε, fun φ xs => (h4 φ xs).trans (mul_le_mul_of_nonneg_right hε ?_)⟩
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _))
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- Check of the definition: the predicate is never satisfied by a function that is not `C³`, such as the
junk value of a derivative at a jump. -/
theorem DerivRemainderLE.contDiff {ϱ' ν t ε : ℝ} {Hdot : TorusField N → ℝ}
    (h : DerivRemainderLE b m N ϱ' ν t Hdot ε) : ContDiff ℝ 3 Hdot := h.2.2.2.2.1

end Phi44
