module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.S8b.Coef.CenteredMoments
import Phi44.Proofs.S8b.Coef.MasslessAliases
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-!
# Transporting the cubic displacement moment at zero mass

With the two fine sites fixed, the coarse displacement splits into the
rescaled fine displacement and two centered conditional-mean displacements.
The linear terms vanish and the two quadratic corrections are precisely
the mass-projection second moment (paper lines 2148–2160).
-/

namespace Phi44.Proofs

private theorem coef_hasSum_product {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun z : ι × κ => f z.1 * g z.2) (a * b) := by
  apply hf.mul hg
  have hh := hf.summable.abs.mul_of_nonneg hg.summable.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  exact hh.of_norm_bounded fun z => by rw [Real.norm_eq_abs, abs_mul]

/-- Summing over the two coarse legs gives the rescaled uncontracted
displacement and a correction proportional to the mass-projection
moment. The sum is absolutely convergent at every pair of fine sites. -/
public theorem coef_condMean_massless_transport_secondMoment
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : Site) :
    let s := (b : ℝ) ^ m
    HasSum (fun z : Site × Site =>
        condMeanZ4 b 0 m ν 0 x z.1 * condMeanZ4 b 0 m ν 0 y z.2 *
          ((z.2 0 : ℝ) - (z.1 0 : ℝ)) ^ 2)
      (s⁻¹ ^ 2 * ((((y 0 : ℝ) - (x 0 : ℝ)) / s) ^ 2 +
        secondMomentZ4 (refInvDerivTZ4 b m ν 0))) := by
  intro s
  let f := condMeanZ4 b 0 m ν 0 x
  let g := condMeanZ4 b 0 m ν 0 y
  let w (u : Site) := (u 0 : ℝ) - (x 0 : ℝ) / s
  let v (u : Site) := (u 0 : ℝ) - (y 0 : ℝ) / s
  let d := ((y 0 : ℝ) - (x 0 : ℝ)) / s
  let a := 2 * ν * tau b m - (1 - s⁻¹ ^ 2) / 12
  have ⟨hf₀, hf₁, hf₂⟩ := coef_condMean_centered_moments hs hv hg b hb ho m hν x
  have ⟨hg₀, hg₁, hg₂⟩ := coef_condMean_centered_moments hs hv hg b hb ho m hν y
  change HasSum f s⁻¹ at hf₀
  change HasSum g s⁻¹ at hg₀
  change HasSum (fun u => w u * f u) 0 at hf₁
  change HasSum (fun u => v u * g u) 0 at hg₁
  change HasSum (fun u => w u ^ 2 * f u) (s⁻¹ * a) at hf₂
  change HasSum (fun u => v u ^ 2 * g u) (s⁻¹ * a) at hg₂
  have h₀ := (coef_hasSum_product hf₀ hg₀).mul_left (d ^ 2)
  have h₁ := coef_hasSum_product hf₂ hg₀
  have h₂ := coef_hasSum_product hf₀ hg₂
  have h₃ := (coef_hasSum_product hf₁ hg₀).mul_left (-(2 * d))
  have h₄ := (coef_hasSum_product hf₀ hg₁).mul_left (2 * d)
  have h₅ := (coef_hasSum_product hf₁ hg₁).mul_left (-2)
  have he : secondMomentZ4 (refInvDerivTZ4 b m ν 0) = 2 * a := by
    rw [coef_massless_massProjection_explicit htotal hfourier b hb ho m ν hν]
    dsimp [a, s]
    ring
  change HasSum (fun z : Site × Site => f z.1 * g z.2 * ((z.2 0 : ℝ) - (z.1 0 : ℝ)) ^ 2)
    (s⁻¹ ^ 2 * (d ^ 2 + secondMomentZ4 (refInvDerivTZ4 b m ν 0)))
  rw [he, show s⁻¹ ^ 2 * (d ^ 2 + 2 * a) =
      d ^ 2 * (s⁻¹ * s⁻¹) + s⁻¹ * a * s⁻¹ + s⁻¹ * (s⁻¹ * a) +
        (-(2 * d)) * (0 * s⁻¹) + (2 * d) * (s⁻¹ * 0) + (-2) * (0 * 0) by ring]
  refine (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅).congr_fun fun z => ?_
  dsimp only [v, w, d]
  ring

end Phi44.Proofs
