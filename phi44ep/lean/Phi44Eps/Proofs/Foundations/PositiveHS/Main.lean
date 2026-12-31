module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.PositiveHS.Covariance
import Phi44Eps.Proofs.Foundations.PositiveHS.Drift
import Phi44Eps.Proofs.Foundations.PositiveHS.MatrixBound
import Phi44Eps.Proofs.Foundations.PositiveHS.Mobility
import Phi44Eps.Proofs.Foundations.PositiveHS.Model
import Phi44Eps.Proofs.Foundations.PositiveHS.PathFlow
import Phi44Eps.Proofs.Foundations.PositiveHS.Potential
import Phi44Eps.Proofs.Foundations.PositiveHS.Resolvent
import Mathlib.Analysis.Matrix.Order

/-!
# The formula of Helffer and Sjöstrand for positive perturbations

`PositiveHelfferSjostrand.Stmt` (the general form of Lemma 19.3, paper `paper/phi44eps.tex`, lines 8113–8168). The energies `U_h` have the same Hessian, so `∂U_h = ∂U_{h₀} + c(h)` with a continuous `c`. For one white
noise the flows of all these energies are given by `exists_pathFlow`, and `𝒥_h(k) = ∫₀^∞ E[𝒦(t)] dt`.
-/

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

open PositiveHS

open scoped MatrixOrder in
private theorem exists_factor {X : Type} [Fintype X] [DecidableEq X] {D : Matrix X X ℝ} (hD : D.PosSemidef) : ∃ B : Matrix X X ℝ, D = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨B, by rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB⟩

/-- The flows of a family of energies with the same Hessian, driven by one white noise. -/
private theorem exists_models {S X : Type} [TopologicalSpace S] [Nonempty S] [Fintype X] [DecidableEq X] {D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {U : S → (X → ℝ) → ℝ}
    (hU : ∀ h, IsPositivePerturbation D Pbar G (U h)) (hc : Continuous fun p : S × (X → ℝ) => spinGradient (U p.1) p.2) :
    ∃ (B : Matrix X X ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (Φ : S → Ω → (X → ℝ) → ℝ≥0 → X → ℝ) (K : S → Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ),
      IsProbabilityMeasure P ∧ (∀ h, IsModel B D Pbar G (U h) W P (Φ h) (K h)) ∧ ∀ ω, Continuous (uncurry fun (y : S × (X → ℝ)) (t : ℝ≥0) => K y.1 ω y.2 t) := by
  obtain ⟨h₀⟩ := ‹Nonempty S›
  obtain ⟨B, hB⟩ := exists_factor (hU h₀).posDef.posSemidef
  obtain ⟨Ω, mΩ, P, W, hP, hW, hWc⟩ := exists_noise X
  let c : S → X → ℝ := fun h => spinGradient (U h) 0 - spinGradient (U h₀) 0
  have hcc : Continuous c := by
    have h1 : Continuous fun h => spinGradient (U h) 0 := hc.comp (continuous_id.prodMk continuous_const)
    exact h1.sub continuous_const
  have hf (ω : Ω) : Continuous fun t : ℝ≥0 => √2 • (Bᵀ *ᵥ fun y => W y t ω) := by
    have h1 : Continuous fun (t : ℝ≥0) (y : X) => W y t ω := continuous_pi (hWc ω)
    fun_prop
  choose Φ K hΦ using fun ω => exists_pathFlow (hU h₀) (hf ω)
  have hdrift (h : S) : diffusionDrift B (U h) = shiftedDrift D (U h₀) (c h) := by
    funext φ
    rw [diffusionDrift, shiftedDrift, ← hB, gradient_sub_const (hU h).energy.contDiff (hU h₀).energy.contDiff (fun φ => by rw [(hU h).hessian, (hU h₀).hessian]) φ]
  refine ⟨B, Ω, mΩ, P, W, fun h ω => Φ ω (c h), fun h ω => K ω (c h), hP, fun h => ?_, fun ω => ?_⟩
  · refine ⟨hB.symm, hU h, ⟨hW, ae_of_all _ fun ω u => ⟨(hΦ ω).start _ _, ?_⟩⟩, fun ω => (hΦ ω).start _, fun ω => ?_, fun ω => ?_, fun ω => (hΦ ω).hasFDerivAt _,
      fun ω => (hΦ ω).bounds _, fun ω => (hΦ ω).equation _⟩
    · rw [IsDiffusionPath, hdrift]
      exact (hΦ ω).path (c h) u
    · exact (hΦ ω).continuous.comp (continuous_const.prodMk continuous_id)
    · exact (hΦ ω).continuous_tangent.comp (continuous_const.prodMk continuous_id)
  · have h1 : Continuous fun p : (S × (X → ℝ)) × ℝ≥0 => (c p.1.1, p.1.2, p.2) := by fun_prop
    exact (hΦ ω).continuous_tangent.comp h1

/-- **The formula of Helffer and Sjöstrand for positive perturbations.** -/
public theorem positiveHelfferSjostrand : Phi44Eps.PositiveHelfferSjostrand.Stmt := by
  intro S X _ _ _ _ _ D Pbar G U hU hc
  obtain ⟨B₀, Ω, _, P, W, Φ, K, hP, hmodel, hKc⟩ := exists_models hU hc
  obtain ⟨h₀⟩ := ‹Nonempty S›
  have h0 := Perturbation.Pbar_nonneg (hU h₀)
  have hr := (hU h₀).row_sum
  refine ⟨(exists_decay h0 hr).1, fun h => potential P (K h), ?_, fun h => ⟨(hmodel h).potential_bounds, fun v f hf => (hmodel h).covariance_eq v hf, fun B hB v x => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := isDecaying_mean (Y := S × (X → ℝ)) (K := fun ω y t => K y.1 ω y.2 t) (P := P)
      (fun ω => ⟨h0, hr, fun y t a b => (hmodel y.1).bounds ω y.2 t a b⟩) hKc (fun y t a b => (hmodel y.1).integrable_tangent t y.2 a b) h0 hr
    exact h1.continuous_timeIntegral h2
  · obtain ⟨h1, h2, h3⟩ := (hmodel h).resolvent_equation v x
    exact ⟨h1, h2, h3.trans (diffusionResolvent_congr (hmodel h).isUnit_det ((hmodel h).mobility.trans hB.symm) one_pos _)⟩

end Phi44Eps.Proofs
