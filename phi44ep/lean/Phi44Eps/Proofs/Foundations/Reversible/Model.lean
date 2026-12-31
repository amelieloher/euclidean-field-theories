module

public import Phi44Eps.Proofs.Foundations.Reversible.Pullback
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Phi44Eps.Proofs.Foundations.Reversible.PathLaw.PathReversal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The solution as a functional of the initial field and the noise

The solution `u` of `du = -Bᵀ B ∂U(u) dt + √2 Bᵀ dw` is a measurable function `H(y₀, w)` of `y₀ = (Bᵀ)⁻¹ u(0)`
and the path `w` of the noise (`diffusion_eq_pull`). Under the product of the law `e^{-U}` and the Wiener
measure, the process `H` on a time interval `[s, s + d]` has the same finite-dimensional laws as its reversal
(`exists_reversibleModel`). Background for paper `paper/phi44eps.tex`, lines 5673, 6137, 7574, 8104.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal Matrix Gradient

namespace Phi44Eps.Proofs.Reversible

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem push_drift {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (φ : X → ℝ) : push B (diffusionDrift B U φ) = -∇ (fun y => U (pull B y)) (push B φ) := by
  rw [gradient_pull B hU, diffusionDrift, map_neg, ← Matrix.mulVec_mulVec, push_transpose_mulVec hB]
  simp only [pull_push hB]

/-- The solution is the image under `Bᵀ` of the diffusion with the energy `U(Bᵀ y)`. -/
private theorem diffusion_eq_pull {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (K : ℝ) (hess : ∀ y v : EuclideanSpace ℝ X, -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ)
    {w : X → ℝ≥0 → ℝ} {G : Wiener.WienerPath X} (hG : ∀ t, G t = WithLp.toLp 2 fun x => w x t)
    {u : ℝ≥0 → X → ℝ} (hu : IsDiffusionPath B U w u) (t : ℝ≥0) :
    u t = pull B (PathLaw.diffPath (fun y => U (pull B y)) (contDiff_pull B hU) K hess (push B (u 0), G) t) := by
  let Ψ : EuclideanSpace ℝ X → ℝ := fun y => U (pull B y)
  let Y : C(ℝ≥0, EuclideanSpace ℝ X) := ⟨fun t => push B (u t), (push B).continuous.comp hu.continuous⟩
  have hY (t : ℝ≥0) : Y t = push B (u 0) + ((√2 • G) t - (√2 • G) 0) -
      ∫ s in (0 : ℝ)..(t : ℝ), ∇ Ψ (Y s.toNNReal) := by
    let F : ℝ → X → ℝ := fun s => diffusionDrift B U (u s.toNNReal)
    have hgrad : Continuous (∇ Ψ) :=
      (Energy.contDiff_gradient (contDiff_pull B hU) (m := 1) (by norm_num)).continuous
    have hpF (s : ℝ) : push B (F s) = -∇ Ψ (Y s.toNNReal) := push_drift hB hU _
    have hFe : F = fun s => pull B (-∇ Ψ (Y s.toNNReal)) := by
      funext s
      rw [← hpF, pull_push hB]
    have hF : IntervalIntegrable F volume 0 t := by
      rw [hFe]
      exact ((pull B).continuous.comp
        (hgrad.comp (Y.continuous.comp continuous_real_toNNReal)).neg).intervalIntegrable _ _
    have hvec : u t = u 0 + (∫ s in (0 : ℝ)..(t : ℝ), F s) +
        (√2 • (Bᵀ *ᵥ fun y => w y t) - √2 • (Bᵀ *ᵥ fun y => w y 0)) := by
      funext x
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).intervalIntegral_comp_comm hF
      simp only [ContinuousLinearMap.proj_apply] at h1
      rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, ← h1]
      exact hu.integral_eq t x
    change push B (u t) = _
    rw [hvec, map_add, map_add, map_sub, map_smul, map_smul, push_transpose_mulVec hB, push_transpose_mulVec hB,
      ← hG, ← hG, ← (push B).intervalIntegral_comp_comm hF]
    simp_rw [hpF]
    rw [intervalIntegral.integral_neg, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
    abel
  have h := (Flow.conditionalDerivativeFlow_path_existsUnique Ψ (contDiff_pull B hU) K hess (push B (u 0))
    (√2 • G)).unique hY (Flow.gradientDiffusionPath_apply Ψ (contDiff_pull B hU) K hess (push B (u 0)) (√2 • G))
  rw [← pull_push hB (u t)]
  exact congrArg (pull B) (congrArg (fun Z : C(ℝ≥0, EuclideanSpace ℝ X) => Z t) h)

/-- The solution as a measurable function of the initial field and the noise, and its reversibility. -/
public theorem exists_reversibleModel {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ}
    (hU : IsGibbsEnergy U) :
    ∃ H : EuclideanSpace ℝ X × Wiener.WienerPath X → C(ℝ≥0, X → ℝ), Measurable H ∧
      (∀ (w : X → ℝ≥0 → ℝ) (G : Wiener.WienerPath X), (∀ t, G t = WithLp.toLp 2 fun x => w x t) →
        ∀ u : ℝ≥0 → X → ℝ, IsDiffusionPath B U w u → ∀ t, u t = H (push B (u 0), G) t) ∧
      ∀ (s d : ℝ≥0) (n : ℕ) (t : Fin n → ℝ≥0), (∀ i, t i ≤ d) →
        (((gibbsMeasure U).map (push B)).prod (Wiener.wienerMeasure X)).map (fun z i => H z (s + t i)) =
          (((gibbsMeasure U).map (push B)).prod (Wiener.wienerMeasure X)).map (fun z i => H z (s + d - t i)) := by
  obtain ⟨K, hess⟩ := exists_hess_pull B hU.contDiff hU.semiconvex
  let Ψ : EuclideanSpace ℝ X → ℝ := fun y => U (pull B y)
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_pull B hU.contDiff
  obtain ⟨hZ, hν⟩ := gibbs_pull hB hU.contDiff hU.isProbabilityMeasure
  let D := PathLaw.diffPath Ψ hΨ K hess
  have hD : Measurable D := PathLaw.measurable_diffPath Ψ hΨ K hess
  let R : C(ℝ≥0, EuclideanSpace ℝ X) → C(ℝ≥0, X → ℝ) := fun γ => ⟨fun t => pull B (γ t), (pull B).continuous.comp γ.continuous⟩
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.2 fun t =>
    (pull B).continuous.measurable.comp (continuous_eval_const t).measurable
  refine ⟨fun z => R (D z), hR.comp hD, fun w G hG u hu t => diffusion_eq_pull hB hU.contDiff K hess hG hu t, ?_⟩
  intro s d n t ht
  rw [hν]
  have hprob : IsProbabilityMeasure (Energy.gibbs Ψ) := isProbabilityMeasure_tilted hZ
  have hseg := PathLaw.diffLaw_segment_reversal Ψ hΨ K hess (Energy.gibbs Ψ)
    (Flow.semigroupBrownian_invariant Ψ hΨ K hess hZ) (Flow.semigroupBrownian_reversible Ψ hΨ K hess hZ) s d
  let E : C(ℝ≥0, EuclideanSpace ℝ X) → Fin n → X → ℝ := fun γ i => pull B (γ (t i))
  have hE : Measurable E := measurable_pi_iff.2 fun i =>
    (pull B).continuous.measurable.comp (continuous_eval_const (t i)).measurable
  have hF : Measurable (PathLaw.segFwd (F := EuclideanSpace ℝ X) s d) :=
    (ContinuousMap.continuous_precomp (⟨fun u => s + min u d, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).measurable
  have hBw : Measurable (PathLaw.segBwd (F := EuclideanSpace ℝ X) s d) :=
    (ContinuousMap.continuous_precomp (⟨fun u => s + d - min u d, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).measurable
  have h := congrArg (fun m : Measure C(ℝ≥0, EuclideanSpace ℝ X) => m.map E) hseg
  simp only at h
  rw [Measure.map_map hF hD, Measure.map_map hBw hD, Measure.map_map hE (hF.comp hD),
    Measure.map_map hE (hBw.comp hD)] at h
  have e1 : (fun z (i : Fin n) => R (D z) (s + t i)) = E ∘ PathLaw.segFwd s d ∘ D := by
    funext z i
    simp only [R, E, Function.comp_apply, PathLaw.segFwd, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      min_eq_left (ht i)]
  have e2 : (fun z (i : Fin n) => R (D z) (s + d - t i)) = E ∘ PathLaw.segBwd s d ∘ D := by
    funext z i
    simp only [R, E, Function.comp_apply, PathLaw.segBwd, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      min_eq_left (ht i)]
  rw [e1, e2]
  exact h

end Phi44Eps.Proofs.Reversible
