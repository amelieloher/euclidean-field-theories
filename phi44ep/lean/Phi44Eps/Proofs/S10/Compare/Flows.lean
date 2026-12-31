module

public import Phi44Eps.Proofs.S10.Compare.Moves
public import Phi44Eps.Proofs.S10.Compare.Norms
public import Phi44Eps.Statements.S10.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The derivative of a measure along the flow

Paper `paper/phi44eps.tex`, lines 1795–1799 and 3561–3565. `FlowsAt R ν δ` says that `δ` is the derivative `ν̇_R`, "in the sense of (e.flow.dot)". It is stable under differences, orthogonal maps and a change of the unit of length.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps KernelNorm

variable {m : ℕ} {R : ℝ}

/-- `δ` is the derivative `ν̇_R` against test functions. -/
@[expose] def FlowsAt (R : ℝ) (ν : ℝ → SignedMeasure (Fin m → Space)) (δ : SignedMeasure (Fin m → Space)) : Prop :=
  ∀ F : (Fin m → Space) → ℝ, IsEvolutionTest F → HasDerivAt (fun r => ∫ᵛ z, F z ∂•(ν r)) (R⁻¹ * (∫ᵛ z, F z ∂•δ - ∫ᵛ z, fderiv ℝ F z z ∂•(ν R))) R

/-! ### The radial derivative of a test function -/

theorem fderiv_const (F : (Fin m → Space) → ℝ) (hF : IsEvolutionTest F) (z : Fin m → Space) (c : Space) : fderiv ℝ F z (fun _ => c) = 0 := by
  have h1 := ((hF.contDiff.differentiable one_ne_zero) (z + (0 : ℝ) • fun _ => c)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : Fin m => c)).const_add z)
  have h2 : (F ∘ fun t : ℝ => z + id t • fun _ : Fin m => c) = fun _ => F z := by
    funext t
    exact hF.translate z (t • c)
  have h3 : HasDerivAt (fun _ : ℝ => F z) (fderiv ℝ F (z + (0 : ℝ) • fun _ => c) ((1 : ℝ) • fun _ => c)) 0 := by rwa [h2] at h1
  have h4 := h3.unique (hasDerivAt_const (0 : ℝ) (F z))
  rwa [zero_smul, add_zero, one_smul] at h4

theorem abs_radial_le {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) : ∃ A : ℝ, 0 ≤ A ∧ (∀ z, |F z| ≤ A) ∧ ∀ z, |fderiv ℝ F z z| ≤ A * (1 + configDiam z) ^ 400 := by
  obtain ⟨A, hA⟩ := hF.bounded
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0).1
  refine ⟨A, hA0, fun z => (hA z).1, fun z => ?_⟩
  have hd : 0 ≤ configDiam z := Metric.diam_nonneg
  have h1 : 1 ≤ (1 + configDiam z) ^ 400 := one_le_pow₀ (le_add_of_nonneg_right hd)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim z 0, map_zero, abs_zero, ← Subsingleton.elim z 0]
    exact mul_nonneg hA0 (zero_le_one.trans h1)
  have e : fderiv ℝ F z z = fderiv ℝ F z (z - fun _ => z ⟨0, hm⟩) := by rw [map_sub, fderiv_const F hF, sub_zero]
  have h2 : ‖z - fun _ => z ⟨0, hm⟩‖ ≤ configDiam z := (pi_norm_le_iff_of_nonneg hd).2 fun i => dist_le_configDiam z i ⟨0, hm⟩
  rw [e]
  refine ((fderiv ℝ F z).le_opNorm _).trans (mul_le_mul (hA z).2 (h2.trans ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_right hd) (by norm_num)))) (norm_nonneg _) hA0)

theorem continuous_radial {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) : Continuous fun z => fderiv ℝ F z z := (hF.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_id

theorem integrable_radial {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) {ν : SignedMeasure (Fin m → Space)} (hν : cOne ν ≠ ⊤) : Integrable (fun z => fderiv ℝ F z z) ν.variation := by
  obtain ⟨A, hA0, -, hA⟩ := abs_radial_le hF
  refine ⟨(continuous_radial hF).measurable.aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ z, ‖fderiv ℝ F z z‖ₑ ∂ν.variation ≤ ENNReal.ofReal A * cOne ν := by
    rw [cOne, configNormOne, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hA0]
    exact ENNReal.ofReal_le_ofReal (hA z)
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.lt_top)

/-! ### The operations -/

theorem FlowsAt.congr {ν ν' : ℝ → SignedMeasure (Fin m → Space)} {δ : SignedMeasure (Fin m → Space)} (h : FlowsAt R ν δ) (he : ∀ᶠ r in 𝓝 R, ν' r = ν r) : FlowsAt R ν' δ := fun F hF => by
  have h1 := (h F hF).congr_of_eventuallyEq (he.mono fun r hr => congrArg (fun μ : SignedMeasure (Fin m → Space) => ∫ᵛ z, F z ∂•μ) hr : (fun r => ∫ᵛ z, F z ∂•(ν' r)) =ᶠ[𝓝 R] fun r => ∫ᵛ z, F z ∂•(ν r))
  rwa [← he.self_of_nhds] at h1

theorem FlowsAt.sub {ν ν' : ℝ → SignedMeasure (Fin m → Space)} {δ δ' : SignedMeasure (Fin m → Space)} (h : FlowsAt R ν δ) (h' : FlowsAt R ν' δ') (h1 : cOne (ν R) ≠ ⊤) (h1' : cOne (ν' R) ≠ ⊤) :
    FlowsAt R (fun r => ν r - ν' r) (δ - δ') := fun F hF => by
  obtain ⟨A, -, hA, -⟩ := abs_radial_le hF
  have hFm := hF.contDiff.continuous.measurable
  simp only [integral_sub_bdd _ _ hFm hA]
  refine ((h F hF).sub (h' F hF)).congr_deriv ?_
  rw [VectorMeasure.integral_sub_vectorMeasure (integrable_radial hF h1) (integrable_radial hF h1')]
  ring

/-- `rotateConfig O` as a linear map. -/
private noncomputable def turnMap (O : Space ≃ₗᵢ[ℝ] Space) : (Fin m → Space) →L[ℝ] (Fin m → Space) :=
  ContinuousLinearMap.pi fun i => (O : Space →L[ℝ] Space).comp (ContinuousLinearMap.proj i)

private theorem fderiv_turn {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) (O : Space ≃ₗᵢ[ℝ] Space) (z : Fin m → Space) :
    fderiv ℝ (fun z => F (rotateConfig O z)) z = (fderiv ℝ F (rotateConfig O z)).comp (turnMap O) := by
  have h := ((hF.contDiff.differentiable one_ne_zero) (turnMap O z)).hasFDerivAt.comp z (turnMap O).hasFDerivAt
  exact h.fderiv

private theorem test_turn {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) (O : Space ≃ₗᵢ[ℝ] Space) : IsEvolutionTest fun z => F (rotateConfig O z) := by
  obtain ⟨A, hA⟩ := hF.bounded
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0).1
  refine ⟨hF.contDiff.comp (turnMap O).contDiff, ⟨A + A * ‖(turnMap O : (Fin m → Space) →L[ℝ] _)‖, fun z => ⟨(hA _).1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩, fun z c => ?_⟩
  · rw [fderiv_turn hF]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hA _).2 (norm_nonneg _))).trans (le_add_of_nonneg_left hA0)
  · have h : rotateConfig O (fun i => z i + c) = fun i => rotateConfig O z i + O c := by
      funext i
      exact map_add O (z i) c
    rw [h]
    exact hF.translate _ _

theorem FlowsAt.rotate {ν : ℝ → SignedMeasure (Fin m → Space)} {δ : SignedMeasure (Fin m → Space)} (h : FlowsAt R ν δ) (O : Space ≃ₗᵢ[ℝ] Space) (h1 : cOne (ν R) ≠ ⊤) :
    FlowsAt R (fun r => (ν r).map (rotateConfig O)) (δ.map (rotateConfig O)) := fun F hF => by
  obtain ⟨A, -, hA, -⟩ := abs_radial_le hF
  have hFm := hF.contDiff.continuous.measurable
  have hO : Measurable (rotateConfig O : (Fin m → Space) → _) := measurable_rotateConfig O
  simp only [integral_map_bdd _ hO hFm hA]
  have h2 := integrable_radial (test_turn hF O) h1
  simp only [fderiv_turn hF] at h2
  rw [VectorMeasure.integral_map hO (continuous_radial hF).measurable.aestronglyMeasurable h2]
  have h3 := h _ (test_turn hF O)
  simp only [fderiv_turn hF] at h3
  exact h3

theorem FlowsAt.scale {N : ℝ} (hN : 0 < N) {ν : ℝ → SignedMeasure (Fin m → Space)} {δ : SignedMeasure (Fin m → Space)} (h : FlowsAt (N * R) ν δ) : FlowsAt R (fun r => ν (N * r)) δ := fun F hF => by
  have h1 := HasDerivAt.comp R (h F hF) ((hasDerivAt_id R).const_mul N)
  refine h1.congr_deriv ?_
  rw [mul_one, mul_inv]
  field_simp

end Phi44Eps.Proofs.Compare
