module

public import Phi44.Defs.P1b.Gradient
public import Phi44.Proofs.P1.Grad.Integration
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Scalar adjoint pairings for the closed gradient graph of paper line 245. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace Phi44.Proofs.Grad

private theorem update_derivative (x y : Site) (η : Field) (t : ℝ) :
    HasDerivAt (fun r => Function.update η x r y) (if y = x then 1 else 0) t := by
  by_cases hy : y = x
  · subst y
    simp only [Function.update_self, ite_true]
    exact hasDerivAt_id t
  · simp only [Function.update_of_ne hy, hy, ite_false]
    exact hasDerivAt_const _ _

private theorem cylinder_update_derivative {ι : Type*} [Fintype ι] (s : ι → Site)
    (f : (ι → ℝ) → ℝ) (hf : Differentiable ℝ f) (x : Site) (η : Field) (t : ℝ) :
    HasDerivAt (fun r => f fun i => Function.update η x r (s i))
      (fderiv ℝ f (fun i => Function.update η x t (s i)) (fun i => if s i = x then 1 else 0)) t :=
  (hf _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i => update_derivative x (s i) η t)

/-- Chain rule for the spin derivative of a finite-dimensional test. -/
public theorem spinPartial_cylinder_eq {ι : Type*} [Fintype ι] (s : ι → Site)
    (f : (ι → ℝ) → ℝ) (hf : Differentiable ℝ f) (x : Site) (φ : Field) :
    spinPartial (fun η => f fun i => η (s i)) x φ =
      fderiv ℝ f (fun i => φ (s i)) (fun i => if s i = x then 1 else 0) := by
  unfold spinPartial
  have H := (cylinder_update_derivative s f hf x φ (φ x)).scomp_of_eq 0
    ((hasDerivAt_id 0).const_add (φ x))
    (show φ x = φ x + id 0 by simp only [id_eq, add_zero])
  rw [Function.update_eq_self, one_smul] at H
  exact H.deriv

/-- Smooth cylinders are differentiable along the singleton fibres. -/
public theorem fibre_derivative (F : Field → ℝ) (hF : IsSmoothCylinder F) (x : Site) :
    Measurable F ∧ Measurable (spinPartial F x) ∧
      ∀ η t, HasDerivAt (fun r => F (Function.update η x r))
        (spinPartial F x (Function.update η x t)) t := by
  obtain ⟨n, s, f, hf, _, rfl⟩ := hF
  let v : Fin n → ℝ := fun i => if s i = x then 1 else 0
  let P : Field → (Fin n → ℝ) := fun φ i => φ (s i)
  have hP : Continuous P := continuous_pi fun i => continuous_apply (s i)
  have hf' : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous (fun φ => fderiv ℝ f (P φ) v) :=
    ((hf.continuous_fderiv (by simp)).comp hP).clm_apply continuous_const
  refine ⟨(hf.continuous.comp hP).measurable, ?_, ?_⟩
  · exact (funext (spinPartial_cylinder_eq s f hf' x)).symm ▸ hc.measurable
  · intro η t
    rw [spinPartial_cylinder_eq s f hf']
    exact cylinder_update_derivative s f hf' x η t

/-- Pair a scalar test and its formal adjoint against a coordinate of the closed graph. -/
public theorem graph_adjoint {g mass h : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ]
    (hGibbs : IsGibbs g mass h μ) (x : Site)
    (hprob : ∀ η, IsProbabilityMeasure (specification g mass h {x} η))
    (hf : Measurable (singletonForce g mass h x))
    (G DG : Field → ℝ) (hG : Measurable G) (hDG : Measurable DG)
    (hdG : ∀ η t, HasDerivAt (fun r => G (Function.update η x r))
      (DG (Function.update η x t)) t)
    (hGlp : MemLp G 2 μ) (hDGlp : MemLp DG 2 μ)
    (hQlp : MemLp (fun φ => G φ * singletonForce g mass h x φ) 2 μ)
    (F : L2 μ) (V : VecL2 μ) (hFV : (F, V) ∈ gradGraph μ) :
    (∫ φ, (V φ : Site → ℝ) x * G φ ∂μ) =
      ∫ φ, F φ * (G φ * singletonForce g mass h x φ - DG φ) ∂μ := by
  let ev : Ell2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : Site => ℝ) 2 x
  let A : VecL2 μ →L[ℝ] L2 μ := ev.compLpL 2 μ
  let G₂ := hGlp.toLp G
  let Q : Field → ℝ := fun φ => G φ * singletonForce g mass h x φ - DG φ
  have hQ : MemLp Q 2 μ := hQlp.sub hDGlp
  let Q₂ := hQ.toLp Q
  let left : (L2 μ × VecL2 μ) →L[ℝ] ℝ :=
    (innerSL ℝ G₂).comp (A.comp (ContinuousLinearMap.snd ℝ _ _))
  let right : (L2 μ × VecL2 μ) →L[ℝ] ℝ :=
    (innerSL ℝ Q₂).comp (ContinuousLinearMap.fst ℝ _ _)
  have left_eq (p : L2 μ × VecL2 μ) :
      left p = ∫ φ, (p.2 φ : Site → ℝ) x * G φ ∂μ := by
    change ⟪G₂, A p.2⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hGlp.coeFn_toLp, ev.coeFn_compLpL p.2] with φ h1 h2
    rw [h1, h2, real_inner_comm, RCLike.inner_apply', RCLike.conj_to_real]
    rfl
  have right_eq (p : L2 μ × VecL2 μ) :
      right p = ∫ φ, p.1 φ * Q φ ∂μ := by
    change ⟪Q₂, p.1⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp] with φ h1
    rw [h1, real_inner_comm, RCLike.inner_apply', RCLike.conj_to_real]
  have core (p : L2 μ × VecL2 μ) (hp : p ∈ cylinderGraph μ) : left p = right p := by
    rcases hp with ⟨f, hfC, h₁, h₂⟩
    obtain ⟨hmf, hmd, hd⟩ := fibre_derivative f hfC x
    have hflp : MemLp f 2 μ := (Lp.memLp p.1).ae_eq h₁
    have hdlp : MemLp (spinPartial f x) 2 μ := (ev.comp_memLp p.2).ae_eq
      (h₂.mono fun _ hv => hv x)
    let T : Field → ℝ := fun φ => f φ * G φ
    let D : Field → ℝ := fun φ => spinPartial f x φ * G φ + f φ * DG φ
    let P : Field → ℝ := fun φ => f φ * (G φ * singletonForce g mass h x φ)
    have h1i := (hdlp.mul hGlp).integrable (by norm_num : (1 : ENNReal) ≤ 1)
    have h2i := (hflp.mul hDGlp).integrable (by norm_num : (1 : ENNReal) ≤ 1)
    have hPi := (hflp.mul hQlp).integrable (by norm_num : (1 : ENNReal) ≤ 1)
    have hi := singleton_integration_by_parts hGibbs x hprob T D P
      (hmf.mul hG) ((hmd.mul hG).add (hmf.mul hDG)) (hmf.mul (hG.mul hf))
      (fun η t => (hd η t).fun_mul (hdG η t))
      (fun φ => (mul_assoc (f φ) (G φ) (singletonForce g mass h x φ)).symm)
      ((hflp.mul hGlp).integrable (by norm_num : (1 : ENNReal) ≤ 1)) (h1i.add h2i) hPi
    change (∫ φ, spinPartial f x φ * G φ + f φ * DG φ ∂μ) = ∫ φ, P φ ∂μ at hi
    have hsplit : (∫ φ, spinPartial f x φ * G φ + f φ * DG φ ∂μ) =
        (∫ φ, spinPartial f x φ * G φ ∂μ) + ∫ φ, f φ * DG φ ∂μ := integral_add h1i h2i
    rw [hsplit] at hi
    rw [left_eq, right_eq]
    have hl : (∫ φ, (p.2 φ : Site → ℝ) x * G φ ∂μ) =
        ∫ φ, spinPartial f x φ * G φ ∂μ :=
      integral_congr_ae (h₂.mono fun _ hv => congrArg (· * _) (hv x))
    have hr : (∫ φ, p.1 φ * Q φ ∂μ) = (∫ φ, P φ - f φ * DG φ ∂μ) := by
      apply integral_congr_ae
      filter_upwards [h₁] with φ hφ
      rw [hφ]
      exact mul_sub _ _ _
    have hr' : (∫ φ, P φ - f φ * DG φ ∂μ) =
      (∫ φ, P φ ∂μ) - ∫ φ, f φ * DG φ ∂μ := integral_sub hPi h2i
    rw [hl, hr, hr']
    linarith only [hi]
  have hker : gradGraph μ ≤ LinearMap.ker (left - right).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · exact Submodule.span_le.mpr fun p hp => sub_eq_zero.mpr (core p hp)
    · exact (left - right).isClosed_ker
  have hh : left (F, V) - right (F, V) = 0 := hker hFV
  simpa only [left_eq, right_eq] using sub_eq_zero.mp hh

end Phi44.Proofs.Grad
