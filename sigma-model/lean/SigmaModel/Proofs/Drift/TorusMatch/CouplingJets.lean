module

public import SigmaModel.Statements.Drift.FormalJets
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The three time coefficients under the coupling change, L2243 and L2308
-/

public section

namespace SigmaModel.DriftTorusMatch

open Filter
open scoped Topology

private theorem coupling_smooth (α ζ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (driftCoupling α ζ) := by
  unfold driftCoupling
  fun_prop

theorem coupling_jet_zero (α ζ : ℝ) (f : ℝ → ℝ) :
    iteratedDeriv 0 (fun t => driftCoupling α ζ t * f (t/driftCoupling α ζ t)) 0 =
      iteratedDeriv 0 f 0 := by
  simp [driftCoupling,iteratedDeriv_zero]

private theorem coupling_deriv (α ζ : ℝ) :
    deriv (driftCoupling α ζ) 0 = α := by
  unfold driftCoupling
  have h₁ : HasDerivAt (fun t : ℝ => α*t) α 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul α
  have h₂ : HasDerivAt (fun t : ℝ => ζ*t^2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).const_mul ζ
  change deriv (((fun _ : ℝ => (1:ℝ)) + fun t => α*t) + fun t => ζ*t^2) 0 = _
  simpa only [zero_add,add_zero] using (((hasDerivAt_const (0:ℝ) (1:ℝ)).add h₁).add h₂).deriv

private theorem coupling_second (α ζ : ℝ) :
    iteratedDeriv 2 (driftCoupling α ζ) 0 = 2*ζ := by
  unfold driftCoupling
  simp_rw [add_assoc]
  rw [iteratedDeriv_const_add (by decide : 0 < (2:ℕ))]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  change iteratedDeriv 2 (fun t : ℝ => α*id t) 0 +
    iteratedDeriv 2 (fun t : ℝ => ζ*t^2) 0 = _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_id]
  norm_num [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
  ring

private theorem coupling_inverse_jets (α ζ : ℝ) :
    let f (t : ℝ) := t/driftCoupling α ζ t
    ContDiffAt ℝ 2 f 0 ∧ deriv f 0 = 1 ∧ iteratedDeriv 2 f 0 = -2*α := by
  let r := driftCoupling α ζ
  let f (t : ℝ) := t/r t
  have hr : ContDiffAt ℝ 2 r 0 := (coupling_smooth α ζ).contDiffAt.of_le (by norm_num)
  have hr₀ : r 0 = 1 := by simp [r,driftCoupling]
  have hf : ContDiffAt ℝ 2 f 0 := contDiffAt_id.div hr (by rw [hr₀]; norm_num)
  have hd : deriv f 0 = 1 := by
    have hd := ((hasDerivAt_id (0:ℝ)).div (hr.differentiableAt (by norm_num)).hasDerivAt
      (by rw [hr₀]; norm_num)).deriv
    change deriv (id / r) 0 = _
    simpa [hr₀] using hd
  have he : (fun t : ℝ => r t * f t) =ᶠ[𝓝 0] id := by
    have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r t :=
      continuousAt_const.eventually_lt hr.continuousAt (by rw [hr₀]; norm_num)
    filter_upwards [hp] with t ht
    change r t * (t/r t) = t
    field_simp [ht.ne']
  have h := (he.iteratedDeriv 2).eq_of_nhds
  rw [iteratedDeriv_fun_mul hr hf] at h
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,hr₀,hd,f,
    coupling_deriv, r] at h
  refine ⟨hf,hd,?_⟩
  rw [iteratedDeriv_id] at h
  norm_num at h
  linarith

theorem coupling_jet_one (α ζ : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 1 (fun t => driftCoupling α ζ t * f (t/driftCoupling α ζ t)) 0 =
      α*f 0+iteratedDeriv 1 f 0 := by
  obtain ⟨hc,hd,_⟩ := coupling_inverse_jets α ζ
  let r := driftCoupling α ζ
  let c (t : ℝ) := t/r t
  have hc₀ : c 0 = 0 := by simp [c]
  have hf' : DifferentiableAt ℝ f (c 0) := by
    rw [hc₀]; exact hf.differentiableAt (by norm_num)
  have hr : DifferentiableAt ℝ r 0 := (coupling_smooth α ζ).differentiable (by simp) 0
  rw [iteratedDeriv_one,iteratedDeriv_one]
  change deriv (fun t => r t * (f ∘ c) t) 0 = _
  rw [deriv_fun_mul hr (hf'.comp 0 (hc.differentiableAt (by norm_num))),
    deriv_comp 0 hf' (hc.differentiableAt (by norm_num))]
  have hd' : deriv c 0 = 1 := hd
  change deriv r 0 * f (c 0) + r 0 * (deriv f (c 0)*deriv c 0) = _
  rw [hc₀,hd']
  simp [r,coupling_deriv,driftCoupling]

theorem coupling_jet_two (α ζ : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun t => driftCoupling α ζ t * f (t/driftCoupling α ζ t)) 0 =
      2*ζ*f 0+iteratedDeriv 2 f 0 := by
  obtain ⟨hc,hd,hdd⟩ := coupling_inverse_jets α ζ
  let r := driftCoupling α ζ
  let c (t : ℝ) := t/r t
  have hc₀ : c 0 = 0 := by simp [c]
  have hf' : ContDiffAt ℝ 2 f (c 0) := by rwa [hc₀]
  have hr : ContDiffAt ℝ 2 r 0 := (coupling_smooth α ζ).contDiffAt.of_le (by norm_num)
  have hcomp := hf'.comp 0 hc
  have hder : deriv (f ∘ c) 0 = deriv f 0 := by
    rw [deriv_comp 0 (hf'.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num))]
    rw [hc₀,hd,mul_one]
  have h2 : iteratedDeriv 2 (f ∘ c) 0 = iteratedDeriv 2 f 0 - 2*α*deriv f 0 := by
    rw [iteratedDeriv_comp_two hf' hc,hc₀,hd,hdd]
    ring
  change iteratedDeriv 2 (fun t => r t*(f ∘ c) t) 0 = _
  rw [iteratedDeriv_fun_mul hr hcomp]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,hder,h2,
    r,coupling_deriv,coupling_second,driftCoupling,hc₀]
  ring

end SigmaModel.DriftTorusMatch

