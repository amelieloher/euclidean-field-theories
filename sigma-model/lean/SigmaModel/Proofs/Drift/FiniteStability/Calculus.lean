module

public import SigmaModel.Statements.Drift.FiniteParts2
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # DriftFiniteStability, L2476–L2479. The two coefficients under dilation. -/

public section

open Filter Finset
open scoped Topology

namespace SigmaModel.DriftFiniteStabilityAux

private theorem mul_jets {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (fun t => f t * g t) 0 = deriv f 0 * g 0 + f 0 * deriv g 0 ∧
    iteratedDeriv 2 (fun t => f t * g t) 0 =
      iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 +
        f 0 * iteratedDeriv 2 g 0 := by
  constructor
  · exact (hf.differentiableAt (by decide)).hasDerivAt.mul
      (hg.differentiableAt (by decide)).hasDerivAt |>.deriv
  · rw [iteratedDeriv_fun_mul hf hg]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
    ring

private theorem add_jets {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (fun t => f t + g t) 0 = deriv f 0 + deriv g 0 ∧
    iteratedDeriv 2 (fun t => f t + g t) 0 =
      iteratedDeriv 2 f 0 + iteratedDeriv 2 g 0 := by
  exact ⟨deriv_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
    iteratedDeriv_fun_add hf hg⟩

private theorem id_jets :
    deriv (fun t : ℝ => t) 0 = 1 ∧ iteratedDeriv 2 (fun t : ℝ => t) 0 = 0 := by
  simp [iteratedDeriv_succ]

private theorem sq_jets :
    deriv (fun t : ℝ => t ^ 2) 0 = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => t ^ 2) 0 = 2 := by
  norm_num [deriv_pow, iteratedDeriv_pow, Nat.descFactorial]

private theorem coupling_jets (α ζ : ℝ) :
    deriv (driftCoupling α ζ) 0 = α ∧ iteratedDeriv 2 (driftCoupling α ζ) 0 = 2 * ζ := by
  change deriv (fun t : ℝ => 1 + α * t + ζ * t ^ 2) 0 = α ∧
    iteratedDeriv 2 (fun t : ℝ => 1 + α * t + ζ * t ^ 2) 0 = 2 * ζ
  constructor
  · have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul α)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul ζ)
    have he : (fun t : ℝ => 1 + α * t + ζ * t ^ 2) =
        ((fun _ : ℝ => 1) + (fun t => α * t)) + (fun t => ζ * t ^ 2) := rfl
    rw [he]
    simpa using h.deriv
  · rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    norm_num [id_jets, sq_jets]
    ring


private theorem substituted_jets (α ζ : ℝ) :
    let r := driftCoupling α ζ
    let u := fun t : ℝ => t / r t
    ContDiffAt ℝ 2 r 0 ∧ ContDiffAt ℝ 2 u 0 ∧
      u 0 = 0 ∧ deriv u 0 = 1 ∧ iteratedDeriv 2 u 0 = -2 * α := by
  intro r u
  have hr : ContDiffAt ℝ 2 r 0 := by
    change ContDiffAt ℝ 2 (fun t => 1 + α * t + ζ * t ^ 2) 0
    fun_prop
  have hr0 : r 0 = 1 := by simp [r, driftCoupling]
  have hu : ContDiffAt ℝ 2 u 0 := contDiffAt_id.div hr (by simp [hr0])
  have hu0 : u 0 = 0 := by simp [u]
  have he : (fun t => r t * u t) =ᶠ[𝓝 0] fun t => t := by
    filter_upwards [hr.continuousAt.eventually_ne (show r 0 ≠ 0 by simp [hr0])]
      with t ht
    dsimp [u]
    field_simp
  have h := mul_jets hr hu
  rw [he.deriv_eq, he.iteratedDeriv_eq] at h
  have hrj := coupling_jets α ζ
  change deriv r 0 = α ∧ iteratedDeriv 2 r 0 = 2 * ζ at hrj
  simp only [id_jets, hr0, hu0, hrj.1, hrj.2, mul_zero, one_mul, zero_add] at h
  exact ⟨hr, hu, hu0, h.1.symm, by rw [← h.1] at h; linarith [h.2]⟩

private theorem compose_jets {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (α ζ : ℝ) :
    let r := driftCoupling α ζ
    let u := fun t : ℝ => t / r t
    ContDiffAt ℝ 2 (f ∘ u) 0 ∧
      deriv (f ∘ u) 0 = deriv f 0 ∧
      iteratedDeriv 2 (f ∘ u) 0 = iteratedDeriv 2 f 0 - 2 * α * deriv f 0 := by
  intro r u
  obtain ⟨_, hu, h0, h1, h2⟩ := substituted_jets α ζ
  change ContDiffAt ℝ 2 u 0 at hu
  change u 0 = 0 at h0
  change deriv u 0 = 1 at h1
  change iteratedDeriv 2 u 0 = -2 * α at h2
  have hf' : ContDiffAt ℝ 2 f (u 0) := by rw [h0]; exact hf
  refine ⟨hf'.comp 0 hu, ?_, ?_⟩
  · rw [deriv_comp 0 (hf'.differentiableAt (by decide)) (hu.differentiableAt (by decide)),
      h0, h1, mul_one]
  · rw [iteratedDeriv_comp_two hf' hu, h0, h1, h2]
    ring

theorem scalar_action_jets {k f g : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (a b : ℝ) :
    let w := fun t => k t + t * f t + t ^ 2 * g t + (t * a + t ^ 2 * b)
    driftFiniteCoeff 1 w = deriv k 0 + f 0 + a ∧
      driftFiniteCoeff 2 w = iteratedDeriv 2 k 0 / 2 + deriv f 0 + g 0 + b := by
  intro w
  have htf := mul_jets (f := fun t => t) (g := f) (by fun_prop) hf
  have htg := mul_jets (f := fun t => t ^ 2) (g := g) (by fun_prop) hg
  have hta := mul_jets (f := fun t => t) (g := fun _ => a) (by fun_prop) (by fun_prop)
  have htb := mul_jets (f := fun t => t ^ 2) (g := fun _ => b) (by fun_prop) (by fun_prop)
  have h₁ := add_jets hk (show ContDiffAt ℝ 2 (fun t => t * f t) 0 by fun_prop)
  have h₂ := add_jets (show ContDiffAt ℝ 2 (fun t => k t + t * f t) 0 by fun_prop)
    (show ContDiffAt ℝ 2 (fun t => t ^ 2 * g t) 0 by fun_prop)
  have h₃ := add_jets (f := fun t => t * a) (g := fun t => t ^ 2 * b)
    (by fun_prop) (by fun_prop)
  have h₄ := add_jets
    (show ContDiffAt ℝ 2 (fun t => k t + t * f t + t ^ 2 * g t) 0 by fun_prop)
    (show ContDiffAt ℝ 2 (fun t => t * a + t ^ 2 * b) 0 by fun_prop)
  simp only [id_jets.1, id_jets.2, sq_jets.1, sq_jets.2, deriv_const,
    iteratedDeriv_const, ite_false, OfNat.ofNat_ne_zero,
    zero_mul, mul_zero, one_mul, zero_add, add_zero] at htf htg hta htb
  dsimp [w, driftFiniteCoeff]
  norm_num [iteratedDeriv_one]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2,
    htf.1, htf.2, htg.1, htg.2, hta.1, hta.2, htb.1, htb.2]

private theorem scaled_jets {k : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0) (α ζ : ℝ) :
    let r := driftCoupling α ζ
    let u := fun t : ℝ => t / r t
    let f := fun t => r t * k (u t)
    ContDiffAt ℝ 2 f 0 ∧ f 0 = k 0 ∧
      deriv f 0 = deriv k 0 + α * k 0 ∧
      iteratedDeriv 2 f 0 = iteratedDeriv 2 k 0 + 2 * ζ * k 0 := by
  intro r u f
  obtain ⟨hr, _, h0, _, _⟩ := substituted_jets α ζ
  obtain ⟨hc, h1, h2⟩ := compose_jets hk α ζ
  have hr0 : r 0 = 1 := by simp [r, driftCoupling]
  change ContDiffAt ℝ 2 r 0 at hr
  change u 0 = 0 at h0
  change ContDiffAt ℝ 2 (fun t => k (u t)) 0 at hc
  change deriv (fun t => k (u t)) 0 = deriv k 0 at h1
  change iteratedDeriv 2 (fun t => k (u t)) 0 = _ at h2
  have h := mul_jets hr hc
  have hrj := coupling_jets α ζ
  change deriv r 0 = α ∧ iteratedDeriv 2 r 0 = 2 * ζ at hrj
  rw [h0, hr0, hrj.1, hrj.2, h1, h2] at h
  exact ⟨hr.mul hc, by simp [f, hr0, h0], by dsimp [f]; linarith [h.1],
    by dsimp [f]; linarith [h.2]⟩

theorem dilation_jets {k f g : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (a b α ζ : ℝ) :
    let r := driftCoupling α ζ
    let u := fun t : ℝ => t / r t
    let w := fun t => k t + t * f t + t ^ 2 * g t + (t * a + t ^ 2 * b)
    let v := fun t => r t * (k (u t) + t * f (u t) + t ^ 2 * g (u t)) +
      (t * a + t ^ 2 * b)
    driftFiniteCoeff 1 v = driftFiniteCoeff 1 w + α * k 0 ∧
      driftFiniteCoeff 2 v = driftFiniteCoeff 2 w + ζ * k 0 + α * f 0 := by
  intro r u w v
  obtain ⟨hk', _, hk1, hk2⟩ := scaled_jets hk α ζ
  obtain ⟨hf', hf0, hf1, _⟩ := scaled_jets hf α ζ
  obtain ⟨hg', hg0, _, _⟩ := scaled_jets hg α ζ
  let k' := fun t => r t * k (u t)
  let f' := fun t => r t * f (u t)
  let g' := fun t => r t * g (u t)
  have hv : v = fun t => k' t + t * f' t + t ^ 2 * g' t + (t * a + t ^ 2 * b) := by
    funext t
    dsimp [v, k', f', g']
    ring
  have hw := scalar_action_jets hk hf hg a b
  rw [hv]
  have hd := scalar_action_jets (k := k') (f := f') (g := g') hk' hf' hg' a b
  change f' 0 = f 0 at hf0
  change g' 0 = g 0 at hg0
  change deriv k' 0 = _ at hk1
  change deriv f' 0 = _ at hf1
  change iteratedDeriv 2 k' 0 = _ at hk2
  dsimp only at hd
  rw [hf0, hg0, hk1, hf1, hk2] at hd
  change driftFiniteCoeff 1 w = _ ∧ driftFiniteCoeff 2 w = _ at hw
  constructor <;> linarith [hd.1, hd.2, hw.1, hw.2]

end SigmaModel.DriftFiniteStabilityAux


