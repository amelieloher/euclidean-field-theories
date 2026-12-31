module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Averages over a random flow which preserves a law with moments

`RandomFlow μ m S` collects what is used of the flow `S t u w` of a diffusion: `S t` is continuous in the initial value `u` and
the path `w` of the noise, of class `C¹` in `u`, Lipschitz in `u` with a constant that depends only on a bound for `t` (the
one-sided bound for the drift), and it preserves the law `μ`. From this and the moments of `μ`:
* `RandomFlow.moment`: `S t u w` has moments of all orders, which grow polynomially in `u`, uniformly for `t ≤ T`. The moments at
  one initial value follow from those of the law `μ` and the Lipschitz bound; no estimate of the noise is used.
* `RandomFlow.hasFDerivAt`, `RandomFlow.isPolyC1`: the average `P_t f(u) = ∫ f(S t u w) dm(w)` of a function of class `C¹` that
  grows, with its gradient, at most polynomially is of the same class, and its derivative is the average of the derivative.
* `RandomFlow.integral_sq_fderiv_le`: `∫ |∂P_t f|² dμ ≤ L² ∫ |∂f|² dμ`.

Background for paper `paper/phi44eps.tex`, lines 5747, 6512, 6592, 8136.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs.DiffusionGradient

variable {X : Type*} [Fintype X]

/-! ### Polynomial growth -/

theorem one_le_rho (u : X → ℝ) : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)

theorem rho_pos (u : X → ℝ) : 0 < 1 + ‖u‖ := one_pos.trans_le (one_le_rho u)

theorem exists_growth {E : Type*} [NormedAddCommGroup E] {F : (X → ℝ) → E} (hF : HasPolyGrowth F) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ φ, ‖F φ‖ ≤ C * (1 + ‖φ‖) ^ p := by
  obtain ⟨C, p, h⟩ := hF
  refine ⟨C, p, ?_, h⟩
  have h0 := (norm_nonneg _).trans (h 0)
  simpa using h0

theorem growth_mono {E F : Type*} [Norm E] [NormedAddCommGroup F] {f : (X → ℝ) → E} {g : (X → ℝ) → F}
    (hg : HasPolyGrowth g) (C : ℝ) (h : ∀ φ, ‖f φ‖ ≤ C * ‖g φ‖) : HasPolyGrowth f := by
  obtain ⟨D, p, hD, hp⟩ := exists_growth hg
  refine ⟨|C| * D, p, fun φ => (h φ).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) (hp φ) (norm_nonneg _) (abs_nonneg _)

theorem growth_add {f g : (X → ℝ) → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth fun φ => |f φ| + |g φ| := by
  obtain ⟨C, p, hC, hp⟩ := exists_growth hf
  obtain ⟨D, q, hD, hq⟩ := exists_growth hg
  refine ⟨C + D, p + q, fun φ => ?_⟩
  have h1 := one_le_rho φ
  have e1 : (1 + ‖φ‖) ^ p ≤ (1 + ‖φ‖) ^ (p + q) := pow_le_pow_right₀ h1 (Nat.le_add_right p q)
  have e2 : (1 + ‖φ‖) ^ q ≤ (1 + ‖φ‖) ^ (p + q) := pow_le_pow_right₀ h1 (Nat.le_add_left q p)
  rw [Real.norm_of_nonneg (by positivity), add_mul]
  exact add_le_add ((hp φ).trans (mul_le_mul_of_nonneg_left e1 hC)) ((hq φ).trans (mul_le_mul_of_nonneg_left e2 hD))

theorem growth_mul {f g : (X → ℝ) → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth fun φ => f φ * g φ := by
  obtain ⟨C, p, hC, hp⟩ := exists_growth hf
  obtain ⟨D, q, hD, hq⟩ := exists_growth hg
  refine ⟨C * D, p + q, fun φ => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hp φ) (hq φ) (norm_nonneg _) (mul_nonneg hC (pow_nonneg (rho_pos φ).le _))

theorem growth_norm {E : Type*} [NormedAddCommGroup E] {f : (X → ℝ) → E} (hf : HasPolyGrowth f) :
    HasPolyGrowth fun φ => ‖f φ‖ := growth_mono hf 1 fun φ => by rw [norm_norm, one_mul]

/-- A function of polynomial growth is integrable for a law with moments of all orders. -/
theorem integrable_of_growth {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {E : Type*} [NormedAddCommGroup E] {F : (X → ℝ) → E} (hF : HasPolyGrowth F) (hm : AEStronglyMeasurable F μ) : Integrable F μ := by
  obtain ⟨C, p, h⟩ := hF
  exact ((hμ p).const_mul C).mono' hm (ae_of_all _ h)

theorem integrable_rho_pow {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => ‖φ‖ ^ p) μ) (p : ℕ) :
    Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ := by
  have h : Integrable (fun φ : X → ℝ => (2 : ℝ) ^ (p - 1) * (1 ^ p + ‖φ‖ ^ p)) μ := ((integrable_const _).add (hμ p)).const_mul _
  refine h.mono' (by fun_prop) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (rho_pos φ).le _)]
  exact add_pow_le zero_le_one (norm_nonneg φ) p

section Gradient

variable [DecidableEq X]

theorem fderiv_apply_eq_sum (f : (X → ℝ) → ℝ) (φ v : X → ℝ) : fderiv ℝ f φ v = ∑ x, spinGradient f φ x * v x := by
  have hv : (∑ x : X, v x • Pi.single x (1 : ℝ)) = v := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, spinGradient]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem norm_fderiv_le (f : (X → ℝ) → ℝ) (φ : X → ℝ) : ‖fderiv ℝ f φ‖ ≤ (Fintype.card X : ℝ) * ‖spinGradient f φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_apply_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x, ‖spinGradient f φ x * v x‖ ≤ ∑ _x : X, ‖spinGradient f φ‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm _ x) (norm_le_pi_norm v x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem norm_spinGradient_le (f : (X → ℝ) → ℝ) (φ : X → ℝ) : ‖spinGradient f φ‖ ≤ ‖fderiv ℝ f φ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
  have h := (fderiv ℝ f φ).le_opNorm (Pi.single x 1)
  rwa [Pi.norm_single, norm_one, mul_one] at h

theorem growth_fderiv {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) : HasPolyGrowth (fderiv ℝ f) :=
  growth_mono hf.growth_gradient _ (norm_fderiv_le f)

theorem isPolyC1_of_fderiv {f : (X → ℝ) → ℝ} (hc : ContDiff ℝ 1 f) (h0 : HasPolyGrowth f) (h1 : HasPolyGrowth (fderiv ℝ f)) :
    IsPolyC1 f := ⟨hc, h0, growth_mono h1 1 fun φ => by rw [one_mul]; exact norm_spinGradient_le f φ⟩

theorem isPolyC1_sub {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) : IsPolyC1 fun φ => f φ - g φ := by
  refine isPolyC1_of_fderiv (hf.contDiff.sub hg.contDiff) ?_ ?_
  · refine growth_mono (growth_add hf.growth hg.growth) 1 fun φ => ?_
    rw [one_mul, Real.norm_of_nonneg (add_nonneg (abs_nonneg (f φ)) (abs_nonneg (g φ)))]
    exact abs_sub _ _
  · refine growth_mono (growth_add (growth_norm (growth_fderiv hf)) (growth_norm (growth_fderiv hg))) 1 fun φ => ?_
    rw [fderiv_fun_sub (hf.contDiff.differentiable one_ne_zero φ) (hg.contDiff.differentiable one_ne_zero φ), one_mul,
      Real.norm_of_nonneg (by positivity), abs_norm, abs_norm]
    exact norm_sub_le _ _

end Gradient

/-! ### The flow -/

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]

/-- What is used of the flow of a diffusion with the invariant law `μ`; `m` is the law of the noise. -/
structure RandomFlow (μ : Measure (X → ℝ)) (m : Measure W) (S : ℝ≥0 → (X → ℝ) → W → X → ℝ) : Prop where
  continuous : ∀ t, Continuous fun p : (X → ℝ) × W => S t p.1 p.2
  contDiff : ∀ t w, ContDiff ℝ 1 fun u => S t u w
  lipschitz : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ u v w, ‖S t u w - S t v w‖ ≤ L * ‖u - v‖
  invariant : ∀ t, (μ.prod m).map (fun p => S t p.1 p.2) = μ

/-- The average `P_t f(u) = ∫ f(S t u w) dm(w)`. -/
@[expose] noncomputable def average (m : Measure W) (S : ℝ≥0 → (X → ℝ) → W → X → ℝ) (t : ℝ≥0) (f : (X → ℝ) → ℝ) (u : X → ℝ) : ℝ :=
  ∫ w, f (S t u w) ∂m

variable [BorelSpace W] [SecondCountableTopology W] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {m : Measure W} [IsProbabilityMeasure m]
  {S : ℝ≥0 → (X → ℝ) → W → X → ℝ}

namespace RandomFlow

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure m] in
theorem measurable (hS : RandomFlow μ m S) (t : ℝ≥0) : Measurable fun p : (X → ℝ) × W => S t p.1 p.2 := (hS.continuous t).measurable

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure m] [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] in
private theorem rho_flow_le {t : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v w, ‖S t u w - S t v w‖ ≤ L * ‖u - v‖) (u v : X → ℝ) (w : W) :
    1 + ‖S t u w‖ ≤ (1 + L) * (1 + ‖u‖) * ((1 + ‖S t v w‖) * (1 + ‖v‖)) := by
  have h1 : ‖S t u w‖ ≤ ‖S t v w‖ + L * (‖u‖ + ‖v‖) := by
    have h := norm_add_le (S t v w) (S t u w - S t v w)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add_right ((hLip u v w).trans (mul_le_mul_of_nonneg_left (norm_sub_le u v) hL)) _)
  have ha := norm_nonneg (S t v w)
  have hb := norm_nonneg u
  have hc := norm_nonneg v
  have e : (1 + L) * (1 + ‖u‖) * ((1 + ‖S t v w‖) * (1 + ‖v‖)) - (1 + (‖S t v w‖ + L * (‖u‖ + ‖v‖))) =
      L * (1 + ‖S t v w‖) + L * ‖u‖ * ‖S t v w‖ + L * ‖v‖ * ‖S t v w‖ + (1 + L) * (‖u‖ * ‖v‖) * (1 + ‖S t v w‖) +
        (‖u‖ + ‖v‖) * (1 + ‖S t v w‖) := by ring
  have h2 : 0 ≤ (1 + L) * (1 + ‖u‖) * ((1 + ‖S t v w‖) * (1 + ‖v‖)) - (1 + (‖S t v w‖ + L * (‖u‖ + ‖v‖))) := by
    rw [e]; positivity
  linarith only [h1, h2]

/-- Moments of the solution, uniformly for bounded times. -/
theorem moment (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ) (p : ℕ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ u, Integrable (fun w => (1 + ‖S t u w‖) ^ p) m ∧ ∫ w, (1 + ‖S t u w‖) ^ p ∂m ≤ C * (1 + ‖u‖) ^ p := by
  obtain ⟨L, hL, hLip⟩ := hS.lipschitz T
  let M := ∫ φ : X → ℝ, (1 + ‖φ‖) ^ (2 * p) ∂μ
  refine ⟨(1 + L) ^ p * (M + M), mul_nonneg (by positivity) (add_nonneg ?_ ?_), fun t ht u => ?_⟩
  · exact integral_nonneg fun φ => pow_nonneg (rho_pos φ).le _
  · exact integral_nonneg fun φ => pow_nonneg (rho_pos φ).le _
  let G : (X → ℝ) × W → ℝ := fun z => (1 + ‖S t z.1 z.2‖) ^ (2 * p) + (1 + ‖z.1‖) ^ (2 * p)
  have hm := hS.measurable t
  have hinv := hS.invariant t
  have hi1 : Integrable (fun z : (X → ℝ) × W => (1 + ‖S t z.1 z.2‖) ^ (2 * p)) (μ.prod m) := by
    have h := hμ (2 * p)
    rw [← hinv] at h
    exact h.comp_measurable hm
  have hi2 : Integrable (fun z : (X → ℝ) × W => (1 + ‖z.1‖) ^ (2 * p)) (μ.prod m) := (hμ (2 * p)).comp_fst m
  have hG : ∫ z, G z ∂(μ.prod m) = M + M := by
    rw [integral_add hi1 hi2]
    congr 1
    · have h := integral_map (μ := μ.prod m) hm.aemeasurable (f := fun φ : X → ℝ => (1 + ‖φ‖) ^ (2 * p)) (by fun_prop)
      rw [hinv] at h
      exact h.symm
    · exact (integral_fun_fst (μ := μ) (ν := m) fun φ : X → ℝ => (1 + ‖φ‖) ^ (2 * p)).trans (by simp [M])
  have hle (z : (X → ℝ) × W) : (1 + ‖S t u z.2‖) ^ p ≤ (1 + L) ^ p * (1 + ‖u‖) ^ p * G z := by
    refine (pow_le_pow_left₀ (rho_pos _).le (rho_flow_le hL (hLip t ht) u z.1 z.2) p).trans ?_
    rw [mul_pow, mul_pow (1 + L)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := two_mul_le_add_sq ((1 + ‖S t z.1 z.2‖) ^ p) ((1 + ‖z.1‖) ^ p)
    have h0 : 0 ≤ (1 + ‖S t z.1 z.2‖) ^ p * (1 + ‖z.1‖) ^ p := by positivity
    rw [mul_pow]
    simp only [G, mul_comm 2 p, pow_mul]
    linarith only [h, h0]
  have hc : Continuous fun w => (1 + ‖S t u w‖) ^ p :=
    (continuous_const.add ((hS.continuous t).comp (continuous_const.prodMk continuous_id)).norm).pow p
  have hprod : Integrable (fun z : (X → ℝ) × W => (1 + ‖S t u z.2‖) ^ p) (μ.prod m) :=
    ((hi1.add hi2).const_mul ((1 + L) ^ p * (1 + ‖u‖) ^ p)).mono' (hc.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (pow_nonneg (rho_pos _).le _)]
        exact hle z)
  have hsnd := (measurePreserving_snd (μ := μ) (ν := m))
  refine ⟨(hsnd.integrable_comp hc.aestronglyMeasurable).1 hprod, ?_⟩
  have he : ∫ z : (X → ℝ) × W, (1 + ‖S t u z.2‖) ^ p ∂(μ.prod m) = ∫ w, (1 + ‖S t u w‖) ^ p ∂m :=
    (integral_fun_snd (μ := μ) (ν := m) fun w => (1 + ‖S t u w‖) ^ p).trans (by simp)
  rw [← he]
  refine (integral_mono hprod ((hi1.add hi2).const_mul _) hle).trans_eq ?_
  rw [integral_const_mul]
  change _ * ∫ z, G z ∂(μ.prod m) = _
  rw [hG]
  ring

/-- Averages of functions of polynomial growth, uniformly for bounded times. -/
theorem integrable_comp (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {E : Type*} [NormedAddCommGroup E] {F : (X → ℝ) → E} (hF : HasPolyGrowth F) (hFc : Continuous F) (t : ℝ≥0) (u : X → ℝ) :
    Integrable (fun w => F (S t u w)) m := by
  obtain ⟨C, p, h⟩ := hF
  obtain ⟨D, _, hD⟩ := hS.moment hμ p t
  exact ((hD t le_rfl u).1.const_mul C).mono' (hFc.comp ((hS.continuous t).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun w => h _)

theorem growth_average (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {E : Type*} [NormedAddCommGroup E] {F : (X → ℝ) → E} (hF : HasPolyGrowth F) (hFc : Continuous F) (t : ℝ≥0) :
    HasPolyGrowth fun u => ∫ w, ‖F (S t u w)‖ ∂m := by
  obtain ⟨C, p, hC, h⟩ := exists_growth hF
  obtain ⟨D, _, hD⟩ := hS.moment hμ p t
  refine ⟨C * D, p, fun u => ?_⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), mul_assoc]
  refine (integral_mono (hS.integrable_comp hμ hF hFc t u).norm ((hD t le_rfl u).1.const_mul C) fun w => h _).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hD t le_rfl u).2 hC

/-- The law `μ` is invariant, for functions of polynomial growth. -/
theorem integral_average (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) (hFc : Continuous F) (t : ℝ≥0) :
    Integrable (fun u => ∫ w, F (S t u w) ∂m) μ ∧ ∫ u, ∫ w, F (S t u w) ∂m ∂μ = ∫ u, F u ∂μ := by
  have hm := hS.measurable t
  have hi : Integrable (fun z : (X → ℝ) × W => F (S t z.1 z.2)) (μ.prod m) := by
    have h := integrable_of_growth hμ hF hFc.aestronglyMeasurable
    rw [← hS.invariant t] at h
    exact h.comp_measurable hm
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi]
  have h := integral_map (μ := μ.prod m) hm.aemeasurable (f := F) hFc.aestronglyMeasurable
  rw [hS.invariant t] at h
  exact h.symm

omit [IsProbabilityMeasure μ] [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] [IsProbabilityMeasure m] in
private theorem norm_fderiv_flow_le {t : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v w, ‖S t u w - S t v w‖ ≤ L * ‖u - v‖) (u : X → ℝ) (w : W) :
    ‖fderiv ℝ (fun v => S t v w) u‖ ≤ L := by
  have h : LipschitzWith ⟨L, hL⟩ fun v => S t v w := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip a b w
  exact norm_fderiv_le_of_lipschitz ℝ h

/-- The derivative of the integrand of `P_t f`. -/
@[expose] noncomputable def integrand (S : ℝ≥0 → (X → ℝ) → W → X → ℝ) (t : ℝ≥0) (f : (X → ℝ) → ℝ) (u : X → ℝ) (w : W) : (X → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ f (S t u w)).comp (fderiv ℝ (fun v => S t v w) u)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure m] [SecondCountableTopology W] in
private theorem measurable_integrand (hS : RandomFlow μ m S) {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ≥0) (u : X → ℝ) :
    Measurable (integrand S t f u) := by
  have h1 : Continuous (Function.uncurry fun (w : W) (v : X → ℝ) => S t v w) := (hS.continuous t).comp continuous_swap
  have h2 : Measurable fun w => fderiv ℝ (fun v => S t v w) u := (measurable_fderiv_with_param ℝ h1).comp (measurable_prodMk_right (y := u))
  have h3 : Measurable fun w => fderiv ℝ f (S t u w) :=
    ((hf.continuous_fderiv one_ne_zero).comp ((hS.continuous t).comp (continuous_const.prodMk continuous_id))).measurable
  exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := X → ℝ) (F := X → ℝ) (G := ℝ)).continuous.measurable.comp (h3.prodMk h2)

variable [DecidableEq X]

/-- `P_t f` is differentiable, and the derivative is the average of the derivative; it is continuous. -/
theorem hasFDerivAt (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) (u : X → ℝ) :
    Integrable (integrand S t f u) m ∧ HasFDerivAt (average m S t f) (∫ w, integrand S t f u w ∂m) u ∧
      ContinuousAt (fun u => ∫ w, integrand S t f u w ∂m) u := by
  obtain ⟨L, hL, hLip⟩ := hS.lipschitz t
  have hLip := hLip t le_rfl
  obtain ⟨C, p, hC, hp⟩ := exists_growth (growth_fderiv hf)
  let bound : W → ℝ := fun w => C * (1 + L) ^ p * L * (1 + ‖S t u w‖) ^ p
  obtain ⟨D, _, hD⟩ := hS.moment hμ p t
  have hbi : Integrable bound m := (hD t le_rfl u).1.const_mul _
  have hb : ∀ w, ∀ v ∈ Metric.ball u 1, ‖integrand S t f v w‖ ≤ bound w := by
    intro w v hv
    have h1 : 1 + ‖S t v w‖ ≤ (1 + L) * (1 + ‖S t u w‖) := by
      have h2 := norm_add_le (S t u w) (S t v w - S t u w)
      rw [add_sub_cancel] at h2
      have h3 : L * ‖v - u‖ ≤ L * 1 := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hv).le) hL
      have h4 := mul_nonneg hL (norm_nonneg (S t u w))
      linarith only [h2, h3, h4, hLip v u w]
    calc ‖integrand S t f v w‖ ≤ ‖fderiv ℝ f (S t v w)‖ * ‖fderiv ℝ (fun v => S t v w) v‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * ((1 + L) * (1 + ‖S t u w‖)) ^ p) * L :=
          mul_le_mul ((hp _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_pos _).le h1 p) hC)) (norm_fderiv_flow_le hL hLip v w)
            (norm_nonneg _) (by positivity)
      _ = bound w := by simp only [bound, mul_pow]; ring
  have hmeas (v : X → ℝ) := (hS.measurable_integrand hf.contDiff t v).aestronglyMeasurable (μ := m)
  have hball : Metric.ball u 1 ∈ 𝓝 u := Metric.ball_mem_nhds u one_pos
  refine ⟨hbi.mono' (hmeas u) (ae_of_all _ fun w => hb w u (Metric.mem_ball_self one_pos)), ?_, ?_⟩
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun v w => f (S t v w)) (F' := integrand S t f) (bound := bound) hball
      (Eventually.of_forall fun v => (hS.integrable_comp hμ hf.growth hf.contDiff.continuous t v).aestronglyMeasurable)
      (hS.integrable_comp hμ hf.growth hf.contDiff.continuous t u) (hmeas u) (ae_of_all _ hb) hbi (ae_of_all _ fun w v _ => ?_)
    exact (hf.contDiff.differentiable one_ne_zero (S t v w)).hasFDerivAt.comp v ((hS.contDiff t w).differentiable one_ne_zero v).hasFDerivAt
  · refine continuousAt_of_dominated (Eventually.of_forall hmeas) (eventually_of_mem hball fun v hv => ae_of_all _ fun w => hb w v hv) hbi
      (ae_of_all _ fun w => ?_)
    have h1 : Continuous fun v => fderiv ℝ f (S t v w) :=
      (hf.contDiff.continuous_fderiv one_ne_zero).comp (hS.contDiff t w).continuous
    exact (h1.clm_comp ((hS.contDiff t w).continuous_fderiv one_ne_zero)).continuousAt

theorem fderiv_average (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) (u : X → ℝ) : fderiv ℝ (average m S t f) u = ∫ w, integrand S t f u w ∂m :=
  (hS.hasFDerivAt hμ hf t u).2.1.fderiv

/-- `|∂P_t f| ≤ L P_t |∂f|`. -/
theorem norm_fderiv_average_le (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {t : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v w, ‖S t u w - S t v w‖ ≤ L * ‖u - v‖) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (u : X → ℝ) :
    ‖fderiv ℝ (average m S t f) u‖ ≤ L * ∫ w, ‖fderiv ℝ f (S t u w)‖ ∂m := by
  rw [hS.fderiv_average hμ hf, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hS.hasFDerivAt hμ hf t u).1.norm
    ((hS.integrable_comp hμ (growth_fderiv hf) (hf.contDiff.continuous_fderiv one_ne_zero) t u).norm.const_mul L) fun w => ?_)
  rw [mul_comm L]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (norm_fderiv_flow_le hL hLip u w) (norm_nonneg _))

/-- `P_t f` is of class `C¹` and grows, with its gradient, at most polynomially. -/
theorem isPolyC1 (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) : IsPolyC1 (average m S t f) := by
  obtain ⟨L, hL, hLip⟩ := hS.lipschitz t
  have hd := fun u => hS.hasFDerivAt hμ hf t u
  refine isPolyC1_of_fderiv ?_ ?_ ?_
  · refine contDiff_one_iff_fderiv.2 ⟨fun u => (hd u).2.1.differentiableAt, ?_⟩
    rw [funext fun u => hS.fderiv_average hμ hf t u]
    exact continuous_iff_continuousAt.2 fun u => (hd u).2.2
  · refine growth_mono (hS.growth_average hμ hf.growth hf.contDiff.continuous t) 1 fun u => ?_
    rw [one_mul]
    exact (norm_integral_le_integral_norm _).trans (le_abs_self _)
  · refine growth_mono (hS.growth_average hμ (growth_fderiv hf) (hf.contDiff.continuous_fderiv one_ne_zero) t) L fun u => ?_
    exact (hS.norm_fderiv_average_le hμ hL (hLip t le_rfl) hf u).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hL)

omit [TopologicalSpace W] [BorelSpace W] [SecondCountableTopology W] [Fintype X] [DecidableEq X] [IsProbabilityMeasure μ] in
private theorem sq_integral_le {g : W → ℝ} (hg : Integrable g m) (hg2 : Integrable (fun w => g w ^ 2) m) : (∫ w, g w ∂m) ^ 2 ≤ ∫ w, g w ^ 2 ∂m := by
  let c := ∫ w, g w ∂m
  have h0 : 0 ≤ ∫ w, (g w - c) ^ 2 ∂m := integral_nonneg fun w => sq_nonneg _
  have h1 : ∫ w, (g w - c) ^ 2 ∂m = (∫ w, g w ^ 2 ∂m) - 2 * c * c + c ^ 2 := by
    have e : (fun w => (g w - c) ^ 2) = fun w => g w ^ 2 - 2 * c * g w + c ^ 2 := by funext w; ring
    have h2 : Integrable (fun w => g w ^ 2 - 2 * c * g w) m := hg2.sub (hg.const_mul _)
    rw [e, integral_add h2 (integrable_const _), integral_sub hg2 (hg.const_mul _), integral_const_mul]
    simp [c]
  rw [h1] at h0
  change c ^ 2 ≤ _
  linarith only [h0, sq c]

/-- The gradient of `P_t f` in `L²`. -/
theorem integral_sq_fderiv_le (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {t : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v w, ‖S t u w - S t v w‖ ≤ L * ‖u - v‖) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) :
    ∫ u, ‖fderiv ℝ (average m S t f) u‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ u, ‖fderiv ℝ f u‖ ^ 2 ∂μ := by
  have hG := growth_norm (growth_fderiv hf)
  have hc := (hf.contDiff.continuous_fderiv one_ne_zero).norm
  have hG2 : HasPolyGrowth fun φ => ‖fderiv ℝ f φ‖ ^ 2 := by simpa only [sq] using growth_mul hG hG
  have hP := hS.isPolyC1 hμ hf t
  have hP2 : HasPolyGrowth fun φ => ‖fderiv ℝ (average m S t f) φ‖ ^ 2 := by
    simpa only [sq] using growth_mul (growth_norm (growth_fderiv hP)) (growth_norm (growth_fderiv hP))
  obtain ⟨h1, h2⟩ := hS.integral_average hμ hG2 (hc.pow 2) t
  rw [← h2, ← integral_const_mul]
  refine integral_mono (integrable_of_growth hμ hP2 ((hP.contDiff.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
    (h1.const_mul _) fun u => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (hS.norm_fderiv_average_le hμ hL hLip hf u) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_integral_le (hS.integrable_comp hμ hG hc t u) (hS.integrable_comp hμ hG2 (hc.pow 2) t u)) (sq_nonneg L)

end RandomFlow

end Phi44Eps.Proofs.DiffusionGradient
