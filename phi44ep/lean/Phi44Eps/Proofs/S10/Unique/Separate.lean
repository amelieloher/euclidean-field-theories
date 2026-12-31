module

public import Phi44Eps.Proofs.S10.Calculus.Localize
public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Phi44Eps.Proofs.S10.Unique.Riemann

/-!
# Measures on configurations are determined by the forms `∫∫ ∏ q_i(a + z_i) da dμ(z)`

Paper `paper/phi44eps.tex`, line 3536: the forms (e.fix.cumulants) for `q_i ∈ C_c(ℝ³)` determine the limits. The paper refers to the density of sums of products; the integral over the translation `a` is
removed here by an approximation of a point mass in `q₁`. Let `ν` be a finite measure on `(ℝ³)^m`, carried by the configurations with the first point at the
origin. For bounded continuous `f₁, …, f_m` take `q₁ = ρ_n f₁`, where `ρ_n` is a bump function with integral one and the radius `1/(n+1)`, and `q_i = χ_n f_i` for `i ≥ 2`, where `χ_n = 1` on the ball of radius `n+1`. Then the forms converge to `∫ ∏ f_i(z_i) dν`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction Convolution

namespace Phi44Eps.Proofs.FixedUnique

/-- The bump function of radius `1/(n+1)`. -/
private noncomputable def bump (n : ℕ) : ContDiffBump (0 : Space) := ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

private noncomputable def ρ (n : ℕ) : Space → ℝ := (bump n).normed volume

/-- The cutoff at the radius `n + 1`. -/
private noncomputable def χ (n : ℕ) : ContDiffBump (0 : Space) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

private theorem isCc_ρ (n : ℕ) : IsCc (ρ n) := ⟨(bump n).continuous_normed, (bump n).hasCompactSupport_normed⟩

private theorem ρ_nonneg (n : ℕ) (a : Space) : 0 ≤ ρ n a := (bump n).nonneg_normed a

private theorem integrable_ρ (n : ℕ) : Integrable (ρ n) := (isCc_ρ n).1.integrable_of_hasCompactSupport (isCc_ρ n).2

private theorem integral_ρ (n : ℕ) : ∫ a, ρ n a = 1 := (bump n).integral_normed

private theorem ρ_eq_zero (n : ℕ) {a : Space} (h : 1 < ‖a‖) : ρ n a = 0 := by
  have h1 : a ∉ Function.support (ρ n) := by
    rw [ρ, (bump n).support_normed_eq, mem_ball_zero_iff, not_lt]
    refine le_trans ?_ h.le
    change 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact Function.notMem_support.1 h1

private theorem tendsto_ρ {G : Space → ℝ} (hG : Continuous G) : Tendsto (fun n => ∫ a, ρ n a * G a) atTop (𝓝 (G 0)) := by
  have hr : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure Space)) hr (hG.comp continuous_neg) 0
  rw [Function.comp_apply, neg_zero] at h
  refine h.congr fun n => ?_
  rw [convolution_lsmul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [Function.comp_apply, zero_sub, neg_neg, smul_eq_mul, ρ]

variable {m : ℕ}

/-- The test functions. -/
private noncomputable def tuple (j : Fin m) (f : Fin m → Space →ᵇ ℝ) (n : ℕ) (i : Fin m) : Space → ℝ := fun a => (if i = j then ρ n a else χ n a) * f i a

private theorem isCc_tuple (j : Fin m) (f : Fin m → Space →ᵇ ℝ) (n : ℕ) (i : Fin m) : IsCc (tuple j f n i) := by
  unfold tuple
  by_cases h : i = j
  · simp only [h, ite_true]
    exact ⟨(isCc_ρ n).1.mul (f j).continuous, (isCc_ρ n).2.mul_right⟩
  · simp only [h, ite_false]
    exact ⟨(χ n).continuous.mul (f i).continuous, (χ n).hasCompactSupport.mul_right⟩

private theorem prod_tuple (j : Fin m) (f : Fin m → Space →ᵇ ℝ) (n : ℕ) {z : Fin m → Space} (hz : z j = 0) (a : Space) :
    ∏ i, tuple j f n i (a + z i) = ρ n a * (∏ i ∈ univ.erase j, χ n (a + z i)) * ∏ i, f i (a + z i) := by
  simp only [tuple, prod_mul_distrib]
  rw [← mul_prod_erase univ (fun i => if i = j then ρ n (a + z i) else χ n (a + z i)) (mem_univ j)]
  simp only [ite_true, hz, add_zero]
  congr 2
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]

private theorem abs_tupleInt_le (j : Fin m) (f : Fin m → Space →ᵇ ℝ) (n : ℕ) {z : Fin m → Space} (hz : z j = 0) : |KernelNorm.tupleInt (tuple j f n) z| ≤ ∏ i, ‖f i‖ := by
  have h1 (a : Space) : ‖∏ i, tuple j f n i (a + z i)‖ ≤ ρ n a * ∏ i, ‖f i‖ := by
    rw [prod_tuple j f n hz, norm_mul, norm_mul, Real.norm_of_nonneg (ρ_nonneg n a), norm_prod, norm_prod]
    refine mul_le_mul (mul_le_of_le_one_right (ρ_nonneg n a) ?_) (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (f i).norm_coe_le_norm _) (prod_nonneg fun _ _ => norm_nonneg _)
      (ρ_nonneg n a)
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [Real.norm_of_nonneg (χ n).nonneg]
    exact (χ n).le_one
  refine (norm_integral_le_of_norm_le ((integrable_ρ n).mul_const _) (ae_of_all _ h1)).trans_eq ?_
  rw [integral_mul_const, integral_ρ, one_mul]

private theorem tendsto_tupleInt (j : Fin m) (f : Fin m → Space →ᵇ ℝ) {z : Fin m → Space} (hz : z j = 0) :
    Tendsto (fun n => KernelNorm.tupleInt (tuple j f n) z) atTop (𝓝 (∏ i, f i (z i))) := by
  have h := tendsto_ρ (G := fun a => ∏ i, f i (a + z i)) (continuous_finsetProd _ fun i _ => (f i).continuous.comp (by fun_prop))
  simp only [zero_add] at h
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖] with n hn
  rw [KernelNorm.tupleInt]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  beta_reduce
  rw [prod_tuple j f n hz]
  by_cases ha : 1 < ‖a‖
  · rw [ρ_eq_zero n ha, zero_mul, zero_mul, zero_mul]
  · rw [prod_eq_one fun i _ => (χ n).one_of_mem_closedBall ?_, mul_one]
    rw [mem_closedBall_zero_iff]
    change ‖a + z i‖ ≤ (n : ℝ) + 1
    linarith [norm_add_le a (z i), norm_le_pi_norm z i, not_lt.1 ha]

private theorem tendsto_form (j : Fin m) (f : Fin m → Space →ᵇ ℝ) (ν : Measure (Fin m → Space)) [IsFiniteMeasure ν] (h0 : ∀ᵐ z ∂ν, z j = 0) :
    Tendsto (fun n => ∫ z, KernelNorm.tupleInt (tuple j f n) z ∂ν) atTop (𝓝 (∫ z, ∏ i, f i (z i) ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ∏ i, ‖f i‖) (fun n => ?_) (integrable_const _) (fun n => h0.mono fun z hz => abs_tupleInt_le j f n hz)
    (h0.mono fun z hz => tendsto_tupleInt j f hz)
  obtain ⟨M, hM⟩ := isTuple (isCc_tuple j f n) j
  exact hM.continuous_tupleInt.aestronglyMeasurable

/-- **The forms determine the measure** (line 3536). -/
theorem measure_ext_of_tupleInt (j : Fin m) {ν ν' : Measure (Fin m → Space)} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (h0 : ∀ᵐ z ∂ν, z j = 0) (h0' : ∀ᵐ z ∂ν', z j = 0)
    (h : ∀ q : Fin m → Space → ℝ, (∀ i, IsCc (q i)) → ∫ z, KernelNorm.tupleInt q z ∂ν = ∫ z, KernelNorm.tupleInt q z ∂ν') : ν = ν' := by
  have key (f : Fin m → Space →ᵇ ℝ) : ∫ z, ∏ i, f i (z i) ∂ν = ∫ z, ∏ i, f i (z i) ∂ν' :=
    tendsto_nhds_unique (tendsto_form j f ν h0) ((tendsto_form j f ν' h0').congr fun n => (h _ (isCc_tuple j f n)).symm)
  let e : (Fin m → Space) → (Fin m → Space) × (Fin 0 → Space) := fun z => (z, 0)
  have he : Measurable e := by fun_prop
  have h1 : ν.map e = ν'.map e := by
    refine Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction fun f g => ?_
    have hm : Continuous fun p : (Fin m → Space) × (Fin 0 → Space) => (∏ i, f i (p.1 i)) * ∏ j, g j (p.2 j) := by fun_prop
    rw [integral_map he.aemeasurable hm.aestronglyMeasurable, integral_map he.aemeasurable hm.aestronglyMeasurable]
    simpa only [e, univ_eq_empty, prod_empty, mul_one] using key f
  have h2 (ρ : Measure (Fin m → Space)) : (ρ.map e).map Prod.fst = ρ := by
    rw [Measure.map_map measurable_fst he]
    exact Measure.map_id
  rw [← h2 ν, h1, h2]

end Phi44Eps.Proofs.FixedUnique
