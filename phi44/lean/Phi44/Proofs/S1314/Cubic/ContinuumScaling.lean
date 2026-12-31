module

public import Phi44.Proofs.S1314.Cubic.MomentumIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scaling and truncation of the continuum cubic integral

The continuum weight scales exactly after multiplying by the rate
and the fourth power of the stiffness. Its integrable rate-one
weight permits simultaneous truncation of all three momentum legs.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

public abbrev CubicMomentumSpace := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)

@[expose] public noncomputable def cubicContinuumWeight (ν u : ℝ) (q : CubicMomentumSpace) : ℝ :=
  1 / ((ν * ‖q.1‖ ^ 2) * (ν * ‖q.2‖ ^ 2) * (ν * ‖q.1 + q.2‖ ^ 2) *
    (u + ν * ‖q.1‖ ^ 2 + ν * ‖q.2‖ ^ 2 + ν * ‖q.1 + q.2‖ ^ 2) ^ 2)

public theorem cubic_continuum_at_one : Integrable (cubicContinuumWeight 1 1) volume ∧
    (6 / (2 * Real.pi) ^ 8) * (∫ q, cubicContinuumWeight 1 1 q) = cubicIntegral := by
  have he : cubicContinuumWeight 1 1 = fun q =>
      1 / (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 *
        (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2) ^ 2) := by
    funext q
    simp only [cubicContinuumWeight, one_mul]
  rw [he]
  exact cubic_momentum_integral

public theorem cubic_continuum_nonneg {ν : ℝ} (hν : 0 ≤ ν) (u : ℝ) (q : CubicMomentumSpace) :
    0 ≤ cubicContinuumWeight ν u q := by
  unfold cubicContinuumWeight
  positivity

private theorem cubic_scaling_pointwise {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) (q : CubicMomentumSpace) :
    let a := Real.sqrt (u / ν)
    cubicContinuumWeight ν u (a • q) = u⁻¹ ^ 5 * cubicContinuumWeight 1 1 q := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hu hν)
  have he : ν * a ^ 2 = u := by rw [Real.sq_sqrt (div_nonneg hu.le hν.le)]; field_simp
  have h (x : EuclideanSpace ℝ (Fin 4)) : ν * ‖a • x‖ ^ 2 = u * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, mul_pow, ← mul_assoc, he]
  simp only [cubicContinuumWeight, Prod.smul_fst, Prod.smul_snd, ← smul_add, h, one_mul, one_div]
  have hw :
      u + u * ‖q.1‖ ^ 2 + u * ‖q.2‖ ^ 2 + u * ‖q.1 + q.2‖ ^ 2 =
        u * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2) := by ring
  have heq : (u * ‖q.1‖ ^ 2) * (u * ‖q.2‖ ^ 2) * (u * ‖q.1 + q.2‖ ^ 2) *
      (u * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2)) ^ 2 =
      u ^ 5 * (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 *
        (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2) ^ 2) := by ring
  rw [hw, heq, mul_inv, inv_pow]

/-- Exact change of variables, with a possible cutoff. -/
public theorem cubic_continuum_rescale {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u)
    (χ : CubicMomentumSpace → ℝ) :
    let a := Real.sqrt (u / ν)
    u * ν ^ 4 * (∫ q, χ q * cubicContinuumWeight ν u q) =
      ∫ q, χ (a • q) * cubicContinuumWeight 1 1 q := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hu hν)
  have hdim : Module.finrank ℝ CubicMomentumSpace = 8 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace]
  let e := (MeasurableEquiv.toLp 2 CubicMomentumSpace).symm
  have hm : MeasurePreserving e volume volume := WithLp.volume_preserving_ofLp _ _
  have hev (F : CubicMomentumSpace → ℝ) : (∫ q, F (e q)) = ∫ q, F q := hm.integral_comp' F
  have hdim' : Module.finrank ℝ (WithLp 2 CubicMomentumSpace) = 8 :=
    (WithLp.linearEquiv 2 ℝ CubicMomentumSpace).finrank_eq.trans hdim
  have he₀ := Measure.integral_comp_smul_of_nonneg (volume : Measure (WithLp 2 CubicMomentumSpace))
    (fun q => χ (e q) * cubicContinuumWeight ν u (e q)) a (hR := ha.le)
  change (∫ q, (fun x => χ (a • x) * cubicContinuumWeight ν u (a • x)) (e q)) =
    (a ^ Module.finrank ℝ (WithLp 2 CubicMomentumSpace))⁻¹ •
      ∫ q, (fun x => χ x * cubicContinuumWeight ν u x) (e q) at he₀
  have he := he₀
  rw [hev (fun x => χ (a • x) * cubicContinuumWeight ν u (a • x)),
    hev (fun x => χ x * cubicContinuumWeight ν u x), hdim', smul_eq_mul] at he
  change (∫ q, χ (a • q) * cubicContinuumWeight ν u (a • q)) =
    (a ^ 8)⁻¹ * (∫ q, χ q * cubicContinuumWeight ν u q) at he
  have hp (q : CubicMomentumSpace) : cubicContinuumWeight ν u (a • q) = u⁻¹ ^ 5 * cubicContinuumWeight 1 1 q :=
    cubic_scaling_pointwise hν hu q
  simp_rw [hp] at he
  have he' : (∫ q, χ (a • q) * (u⁻¹ ^ 5 * cubicContinuumWeight 1 1 q)) =
      u⁻¹ ^ 5 * ∫ q, χ (a • q) * cubicContinuumWeight 1 1 q := by
    simp_rw [mul_left_comm (χ (a • _)), integral_const_mul]
  change (∫ q, χ (a • q) * (u⁻¹ ^ 5 * cubicContinuumWeight 1 1 q)) = _ at he
  rw [he'] at he
  have hI : (∫ q, χ q * cubicContinuumWeight ν u q) =
      a ^ 8 * (u⁻¹ ^ 5 * ∫ q, χ (a • q) * cubicContinuumWeight 1 1 q) := by
    rw [he, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  have ha₈ : a ^ 8 = (u / ν) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (div_nonneg hu.le hν.le)]
  rw [hI, ha₈]
  field_simp [hu.ne', hν.ne']

@[expose] public def cubicMomentumCore (a b : ℝ) : Set CubicMomentumSpace :=
  {q | ‖q.1‖ ∈ Icc a b ∧ ‖q.2‖ ∈ Icc a b ∧ ‖q.1 + q.2‖ ∈ Icc a b}

public theorem cubic_momentumCore_measurable (a b : ℝ) : MeasurableSet (cubicMomentumCore a b) := by
  change MeasurableSet ((fun q : CubicMomentumSpace => ‖q.1‖) ⁻¹' Icc a b ∩
    ((fun q : CubicMomentumSpace => ‖q.2‖) ⁻¹' Icc a b ∩ (fun q : CubicMomentumSpace => ‖q.1 + q.2‖) ⁻¹' Icc a b))
  exact (measurableSet_Icc.preimage (by fun_prop)).inter
    ((measurableSet_Icc.preimage (by fun_prop)).inter (measurableSet_Icc.preimage (by fun_prop)))

/-- The loss of the normalized continuum rate-one integral outside a
common annulus in the three legs can be made arbitrarily small. -/
public theorem cubic_continuum_core {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, 0 < a ∧ 0 < b ∧
      (6 / (2 * Real.pi) ^ 8) *
        (∫ q in (cubicMomentumCore a b)ᶜ, cubicContinuumWeight 1 1 q) < ε := by
  classical
  let K := cubicContinuumWeight 1 1
  let C (n : ℕ) := cubicMomentumCore (1 / (n + 1 : ℝ)) (n + 1)
  have hK := cubic_continuum_at_one.1
  have hn (n : ℕ) : AEStronglyMeasurable ((C n)ᶜ.indicator K) volume :=
    hK.aestronglyMeasurable.indicator (cubic_momentumCore_measurable ..).compl
  have hb (n : ℕ) : ∀ᵐ q ∂(volume : Measure CubicMomentumSpace), ‖(C n)ᶜ.indicator K q‖ ≤ K q := by
    refine ae_of_all _ fun q => ?_
    by_cases h : q ∈ (C n)ᶜ
    · rw [indicator_of_mem h, Real.norm_of_nonneg (cubic_continuum_nonneg zero_le_one 1 q)]
    · rw [indicator_of_notMem h, norm_zero]
      exact cubic_continuum_nonneg zero_le_one 1 q
  have hp (q : CubicMomentumSpace) :
      Tendsto (fun n : ℕ => (C n)ᶜ.indicator K q) atTop (𝓝 0) := by
    by_cases h : ‖q.1‖ = 0 ∨ ‖q.2‖ = 0 ∨ ‖q.1 + q.2‖ = 0
    · have hq : K q = 0 := by
        rcases h with h | h | h <;> simp [K, cubicContinuumWeight, h]
      have he (n : ℕ) : (C n)ᶜ.indicator K q = 0 := by rw [indicator_apply, hq, ite_self]
      simpa only [he] using (tendsto_const_nhds (x := (0 : ℝ)))
    · push Not at h
      have ha (x : ℝ) (hx : 0 < x) : ∀ᶠ n : ℕ in atTop, x ∈ Icc (1 / (n + 1 : ℝ)) (n + 1) := by
        obtain ⟨l, hl⟩ := exists_nat_gt (max x x⁻¹)
        filter_upwards [eventually_ge_atTop l] with n hn
        have hnl : (l : ℝ) ≤ n := by exact_mod_cast hn
        have hh : max x x⁻¹ ≤ (n + 1 : ℝ) := hl.le.trans (hnl.trans (by linarith))
        have hd : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        exact ⟨(one_div_le hd hx).mpr (by rw [one_div]; exact (le_max_right ..).trans hh), (le_max_left ..).trans hh⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [ha ‖q.1‖ (lt_of_le_of_ne (norm_nonneg _) h.1.symm),
        ha ‖q.2‖ (lt_of_le_of_ne (norm_nonneg _) h.2.1.symm),
        ha ‖q.1 + q.2‖ (lt_of_le_of_ne (norm_nonneg _) h.2.2.symm)] with n h₁ h₂ h₃
      exact (indicator_of_notMem (show q ∉ (C n)ᶜ from fun hh => hh ⟨h₁, h₂, h₃⟩) K).symm
  have hlim := tendsto_integral_of_dominated_convergence K hn hK hb (ae_of_all _ hp)
  simp only [integral_zero] at hlim
  have hh := (tendsto_const_nhds (x := 6 / (2 * Real.pi) ^ 8)).mul hlim
  rw [mul_zero] at hh
  obtain ⟨n, hn'⟩ := (eventually_atTop.mp (Metric.tendsto_nhds.mp hh ε hε))
  have hh' := hn' n le_rfl
  have hnon (n : ℕ) : 0 ≤ ∫ q, (C n)ᶜ.indicator K q :=
    integral_nonneg ((fun q => cubic_continuum_nonneg zero_le_one 1 q) |> fun h => indicator_nonneg fun q _ => h q)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hnon n))] at hh'
  rw [integral_indicator (cubic_momentumCore_measurable ..).compl] at hh'
  exact ⟨1 / (n + 1 : ℝ), n + 1, by positivity, by positivity, hh'⟩

end Phi44.Proofs
