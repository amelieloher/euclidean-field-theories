module

public import Phi44.Defs.P1b.Gradient
public import Phi44.Defs.P1.Gibbs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Spin coordinates in the gradient graph

For Theorem E, paper line 5017. The smooth scalar cutoffs and their convergence
proof are adapted from the archived Projected/SpinDomain.lean.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs.MobLim

private noncomputable def spinBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def cutIdentity (t : ℝ) : ℝ := t * spinBump t

private theorem cutIdentity_smooth : ContDiff ℝ ∞ cutIdentity :=
  contDiff_id.mul spinBump.contDiff

private theorem cutIdentity_compact : HasCompactSupport cutIdentity :=
  spinBump.hasCompactSupport.mul_left

private theorem cutIdentity_eq_id {t : ℝ} (ht : |t| < 1) : cutIdentity =ᶠ[𝓝 t] id := by
  have hb := spinBump.eventuallyEq_one_of_mem_ball
    (show t ∈ Metric.ball 0 spinBump.rIn by simpa [spinBump, Real.dist_eq] using ht)
  filter_upwards [hb] with y hy
  exact show y * spinBump y = y by rw [show spinBump y = 1 from hy, mul_one]

private noncomputable def truncatedSpin (m : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (↑n + 1) * cutIdentity ((t - m) / (↑n + 1))

private theorem truncatedSpin_smooth (m : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (truncatedSpin m n) :=
  contDiff_const.mul (cutIdentity_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

private theorem truncatedSpin_compact (m : ℝ) (n : ℕ) : HasCompactSupport (truncatedSpin m n) := by
  have hn : (↑n + 1 : ℝ) ≠ 0 := by positivity
  let e : ℝ ≃ₜ ℝ :=
    (Homeomorph.addRight (-m)).trans (Homeomorph.mulRight₀ (↑n + 1 : ℝ)⁻¹ (inv_ne_zero hn))
  have he (t : ℝ) : e t = (t - m) / (↑n + 1) := by
    change (t + -m) * (↑n + 1 : ℝ)⁻¹ = _
    rw [sub_eq_add_neg, div_eq_mul_inv]
  change HasCompactSupport (fun t : ℝ => (↑n + 1 : ℝ) * cutIdentity ((t - m) / (↑n + 1)))
  simp_rw [← he]
  exact (cutIdentity_compact.comp_homeomorph e).mul_left (f := fun _ => (↑n + 1 : ℝ))

private theorem abs_truncatedSpin_le (m : ℝ) (n : ℕ) (t : ℝ) :
    |truncatedSpin m n t| ≤ |t - m| := by
  have hn : 0 < (↑n + 1 : ℝ) := by positivity
  change |(↑n + 1) * (((t - m) / (↑n + 1)) * spinBump ((t - m) / (↑n + 1)))| ≤ _
  rw [← mul_assoc, mul_div_cancel₀ _ hn.ne', abs_mul, abs_of_nonneg spinBump.nonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) spinBump.le_one

private theorem deriv_truncatedSpin (m : ℝ) (n : ℕ) (t : ℝ) :
    deriv (truncatedSpin m n) t = deriv cutIdentity ((t - m) / (↑n + 1)) := by
  have hn : (↑n + 1 : ℝ) ≠ 0 := by positivity
  have ht := ((hasDerivAt_id t).sub_const m).div_const (↑n + 1)
  have hc := (cutIdentity_smooth.differentiable (by simp) ((t - m) / (↑n + 1))).hasDerivAt
  have he := ((hc.comp t ht).const_mul (↑n + 1 : ℝ)).deriv
  change deriv (truncatedSpin m n) t = _ at he
  rw [he, one_div, mul_comm (deriv cutIdentity _), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private theorem eventually_truncatedSpin (m t : ℝ) :
    ∀ᶠ n : ℕ in atTop, truncatedSpin m n t = t - m ∧ deriv (truncatedSpin m n) t = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt |t - m|
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < ↑n + 1 := by positivity
  have hlt : |t - m| < (↑n + 1 : ℝ) :=
    hN.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  have hsmall : |(t - m) / (↑n + 1)| < 1 := by
    rwa [abs_div, abs_of_pos hpos, div_lt_one hpos]
  have hEq := cutIdentity_eq_id hsmall
  have hval := hEq.eq_of_nhds
  refine ⟨?_, ?_⟩
  · rw [truncatedSpin, hval, id_eq, mul_div_cancel₀ _ hpos.ne']
  · rw [deriv_truncatedSpin, hEq.deriv_eq, deriv_id]

private theorem deriv_truncatedSpin_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n t, ‖deriv (truncatedSpin m n) t‖ ≤ C := by
  have ht : HasCompactSupport (deriv cutIdentity) := cutIdentity_compact.deriv
  have hc : Continuous (deriv cutIdentity) := cutIdentity_smooth.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuous hc
  exact ⟨max C 0, le_max_right _ _, fun m n t => by
    rw [deriv_truncatedSpin]
    exact (hC _).trans (le_max_left _ _)⟩

private theorem tendsto_L2_of_cutoff {α E G : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {f : ℕ → α → E} {a : α → E} {b : α → G}
    (hf : ∀ n, MemLp (f n) 2 ν) (ha : MemLp a 2 ν) (hb : MemLp b 2 ν)
    (hbound : ∀ n x, ‖f n x - a x‖ ≤ ‖b x‖)
    (heq : ∀ x, ∀ᶠ n in atTop, f n x = a x) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (ha.toLp a)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf a ha).2
  have hfinite := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hb.eLpNorm_lt_top
  have hF (n : ℕ) : AEStronglyMeasurable (f n - a) ν := ((hf n).sub ha).aestronglyMeasurable
  have hlim := tendsto_lintegral_of_dominated_convergence'
    (μ := ν) (F := fun n x => ‖f n x - a x‖ₑ ^ (2 : ℝ≥0∞).toReal)
    (f := fun _ => 0) (fun x => ‖b x‖ₑ ^ (2 : ℝ≥0∞).toReal)
    (fun n => (hF n).enorm.pow_const _)
    (fun n => Eventually.of_forall fun x => ENNReal.rpow_le_rpow
      (enorm_le_iff_norm_le.mpr (hbound n x)) (by norm_num))
    hfinite.ne (Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
      (heq x).mono fun n hn => by simp [hn])
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (hF _)]
  simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp hlim

private theorem cutoff_smoothCylinder (x : Site) (n : ℕ) :
    IsSmoothCylinder (fun ψ : Field => truncatedSpin 0 n (ψ x)) := by
  let e := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
  refine ⟨1, fun _ => x, truncatedSpin 0 n ∘ e,
    (truncatedSpin_smooth 0 n).comp (contDiff_apply ℝ ℝ (default : Fin 1)),
    (truncatedSpin_compact 0 n).comp_homeomorph e, rfl⟩

private theorem cutoff_partial (x y : Site) (n : ℕ) (ψ : Field) :
    spinPartial (fun χ => truncatedSpin 0 n (χ x)) y ψ =
      (deriv (truncatedSpin 0 n) (ψ x) • lp.single (E := fun _ : Site => ℝ) 2 x 1 : Ell2) y := by
  classical
  by_cases h : y = x
  · subst y
    simp only [spinPartial, Function.update_self, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_self, smul_eq_mul, mul_one]
    have hn := (truncatedSpin_smooth 0 n).differentiable (by simp) (ψ x) |>.hasDerivAt
    have hg : HasDerivAt (fun r : ℝ => ψ x + r) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (ψ x)
    have hn' : HasDerivAt (truncatedSpin 0 n) (deriv (truncatedSpin 0 n) (ψ x)) (ψ x + 0) := by
      simpa only [add_zero] using hn
    have hh : HasDerivAt (fun r : ℝ => truncatedSpin 0 n (ψ x + r))
        (deriv (truncatedSpin 0 n) (ψ x) * 1) 0 :=
      hn'.comp 0 hg
    simpa only [mul_one] using hh.deriv
  · simp only [spinPartial, Function.update_of_ne (Ne.symm h), deriv_const',
      lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ h, smul_zero]

/-- Every square-integrable spin has its deterministic unit gradient. -/
public theorem spin_mem_gradGraph {μ : Measure Field} [IsProbabilityMeasure μ] (x : Site)
    (hx : MemLp (fun ψ : Field => ψ x) 2 μ) :
    (hx.toLp _, Lp.const 2 μ (lp.single 2 x (1 : ℝ))) ∈ gradGraph μ := by
  let e : Ell2 := lp.single 2 x 1
  let F (n : ℕ) (ψ : Field) := truncatedSpin 0 n (ψ x)
  let V (n : ℕ) (ψ : Field) := deriv (truncatedSpin 0 n) (ψ x) • e
  have he : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  have hcx : Continuous fun ψ : Field => ψ x := continuous_apply x
  have hF (n : ℕ) : MemLp (F n) 2 μ :=
    hx.of_le (((truncatedSpin_smooth 0 n).continuous.comp hcx).aestronglyMeasurable)
      (Eventually.of_forall fun ψ => by simpa [F, Real.norm_eq_abs] using abs_truncatedSpin_le 0 n (ψ x))
  obtain ⟨C, hC₀, hC⟩ := deriv_truncatedSpin_bound
  have hV (n : ℕ) : MemLp (V n) 2 μ :=
    MemLp.of_bound ((((truncatedSpin_smooth 0 n).continuous_deriv (by simp)).comp hcx).smul
      continuous_const).aestronglyMeasurable C (Eventually.of_forall fun ψ => by
        simpa [V, norm_smul, he] using hC 0 n (ψ x))
  have hFlim : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hx.toLp _)) := by
    apply tendsto_L2_of_cutoff hF hx (hx.const_mul (2 : ℝ))
    · intro n ψ
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add_left (by
        simpa [F, Real.norm_eq_abs] using abs_truncatedSpin_le 0 n (ψ x)) _)
    · intro ψ
      filter_upwards [eventually_truncatedSpin 0 (ψ x)] with n hn
      simpa only [F, sub_zero] using hn.1
  have hVlim : Tendsto (fun n => (hV n).toLp (V n)) atTop (𝓝 (Lp.const 2 μ e)) := by
    rw [← MemLp.toLp_const]
    apply tendsto_L2_of_cutoff hV (memLp_const e) (memLp_const (C + 1))
    · intro n ψ
      rw [Real.norm_of_nonneg (by positivity)]
      exact (norm_sub_le _ _).trans (by simpa [V, norm_smul, he] using add_le_add_left (hC 0 n (ψ x)) 1)
    · intro ψ
      filter_upwards [eventually_truncatedSpin 0 (ψ x)] with n hn
      change deriv (truncatedSpin 0 n) (ψ x) • e = e
      rw [hn.2, one_smul]
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hFlim.prodMk_nhds hVlim)
  refine Eventually.of_forall fun n => (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨F n, cutoff_smoothCylinder x n, (hF n).coeFn_toLp, ?_⟩)
  filter_upwards [(hV n).coeFn_toLp] with ψ hψ y
  rw [cutoff_partial, hψ]

/-- The second-moment clause of local convergence makes each spin square integrable. -/
public theorem spin_memLp_of_freeState {g lam : ℝ} {μ : Measure Field}
    (h : IsFreeState g lam μ) (x : Site) : MemLp (fun ψ : Field => ψ x) 2 μ := by
  classical
  let s : Finset Site := {x}
  let j : s := ⟨x, Finset.mem_singleton_self x⟩
  let F : (s → ℝ) → ℝ := fun z => z j ^ 2
  have hpoly : PolyBounded F := by
    refine ⟨1, 2, fun z => ?_⟩
    change |z j ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), one_mul, ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun i : s => |z i|) (fun i _ => abs_nonneg (z i))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  exact (memLp_two_iff_integrable_sq ((continuous_apply x).aestronglyMeasurable)).2
    (h.2 s F ((continuous_apply j).pow 2) hpoly).1

end Phi44.Proofs.MobLim
