module

public import Phi44Eps.Proofs.S1112.Covariance.Correlation
import Phi44Eps.Proofs.S10.LocalLimit.Cells
import Phi44Eps.Proofs.S5.Infrared.BoxSum

/-!
# Lattice sums and the measures of the proof of Lemma 11.3

Paper `paper/phi44eps.tex`, lines 3879–3884. For weights `w ≥ 0` on `ℤ³` the measure `latticeCov ε R w` gives the point `x/R` the mass `R^{-α} w(x)`; for `w = G_∞` it is `𝓜_R`. The function of the first display of the
proof, `R⁻³ ∑ₓ f(x/R) q(x/R+z)`, is `latticeCorr R f q z`. It converges to `corr f q z`, uniformly in `z`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

/-! ### Points of the lattice -/

theorem finite_ball {R : ℝ} (hR : 0 < R) (A : ℝ) : {x : Site | ‖scaledSite R x‖ ≤ A}.Finite := by
  refine (box ⌊R * A⌋₊).finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Infrared.mem_box_iff]
  intro k
  have h1 : siteNorm x ≤ R * A := by
    have h : ‖scaledSite R x‖ = R⁻¹ * siteNorm x := by rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, siteNorm]
    rw [Set.mem_ofPred_eq, h, inv_mul_le_iff₀ hR] at hx
    exact hx
  have h2 : ((x k).natAbs : ℝ) ≤ R * A := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (Infrared.abs_coord_le_siteNorm x k).trans h1
  have h3 := Nat.le_floor h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

theorem finite_support {R : ℝ} (hR : 0 < R) {F : Space → ℝ} {A : ℝ} (hF : ∀ z : Space, A < ‖z‖ → F z = 0) (w : Site → ℝ) :
    (Function.support fun x => w x * F (scaledSite R x)).Finite := by
  refine (finite_ball hR A).subset fun x hx => ?_
  by_contra h
  exact hx (by simp only [hF _ (not_le.1 h), mul_zero])

/-! ### Cells -/

/-- The lattice point whose cell contains `v`. -/
noncomputable def nearest (R : ℝ) (v : Space) : Site := fun i => ⌊R * v i + 1 / 2⌋

private theorem mem_cell_nearest {R : ℝ} (hR : 0 < R) (v : Space) : v ∈ LocalLimit.cell R (nearest R v) := by
  simp only [LocalLimit.cell, Set.mem_preimage, Set.mem_univ_pi, LocalLimit.cellInterval, Set.mem_Ico, nearest]
  intro i
  have h1 := Int.floor_le (R * v i + 1 / 2)
  have h2 := Int.lt_floor_add_one (R * v i + 1 / 2)
  rw [div_le_iff₀ hR, lt_div_iff₀ hR]
  constructor <;> nlinarith

private theorem nearest_eq_iff {R : ℝ} (hR : 0 < R) (v : Space) (x : Site) : nearest R v = x ↔ v ∈ LocalLimit.cell R x := by
  refine ⟨fun h => h ▸ mem_cell_nearest hR v, fun h => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (LocalLimit.disjoint_cell hR hne) (mem_cell_nearest hR v) h

theorem norm_sub_nearest_le {R : ℝ} (hR : 0 < R) (v : Space) : ‖v - scaledSite R (nearest R v)‖ ≤ R⁻¹ := LocalLimit.norm_mem_cell hR (mem_cell_nearest hR v)

/-- A lattice sum is the integral of a step function. -/
theorem integral_nearest {R : ℝ} (hR : 0 < R) {G : Site → ℝ} (hG : (Function.support G).Finite) :
    Integrable (fun v => G (nearest R v)) ∧ ∫ v, G (nearest R v) = R⁻¹ ^ 3 * ∑' x, G x := by
  classical
  have e : (fun v => G (nearest R v)) = fun v => ∑ x ∈ hG.toFinset, (LocalLimit.cell R x).indicator (fun _ => G x) v := by
    funext v
    have h1 (x : Site) : (LocalLimit.cell R x).indicator (fun _ => G x) v = if nearest R v = x then G x else 0 := by
      simp only [Set.indicator_apply, nearest_eq_iff hR]
    simp only [h1, sum_ite_eq]
    split_ifs with h
    · rfl
    · simpa using h
  have hv (x : Site) : volume (LocalLimit.cell R x) ≠ ⊤ := by rw [LocalLimit.volume_cell hR]; exact ENNReal.ofReal_ne_top
  have hi (x : Site) : Integrable ((LocalLimit.cell R x).indicator fun _ => G x) :=
    (integrable_indicator_iff (LocalLimit.measurableSet_cell R x)).2 (integrableOn_const (hv x))
  rw [e]
  refine ⟨integrable_finsetSum _ fun x _ => hi x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hi x, tsum_eq_sum (s := hG.toFinset) fun x hx => by simpa using hx, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_indicator (LocalLimit.measurableSet_cell R x), setIntegral_const, measureReal_def, LocalLimit.volume_cell hR, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-! ### The lattice form of the correlation -/

/-- `R⁻³ ∑ₓ f(x/R) q(x/R+z)` (line 3881). -/
@[expose] noncomputable def latticeCorr (R : ℝ) (f q : Space → ℝ) (z : Space) : ℝ := R⁻¹ ^ 3 * ∑' x : Site, f (scaledSite R x) * q (scaledSite R x + z)

variable {f q : Space → ℝ}

private theorem finite_corr {R : ℝ} (hR : 0 < R) {A : ℝ} (hA : ∀ x : Space, A < ‖x‖ → f x = 0) (q : Space → ℝ) (z : Space) :
    (Function.support fun x : Site => f (scaledSite R x) * q (scaledSite R x + z)).Finite :=
  (finite_ball hR A).subset fun x hx => by
    by_contra h
    exact hx (by simp only [hA _ (not_le.1 h), zero_mul])

theorem latticeCorr_eq_sum {R : ℝ} (hR : 0 < R) {A : ℝ} (hA : ∀ x : Space, A < ‖x‖ → f x = 0) (q : Space → ℝ) (z : Space) :
    latticeCorr R f q z = R⁻¹ ^ 3 * ∑ x ∈ (finite_ball hR A).toFinset, f (scaledSite R x) * q (scaledSite R x + z) := by
  rw [latticeCorr, tsum_eq_sum fun x hx => ?_]
  rw [hA _ (by simpa using hx), zero_mul]

theorem latticeCorr_eq_zero (R : ℝ) {A B : ℝ} (hf : ∀ x : Space, A < ‖x‖ → f x = 0) (hq : ∀ x : Space, B < ‖x‖ → q x = 0) {z : Space} (hz : A + B < ‖z‖) :
    latticeCorr R f q z = 0 := by
  have h (x : Site) : f (scaledSite R x) * q (scaledSite R x + z) = 0 := by
    by_cases h : A < ‖scaledSite R x‖
    · simp [hf _ h]
    · have h1 : ‖z‖ ≤ ‖scaledSite R x + z‖ + ‖scaledSite R x‖ := by simpa using norm_sub_le (scaledSite R x + z) (scaledSite R x)
      simp [hq (scaledSite R x + z) (by linarith [not_lt.1 h])]
  simp [latticeCorr, h]

theorem isCc_latticeCorr {R : ℝ} (hR : 0 < R) (hf : IsCc f) (hq : IsCc q) : IsCc (latticeCorr R f q) := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  obtain ⟨B, -, hB⟩ := exists_radius hq
  refine isCc_of_radius (A := A + B) ?_ fun z hz => latticeCorr_eq_zero R hA hB hz
  rw [show latticeCorr R f q = _ from funext (latticeCorr_eq_sum hR hA q)]
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul (hq.1.comp (continuous_const.add continuous_id)))

/-- The Riemann sums converge uniformly in `z`. -/
theorem latticeCorr_close (hf : IsCc f) (hq : IsCc q) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ R : ℝ in atTop, ∀ z, |latticeCorr R f q z - corr f q z| ≤ δ := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖f x‖ ≤ M := hf.1.bounded_above_of_compact_support hf.2
  obtain ⟨M', hM'⟩ : ∃ M, ∀ x, ‖q x‖ ≤ M := hq.1.bounded_above_of_compact_support hq.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  set V := (volume : Measure Space).real (Metric.closedBall 0 (A + 1))
  set η := δ / ((M + M' + 1) * (V + 1)) with hη
  have hV : 0 ≤ V := measureReal_nonneg
  have hη0 : 0 < η := by positivity
  obtain ⟨θ, hθ, h1⟩ := Metric.uniformContinuous_iff.1 (hf.2.uniformContinuous_of_continuous hf.1) η hη0
  obtain ⟨θ', hθ', h2⟩ := Metric.uniformContinuous_iff.1 (hq.2.uniformContinuous_of_continuous hq.1) η hη0
  filter_upwards [eventually_ge_atTop 1, tendsto_inv_atTop_zero.eventually_lt_const (lt_min hθ hθ')] with R hR hRθ z
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨i1, e1⟩ := integral_nearest hR0 (finite_corr hR0 hA q z)
  have i2 := corr_integrable hf hq z
  rw [latticeCorr, ← e1, corr, ← integral_sub i1 i2, ← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space) (A + 1))]
  · refine (norm_setIntegral_le_of_norm_le_const (C := (M + M') * η) (isCompact_closedBall (0 : Space) _).measure_lt_top fun v _ => ?_).trans ?_
    · have hd := (norm_sub_nearest_le hR0 v).trans_lt hRθ
      have d1 := h1 (a := scaledSite R (nearest R v)) (b := v) (by rw [dist_comm, dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
      have d2 := h2 (a := scaledSite R (nearest R v) + z) (b := v + z) (by rw [dist_add_right, dist_comm, dist_eq_norm]; exact hd.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at d1 d2
      have e (a b c d : ℝ) : a * b - c * d = a * (b - d) + (a - c) * d := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, add_mul, mul_comm M' η]
      exact add_le_add (mul_le_mul (hM _) d2.le (norm_nonneg _) hM0) (mul_le_mul d1.le (hM' _) (norm_nonneg _) hη0.le)
    · calc (M + M') * η * V ≤ (M + M' + 1) * η * (V + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hη0.le) (by linarith) hV (by positivity)
        _ = δ := by rw [hη]; field_simp
  · intro v hv
    have hv' : A + 1 < ‖v‖ := by simpa using hv
    have h3 : A < ‖scaledSite R (nearest R v)‖ := by
      have := norm_sub_norm_le v (scaledSite R (nearest R v))
      linarith [norm_sub_nearest_le hR0 v, inv_le_one_of_one_le₀ hR]
    rw [hA _ h3, hA v (by linarith), zero_mul, zero_mul, sub_zero]

/-- If the integrals of the lattice correlations converge along a family of measures, those of the correlations have the same limits (lines 3884–3887). -/
theorem tendsto_corr {μ : ℝ → Measure Space} (hμ : ∀ᶠ R in atTop, IsFiniteMeasureOnCompacts (μ R)) {B : (Space → ℝ) → (Space → ℝ) → ℝ}
    (hB : ∀ f q : Space → ℝ, IsCc f → IsCc q → Tendsto (fun R => ∫ z, latticeCorr R f q z ∂μ R) atTop (𝓝 (B f q))) (hf : IsCc f) (hq : IsCc q) :
    Tendsto (fun R => ∫ z, corr f q z ∂μ R) atTop (𝓝 (B f q)) := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  obtain ⟨A', -, hA'⟩ := exists_radius hq
  -- the mass of a ball
  obtain ⟨K, hK, hball⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R in atTop, (μ R).real (Metric.closedBall 0 (A + A')) ≤ K := by
    obtain ⟨h, p, hh, hp, -, hh0, hp0, -, -, -, h1⟩ := exists_cover (A + A')
    refine ⟨2 * (|B h p| + 1), by positivity, ?_⟩
    filter_upwards [hμ, (hB h p hh.isCc hp.isCc).eventually_le_const (lt_add_one _), latticeCorr_close hh.isCc hp.isCc (δ := 1 / 2) (by norm_num), eventually_gt_atTop 0]
      with R hR hle hc hR0
    have hi := (isCc_latticeCorr hR0 hh.isCc hp.isCc).integrable' (μ R)
    have h2 : (μ R).real (Metric.closedBall 0 (A + A')) * (1 / 2) ≤ ∫ z, latticeCorr R h p z ∂μ R := by
      calc (μ R).real (Metric.closedBall 0 (A + A')) * (1 / 2) = ∫ z in Metric.closedBall (0 : Space) (A + A'), (1 / 2 : ℝ) ∂μ R := by simp
        _ ≤ ∫ z in Metric.closedBall (0 : Space) (A + A'), latticeCorr R h p z ∂μ R := by
          refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall (0 : Space) _).measure_lt_top.ne) hi.integrableOn Metric.isClosed_closedBall.measurableSet fun z hz => ?_
          have := (abs_le.1 (hc z)).1
          rw [h1 z (by simpa using hz)] at this
          linarith
        _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun z => mul_nonneg (by positivity) (tsum_nonneg fun x => mul_nonneg (hh0 _) (hp0 _)))
    linarith [le_abs_self (B h p)]
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [hμ, hball, latticeCorr_close hf hq (δ := η / (2 * (K + 1))) (by positivity), Metric.tendsto_nhds.1 (hB f q hf hq) (η / 2) (by positivity), eventually_gt_atTop 0]
    with R hR hKR hc hd hR0
  have a1 := abs_integral_sub_le (μ R) ((isCc_latticeCorr hR0 hf hq).integrable' (μ R)) ((isCc_corr hf hq).integrable' (μ R)) hc
    fun z hz => ⟨latticeCorr_eq_zero R hA hA' hz, corr_eq_zero hA hA' hz⟩
  have a2 : η / (2 * (K + 1)) * (μ R).real (Metric.closedBall 0 (A + A')) ≤ η / (2 * (K + 1)) * K := by gcongr
  have a3 : η / (2 * (K + 1)) * K < η / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [Real.dist_eq] at hd ⊢
  rw [abs_sub_comm] at a1
  linarith [abs_sub_le (∫ z, corr f q z ∂μ R) (∫ z, latticeCorr R f q z ∂μ R) (B f q)]

/-- Conversely, the integrals of the lattice correlations have the limits of those of the correlations. -/
theorem tendsto_latticeCorr_of {μ : ℝ → Measure Space} (hμ : ∀ᶠ R in atTop, IsFiniteMeasureOnCompacts (μ R)) {B : (Space → ℝ) → (Space → ℝ) → ℝ}
    (hB : ∀ f q : Space → ℝ, IsC2c f → IsC2c q → Tendsto (fun R => ∫ z, corr f q z ∂μ R) atTop (𝓝 (B f q))) (hf : IsCc f) (hq : IsCc q) {L : ℝ}
    (hL : Tendsto (fun R => ∫ z, corr f q z ∂μ R) atTop (𝓝 L)) : Tendsto (fun R => ∫ z, latticeCorr R f q z ∂μ R) atTop (𝓝 L) := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  obtain ⟨A', -, hA'⟩ := exists_radius hq
  obtain ⟨K, hK, hball⟩ := exists_ball_le hμ hB (A + A')
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [hμ, hball, latticeCorr_close hf hq (δ := η / (2 * (K + 1))) (by positivity), Metric.tendsto_nhds.1 hL (η / 2) (by positivity), eventually_gt_atTop 0]
    with R hR hKR hc hd hR0
  have a1 := abs_integral_sub_le (μ R) ((isCc_latticeCorr hR0 hf hq).integrable' (μ R)) ((isCc_corr hf hq).integrable' (μ R)) hc
    fun z hz => ⟨latticeCorr_eq_zero R hA hA' hz, corr_eq_zero hA hA' hz⟩
  have a2 : η / (2 * (K + 1)) * (μ R).real (Metric.closedBall 0 (A + A')) ≤ η / (2 * (K + 1)) * K := by gcongr
  have a3 : η / (2 * (K + 1)) * K < η / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [Real.dist_eq] at hd ⊢
  linarith [abs_sub_le (∫ z, latticeCorr R f q z ∂μ R) (∫ z, corr f q z ∂μ R) L]

/-! ### The measures `𝓜_R` -/

/-- The measure that gives the point `x/R`, `x ∈ ℤ³`, the mass `R^{-α} w(x)` (line 3879). -/
@[expose] noncomputable def latticeCov (ε R : ℝ) (w : Site → ℝ) : Measure Space :=
  Measure.sum fun x : Site => ENNReal.ofReal (R ^ (-alphaExp ε) * w x) • Measure.dirac (scaledSite R x)

theorem latticeCov_finite (ε : ℝ) {R : ℝ} (hR : 0 < R) (w : Site → ℝ) : IsFiniteMeasureOnCompacts (latticeCov ε R w) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨A, hA⟩ := hK.isBounded.subset_closedBall (0 : Space)
  refine (measure_mono hA).trans_lt ?_
  rw [latticeCov, Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet, tsum_eq_sum (s := (finite_ball hR A).toFinset) fun x hx => ?_]
  · refine ENNReal.sum_lt_top.2 fun x _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · rw [Measure.smul_apply, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet, Set.indicator_of_notMem (by simpa using hx), smul_zero]

theorem integral_latticeCov (ε : ℝ) {R : ℝ} (hR : 0 < R) {w : Site → ℝ} (hw : ∀ x, 0 ≤ w x) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    ∫ z, ψ z ∂latticeCov ε R w = R ^ (-alphaExp ε) * ∑' x, w x * ψ (scaledSite R x) := by
  have h := latticeCov_finite ε hR w
  rw [latticeCov] at h ⊢
  rw [integral_sum_measure (hψ.integrable' _), ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hR.le _) (hw x)), smul_eq_mul, mul_assoc]

/-- The quadratic form of the weights `w(y-x)` at `f^R` and `q^R` (line 3881). -/
theorem integral_latticeCorr (ε : ℝ) {R : ℝ} (hR : 0 < R) {w : Site → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : IsCc f) (hq : IsCc q) {S : Finset Site}
    (hS : ∀ x ∉ S, unitSource ε R f x = 0) (hS' : ∀ x ∉ S, unitSource ε R q x = 0) :
    ∫ z, latticeCorr R f q z ∂latticeCov ε R w = ∑ x ∈ S, ∑ y ∈ S, unitSource ε R f x * w (y - x) * unitSource ε R q y := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  obtain ⟨B, -, hB⟩ := exists_radius hq
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR _
  have hf0 (x : Site) (hx : x ∉ S) : f (scaledSite R x) = 0 := (mul_eq_zero.1 (hS x hx)).resolve_left hν.ne'
  have hq0 (x : Site) (hx : x ∉ S) : q (scaledSite R x) = 0 := (mul_eq_zero.1 (hS' x hx)).resolve_left hν.ne'
  have hadd (x z : Site) : scaledSite R x + scaledSite R z = scaledSite R (x + z) := by
    ext k
    simp only [LocalLimit.scaledSite_apply, PiLp.add_apply, Pi.add_apply, Int.cast_add]
    ring
  have hpow : R ^ (-((3 + alphaExp ε) / 2)) * R ^ (-((3 + alphaExp ε) / 2)) = R ^ (-alphaExp ε) * R⁻¹ ^ 3 := by
    rw [← Real.rpow_add hR, inv_pow, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  have hrow (x : Site) : ∑' z, w z * (f (scaledSite R x) * q (scaledSite R x + scaledSite R z)) = ∑ y ∈ S, f (scaledSite R x) * w (y - x) * q (scaledSite R y) := by
    rw [← (Equiv.subRight x).tsum_eq, tsum_eq_sum (s := S) fun y hy => ?_]
    · refine sum_congr rfl fun y _ => ?_
      rw [Equiv.subRight_apply, hadd, add_sub_cancel]
      ring
    · rw [Equiv.subRight_apply, hadd, add_sub_cancel, hq0 y hy, mul_zero, mul_zero]
  have hsum (x : Site) : Summable fun z => w z * (f (scaledSite R x) * q (scaledSite R x + scaledSite R z)) := by
    refine summable_of_hasFiniteSupport ((finite_ball hR (‖scaledSite R x‖ + B)).subset fun z hz => ?_)
    by_contra h
    have h1 : B < ‖scaledSite R x + scaledSite R z‖ := by
      have h2 : ‖scaledSite R z‖ ≤ ‖scaledSite R x + scaledSite R z‖ + ‖scaledSite R x‖ := by
        simpa using norm_sub_le (scaledSite R x + scaledSite R z) (scaledSite R x)
      have h3 : ¬‖scaledSite R z‖ ≤ ‖scaledSite R x‖ + B := h
      linarith
    exact hz (by simp only [hB _ h1, mul_zero])
  rw [integral_latticeCov ε hR hw (isCc_latticeCorr hR hf hq)]
  have e (z : Site) : w z * latticeCorr R f q (scaledSite R z) = R⁻¹ ^ 3 * ∑ x ∈ S, w z * (f (scaledSite R x) * q (scaledSite R x + scaledSite R z)) := by
    rw [latticeCorr, tsum_eq_sum (s := S) fun x hx => by rw [hf0 x hx, zero_mul], ← mul_sum]
    ring
  simp only [e]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun x _ => hsum x, ← mul_assoc, ← hpow, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hrow x, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [unitSource, unitSource]
  ring

end Phi44Eps.Proofs.LimitCov
