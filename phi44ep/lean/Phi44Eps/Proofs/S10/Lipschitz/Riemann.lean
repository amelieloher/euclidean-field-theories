module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.LocalLimit.Cells
import Phi44Eps.Proofs.S9.Transfer.Values
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Lattice sums against a profile and sources of linear growth

Paper lines 3544–3548. The lattice correlation of a compactly supported test
with a source of at most linear growth converges to the continuum correlation.
The error is small relative to a quadratic weight in the displacement.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedLipschitz

private noncomputable def nearest (R : ℝ) (v : Space) : Site := fun i => ⌊R * v i + 1 / 2⌋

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

private theorem norm_sub_nearest_le {R : ℝ} (hR : 0 < R) (v : Space) : ‖v - scaledSite R (nearest R v)‖ ≤ R⁻¹ :=
  LocalLimit.norm_mem_cell hR (mem_cell_nearest hR v)

private theorem integral_nearest {R : ℝ} (hR : 0 < R) {G : Site → ℝ} (hG : (Function.support G).Finite) :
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

/-- The lattice correlation and its continuum counterpart. -/
@[expose] public noncomputable def latticeForm (R : ℝ) (f d : Space → ℝ) (z : Space) : ℝ :=
  R⁻¹ ^ 3 * ∑' x : Site, f (scaledSite R x) * d (scaledSite R x + z)

@[expose] public noncomputable def continuumForm (f d : Space → ℝ) (z : Space) : ℝ :=
  ∫ a : Space, f a * d (a + z)

private theorem finite_product {R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : HasCompactSupport f)
    (d : Space → ℝ) (z : Space) :
    (Function.support fun x : Site => f (scaledSite R x) * d (scaledSite R x + z)).Finite :=
  (Transfer.finite_scaled hf hR).subset fun x hx hz => hx (by simp [hz])

private theorem integrable_continuum {f d : Space → ℝ} (hf : IsCc f) (hd : Continuous d) (z : Space) :
    Integrable fun a : Space => f a * d (a + z) :=
  (hf.1.mul (hd.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hf.2.mul_right

private theorem exists_radius {f : Space → ℝ} (hf : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, A < ‖x‖ → f x = 0 := by
  obtain ⟨A, hA⟩ := hf.isCompact.isBounded.exists_norm_le
  exact ⟨max A 0, le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => (hA x h).not_gt ((le_max_left _ _).trans_lt hx)⟩

private theorem lattice_integral {R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : HasCompactSupport f)
    (d : Space → ℝ) (z : Space) :
    Integrable (fun a : Space => f (scaledSite R (nearest R a)) * d (scaledSite R (nearest R a) + z)) ∧
      ∫ a : Space, f (scaledSite R (nearest R a)) * d (scaledSite R (nearest R a) + z) =
        latticeForm R f d z :=
  integral_nearest hR (finite_product hR hf d z)

public theorem continuous_latticeForm {R : ℝ} (hR : 0 < R) {f d : Space → ℝ}
    (hf : HasCompactSupport f) (hd : Continuous d) : Continuous (latticeForm R f d) := by
  let s := (Transfer.finite_scaled hf hR).toFinset
  have he (z : Space) : latticeForm R f d z =
      R⁻¹ ^ 3 * ∑ x ∈ s, f (scaledSite R x) * d (scaledSite R x + z) := by
    rw [latticeForm, tsum_eq_sum (s := s)]
    intro x hx
    have hz : f (scaledSite R x) = 0 := by simpa [s] using hx
    rw [hz, zero_mul]
  rw [show latticeForm R f d = _ from funext he]
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul (hd.comp (continuous_const.add continuous_id)))

private theorem point_bound {f d : Space → ℝ} {A M D : ℝ}
    (hA : ∀ a, A < ‖a‖ → f a = 0) (hA0 : 0 ≤ A)
    (hM : ∀ a, |f a| ≤ M) (hM0 : 0 ≤ M) (hD : ∀ a, |d a| ≤ D * (1 + ‖a‖)) (hD0 : 0 ≤ D)
    (a z : Space) :
    |f a * d (a + z)| ≤ M * D * (1 + A) * (1 + ‖z‖) := by
  by_cases ha : A < ‖a‖
  · rw [hA _ ha, zero_mul, abs_zero]
    positivity
  · rw [abs_mul]
    refine (mul_le_mul (hM _) (hD _) (abs_nonneg _) hM0).trans ?_
    have h1 : 1 + ‖a + z‖ ≤ (1 + A) * (1 + ‖z‖) := by
      have := norm_add_le a z
      nlinarith [not_lt.mp ha, mul_nonneg hA0 (norm_nonneg z)]
    calc M * (D * (1 + ‖a + z‖)) ≤ M * (D * ((1 + A) * (1 + ‖z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hD0) hM0
      _ = _ := by ring

/-- Linear growth gives a common linear bound on the continuum and lattice correlations. -/
public theorem exists_form_bound {f d : Space → ℝ} (hf : IsCc f) (_hd : Continuous d)
    (hD : ∃ D : ℝ, ∀ v, |d v| ≤ D * (1 + ‖v‖)) :
    ∃ B ≥ 0, (∀ z, |continuumForm f d z| ≤ B * (1 + ‖z‖)) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ z, |latticeForm R f d z| ≤ B * (1 + ‖z‖) := by
  obtain ⟨A, hA0, hA⟩ := exists_radius hf.2
  obtain ⟨M, hM⟩ := hf.1.bounded_above_of_compact_support hf.2
  obtain ⟨D, hD⟩ := hD
  have hM0 := (abs_nonneg _).trans (hM 0)
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  let V := (volume : Measure Space).real (Metric.closedBall 0 (A + 1))
  let C := M * D * (1 + A)
  refine ⟨C * V, mul_nonneg (by dsimp [C]; positivity) measureReal_nonneg, ?_, ?_⟩
  · intro z
    rw [continuumForm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space) (A + 1))]
    · rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := C * (1 + ‖z‖))
        (isCompact_closedBall (0 : Space) _).measure_lt_top fun a _ => ?_).trans_eq ?_
      · exact point_bound hA hA0 hM hM0 hD hD0 a z
      · change C * (1 + ‖z‖) * V = _; ring
    · intro a ha
      rw [hA a (by simp only [Metric.mem_closedBall, dist_zero_right, not_le] at ha; linarith), zero_mul]
  · intro R hR z
    have hR0 := one_pos.trans_le hR
    rw [← (lattice_integral hR0 hf.2 d z).2,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space) (A + 1))]
    · rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := C * (1 + ‖z‖))
        (isCompact_closedBall (0 : Space) _).measure_lt_top fun a _ => ?_).trans_eq ?_
      · exact point_bound hA hA0 hM hM0 hD hD0 _ z
      · change C * (1 + ‖z‖) * V = _; ring
    · intro a ha
      have h := norm_sub_norm_le a (scaledSite R (nearest R a))
      have h' := (norm_sub_nearest_le hR0 a).trans (inv_le_one_of_one_le₀ hR)
      have ha' : A + 1 < ‖a‖ := by simpa using ha
      rw [hA _ (by linarith), zero_mul]

/-- For bounded displacements, continuity of the test and the source gives uniform convergence of the lattice sums. -/
private theorem local_form_close {f d : Space → ℝ} (hf : IsCc f) (hd : Continuous d)
    (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z, ‖z‖ ≤ T → |latticeForm R f d z - continuumForm f d z| ≤ η := by
  obtain ⟨A, hA0, hA⟩ := exists_radius hf.2
  let K := Metric.closedBall (0 : Space) (A + 2 + max T 0)
  let V := (volume : Measure Space).real (Metric.closedBall 0 (A + 1))
  let τ := η / (V + 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hτ : 0 < τ := by dsimp [τ]; positivity
  -- Apply uniform continuity to the joint integrand on the product of two compact balls.
  let J (p : Space × Space) := f p.1 * d (p.1 + p.2)
  have hJ : Continuous J := hf.1.comp continuous_fst |>.mul (hd.comp (continuous_fst.add continuous_snd))
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 ((hK.prod hK).uniformContinuousOn_of_continuous hJ.continuousOn) τ hτ
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_inv_atTop_zero.eventually_lt_const hδ] with R hR hRδ z hz
  have hR0 := one_pos.trans_le hR
  obtain ⟨hi, he⟩ := lattice_integral hR0 hf.2 d z
  have hi' := integrable_continuum hf hd z
  rw [← he, continuumForm, ← integral_sub hi hi', ← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space) (A + 1))]
  · refine (norm_setIntegral_le_of_norm_le_const (C := τ)
      (isCompact_closedBall (0 : Space) _).measure_lt_top fun a ha => ?_).trans ?_
    · have ha' : ‖a‖ ≤ A + 1 := by simpa using ha
      have hdist := norm_sub_nearest_le hR0 a
      have hnorm := norm_sub_norm_le (scaledSite R (nearest R a)) a
      have hnorm' : ‖scaledSite R (nearest R a) - a‖ ≤ 1 := by
        rw [norm_sub_rev]
        exact hdist.trans (inv_le_one_of_one_le₀ hR)
      have hk₁ : (scaledSite R (nearest R a), z) ∈ K ×ˢ K := by
        simp only [K, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
        constructor <;> linarith [le_max_left T 0, le_max_right T 0]
      have hk₂ : (a, z) ∈ K ×ˢ K := by
        simp only [K, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
        constructor <;> linarith [le_max_left T 0, le_max_right T 0]
      have hd' : dist (scaledSite R (nearest R a), z) (a, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), dist_comm, dist_eq_norm]
        exact hdist.trans_lt hRδ
      exact (hδ' _ hk₁ _ hk₂ hd').le
    · change τ * V ≤ η
      dsimp [τ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  · intro a ha
    have ha' : A + 1 < ‖a‖ := by simpa using ha
    have h := norm_sub_norm_le a (scaledSite R (nearest R a))
    have h' := (norm_sub_nearest_le hR0 a).trans (inv_le_one_of_one_le₀ hR)
    rw [hA _ (by linarith), hA a (by linarith), zero_mul, zero_mul, sub_zero]

/-- A quadratic weight controls the error at arbitrarily large displacements. -/
public theorem form_close {f d : Space → ℝ} (hf : IsCc f) (hd : Continuous d)
    (hD : ∃ D : ℝ, ∀ v, |d v| ≤ D * (1 + ‖v‖)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z, |latticeForm R f d z - continuumForm f d z| ≤ η * (1 + ‖z‖) ^ 2 := by
  obtain ⟨B, hB, h1, h2⟩ := exists_form_bound hf hd hD
  let T := 2 * B / η
  filter_upwards [eventually_ge_atTop (1 : ℝ), local_form_close hf hd T hη] with R hR hc z
  by_cases hz : ‖z‖ ≤ T
  · exact (hc z hz).trans (le_mul_of_one_le_right hη.le (one_le_pow₀ (by linarith [norm_nonneg z]) : 1 ≤ (1 + ‖z‖) ^ 2))
  · have hh : 2 * B ≤ η * (1 + ‖z‖) := by
      have h := (div_lt_iff₀ hη).1 (not_le.mp hz)
      nlinarith
    calc |latticeForm R f d z - continuumForm f d z| ≤
          |latticeForm R f d z| + |continuumForm f d z| := abs_sub _ _
      _ ≤ B * (1 + ‖z‖) + B * (1 + ‖z‖) := add_le_add (h2 R hR z) (h1 z)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 + ‖z‖ by positivity)
        nlinarith

public theorem continuous_continuumForm {f d : Space → ℝ} (hf : IsCc f) (hd : Continuous d) :
    Continuous (continuumForm f d) := by
  refine TendstoLocallyUniformly.continuous (p := atTop) (F := fun R : ℝ => latticeForm R f d)
    (Metric.tendstoLocallyUniformly_iff.2 fun η hη x => ?_)
    (Eventually.frequently (eventually_gt_atTop 0 |>.mono fun R hR => continuous_latticeForm hR hf.2 hd))
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  filter_upwards [local_form_close hf hd (‖x‖ + 1) (half_pos hη)] with R hR z hz
  have h := (norm_sub_norm_le z x).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have he := hR z (by linarith)
  rw [Real.dist_eq, abs_sub_comm]
  exact he.trans_lt (half_lt_self hη)

/-- Convergence against polynomial tests also gives convergence of the moving lattice correlation. -/
public theorem tendsto_form_integral {μ : ℕ → Measure Space} {ν : Measure Space} {N : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hP : ConvergesPolynomially μ ν)
    {f d : Space → ℝ} (hf : IsCc f) (hd : Continuous d)
    (hD : ∃ D : ℝ, ∀ v, |d v| ≤ D * (1 + ‖v‖)) :
    (∀ᶠ k in atTop, Integrable (latticeForm (N k) f d) (μ k)) ∧
      Tendsto (fun k => ∫ z, latticeForm (N k) f d z ∂μ k) atTop
        (𝓝 (∫ z, continuumForm f d z ∂ν)) := by
  obtain ⟨B, hB, h1, h2⟩ := exists_form_bound hf hd hD
  have hW := hP (fun z => (1 + ‖z‖) ^ 2) (by fun_prop) ⟨1, 2, fun z => by
    rw [abs_of_nonneg (by positivity), one_mul]⟩
  have hF := hP _ (continuous_continuumForm hf hd) ⟨B, 1, fun z => by simpa using h1 z⟩
  have hI : ∀ᶠ k in atTop, Integrable (latticeForm (N k) f d) (μ k) := by
    filter_upwards [hW.2.1, hN.eventually_ge_atTop 1] with k hk hNk
    refine (hk.const_mul B).mono' (continuous_latticeForm (one_pos.trans_le hNk) hf.2 hd).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (h2 _ hNk z).trans (mul_le_mul_of_nonneg_left ?_ hB)
    nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  refine ⟨hI, ?_⟩
  let C := |∫ z, (1 + ‖z‖) ^ 2 ∂ν| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound := hW.2.2.eventually_le_const (show (∫ z, (1 + ‖z‖) ^ 2 ∂ν) < C from
    (le_abs_self _).trans_lt (lt_add_one _))
  have hzero : Tendsto (fun k => (∫ z, latticeForm (N k) f d z ∂μ k) -
      ∫ z, continuumForm f d z ∂μ k) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have hη' : 0 < η / (2 * C) := by positivity
    filter_upwards [hI, hF.2.1, hW.2.1, hbound, hN.eventually (form_close hf hd hD hη')]
      with k hi₁ hi₂ hw hb hc
    rw [Real.dist_eq, sub_zero, ← integral_sub hi₁ hi₂]
    have h := norm_integral_le_of_norm_le (f := fun z => latticeForm (N k) f d z - continuumForm f d z) (hw.const_mul (η / (2 * C))) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using hc z)
    rw [Real.norm_eq_abs, integral_const_mul] at h
    refine h.trans_lt ?_
    calc η / (2 * C) * (∫ z, (1 + ‖z‖) ^ 2 ∂μ k) ≤ η / (2 * C) * C :=
          mul_le_mul_of_nonneg_left hb hη'.le
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  simpa only [sub_add_cancel, zero_add] using hzero.add hF.2.2

/-- The continuum form is an absolutely convergent product integral. -/
public theorem integrable_joint_form {ν : Measure Space} {f d : Space → ℝ}
    (hf : IsCc f) (hd : Continuous d) (hD : ∃ D : ℝ, ∀ v, |d v| ≤ D * (1 + ‖v‖))
    (hν : Integrable (fun z : Space => 1 + ‖z‖) ν) :
    Integrable (fun p : Space × Space => f p.2 * d (p.2 + p.1)) (ν.prod volume) := by
  obtain ⟨A, hA0, hA⟩ := exists_radius hf.2
  obtain ⟨D, hD⟩ := hD
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  have hi : Integrable f (volume : Measure Space) := hf.1.integrable_of_hasCompactSupport hf.2
  have hmajor := (hν.const_mul (D * (1 + A))).mul_prod hi.norm
  refine hmajor.mono' (hf.1.comp continuous_snd |>.mul (hd.comp (continuous_snd.add continuous_fst))).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  by_cases ha : A < ‖p.2‖
  · rw [hA _ ha, abs_zero, zero_mul, mul_zero]
  · have hb : 1 + ‖p.2 + p.1‖ ≤ (1 + A) * (1 + ‖p.1‖) := by
      have := norm_add_le p.2 p.1
      nlinarith [not_lt.mp ha, mul_nonneg hA0 (norm_nonneg p.1)]
    calc |f p.2| * |d (p.2 + p.1)| ≤ |f p.2| * (D * (1 + ‖p.2 + p.1‖)) :=
        mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
      _ ≤ |f p.2| * (D * ((1 + A) * (1 + ‖p.1‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hD0) (abs_nonneg _)
      _ = _ := by ring

end Phi44Eps.Proofs.FixedLipschitz
