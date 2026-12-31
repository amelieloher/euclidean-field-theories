module

public import KPZ.Defs.Noise
public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Profile.Superposition
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Smooth dependence on the bridge endpoints

Near any fixed pair of endpoints the spatial support lies in a fixed bounded set, up to the
restriction to the torus cell. The clipped time parameter takes values in the unit interval.
Smooth superposition on this compact parameter space and a bounded map into (L^2) give the
smoothness required for the regular white noise.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace KPZ.Foundations.Profile

private theorem memLp_evaluate {α K : Type} [MeasurableSpace α] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ ⊤)
    {q : α → K} (hq : Measurable q) (f : C(K, ℝ)) :
    MemLp (S.indicator (f ∘ q)) 2 μ := by
  refine (memLp_indicator_const 2 hS ‖f‖ (Or.inr hμS)).mono'
    ((f.continuous.measurable.comp hq).indicator hS).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ S
  · simpa only [indicator_of_mem hp, Function.comp_apply] using ContinuousMap.norm_coe_le_norm f (q p)
  · simp only [indicator_of_notMem hp, norm_zero, le_refl]

private noncomputable def evaluate {α K : Type} [MeasurableSpace α] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ ⊤)
    {q : α → K} (hq : Measurable q) : C(K, ℝ) →L[ℝ] Lp ℝ 2 μ := by
  let T (f : C(K, ℝ)) := (memLp_evaluate hS hμS hq f).toLp (S.indicator (f ∘ q))
  have hT (f : C(K, ℝ)) : ⇑(T f) =ᵐ[μ] S.indicator (f ∘ q) :=
    (memLp_evaluate hS hμS hq f).coeFn_toLp
  let L : C(K, ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := T
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add (T f) (T g)] with p hfg hf hg ha
        rw [hfg, ha, Pi.add_apply, hf, hg]
        exact congrFun (indicator_add S (f ∘ q) (g ∘ q)) p
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hT (c • f), hT f, Lp.coeFn_smul c (T f)] with p hcf hf hs
        rw [hcf, RingHom.id_apply, hs, Pi.smul_apply, hf]
        by_cases hp : p ∈ S <;> simp [hp] }
  refine L.mkContinuous (μ.real S ^ (1 / (2 : ℝ))) fun f => ?_
  have hle : ‖T f‖ ≤ ‖indicatorConstLp 2 hS hμS ‖f‖‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hT f, indicatorConstLp_coeFn (p := 2) (c := ‖f‖) (hs := hS) (hμs := hμS)]
      with p hf hg
    rw [hf, hg]
    by_cases hp : p ∈ S
    · simpa only [indicator_of_mem hp, Function.comp_apply, Real.norm_of_nonneg (norm_nonneg f)]
        using ContinuousMap.norm_coe_le_norm f (q p)
    · simp only [indicator_of_notMem hp, le_refl]
  refine hle.trans_eq ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg (norm_nonneg f),
    ENNReal.toReal_ofNat, mul_comm]

private theorem ae_evaluate {α K : Type} [MeasurableSpace α] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ ⊤)
    {q : α → K} (hq : Measurable q) (f : C(K, ℝ)) :
    ⇑(evaluate hS hμS hq f) =ᵐ[μ] S.indicator (f ∘ q) :=
  (memLp_evaluate hS hμS hq f).coeFn_toLp

private theorem endpoint_norm (z : Plane × Plane) (θ : unitInterval) :
    ‖z.1 + (θ : ℝ) • (z.2 - z.1)‖ ≤ 3 * ‖z‖ := by
  have hθ : |(θ : ℝ)| ≤ 1 := by rw [abs_of_nonneg θ.property.1]; exact θ.property.2
  calc
    _ ≤ ‖z.1‖ + |(θ : ℝ)| * ‖z.2 - z.1‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le z.1 ((θ : ℝ) • (z.2 - z.1))
    _ ≤ ‖z‖ + 1 * (‖z‖ + ‖z‖) := add_le_add (norm_fst_le z)
      (mul_le_mul hθ ((norm_sub_le _ _).trans (add_le_add (norm_snd_le z) (norm_fst_le z)))
        (norm_nonneg _) zero_le_one)
    _ = _ := by ring

private noncomputable def endpointLinear (R : ℝ) :
    (Plane × Plane) →L[ℝ] C(unitInterval × closedBall (0 : Plane) R, Plane) := by
  let F (z : Plane × Plane) : C(unitInterval × closedBall (0 : Plane) R, Plane) :=
    ⟨fun p => z.1 + (p.1 : ℝ) • (z.2 - z.1), by fun_prop⟩
  let L : (Plane × Plane) →ₗ[ℝ] C(unitInterval × closedBall (0 : Plane) R, Plane) :=
    { toFun := F
      map_add' := fun z w => ContinuousMap.ext fun p => by
        change z.1 + w.1 + (p.1 : ℝ) • (z.2 + w.2 - (z.1 + w.1)) =
          z.1 + (p.1 : ℝ) • (z.2 - z.1) + (w.1 + (p.1 : ℝ) • (w.2 - w.1))
        simp only [smul_sub, smul_add]
        abel
      map_smul' := fun c z => ContinuousMap.ext fun p => by
        change c • z.1 + (p.1 : ℝ) • (c • z.2 - c • z.1) =
          c • (z.1 + (p.1 : ℝ) • (z.2 - z.1))
        rw [smul_add, ← smul_sub, smul_comm (p.1 : ℝ) c] }
  refine L.mkContinuous 3 fun z => (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
  change ‖z.1 + (p.1 : ℝ) • (z.2 - z.1)‖ ≤ _
  exact endpoint_norm z p.1

private theorem endpointLinear_apply {R : ℝ} (z : Plane × Plane)
    (p : unitInterval × closedBall (0 : Plane) R) :
    endpointLinear R z p = z.1 + (p.1 : ℝ) • (z.2 - z.1) := rfl

theorem smooth_profile (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    (hm : volume I < ⊤) (s t : ℝ) (b : C(unitInterval, Plane)) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : Plane × Plane =>
      pathProfile η d v l I (bridgePath s t z.1 z.2 b) := by
  classical
  apply contDiff_iff_contDiffAt.2
  intro z₀
  let R := l.toReal + (3 * (‖z₀‖ + 1) + Real.sqrt (t - s) * ‖b‖ + d / 8)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let B := closedBall (0 : Plane) R
  let K := unitInterval × B
  let S : Set (ℝ × Plane) := I ×ˢ B
  have hS : MeasurableSet S := hI.prod isClosed_closedBall.measurableSet
  have hμS : spaceTimeMeasure l S ≠ ⊤ := by
    have hb : (volume : Measure Plane) B < ⊤ := isCompact_closedBall _ _ |>.measure_lt_top
    have hvol : (volume : Measure (ℝ × Plane)) S < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hm hb
    exact ((Measure.restrict_le_self (s := Set.univ ×ˢ cell l)) S |>.trans_lt hvol).ne
  let θ (r : ℝ) := Set.projIcc 0 1 zero_le_one ((r - s) / (t - s))
  let y (p : ℝ × Plane) : Plane := if p.2 ∈ B then p.2 else 0
  have hy (p : ℝ × Plane) : y p ∈ B := by
    by_cases hp : p.2 ∈ B
    · simpa only [y, ite_eq_left hp] using hp
    · simp only [y, ite_eq_right hp]
      exact mem_closedBall_self hR
  let q (p : ℝ × Plane) : K := (θ p.1, ⟨y p, hy p⟩)
  have hq : Measurable q := by
    apply Measurable.prodMk
    · exact (show Continuous fun p : ℝ × Plane => θ p.1 from by dsimp only [θ]; fun_prop).measurable
    · exact (Measurable.ite
        (isClosed_closedBall.measurableSet.preimage measurable_snd)
        measurable_snd measurable_const).subtype_mk
  let c : C(K, Plane) :=
    ⟨fun (p : unitInterval × B) => Real.sqrt (t - s) • b p.1 - (p.2 : Plane),
      by
        have hleft : Continuous (fun p : unitInterval × B => b p.1) :=
          b.continuous.comp continuous_fst
        have hright : Continuous (fun p : unitInterval × B => (p.2 : Plane)) :=
          continuous_subtype_val.comp continuous_snd
        exact (hleft.const_smul (Real.sqrt (t - s))).sub hright⟩
  let A (z : Plane × Plane) : C(K, Plane) := endpointLinear R z + c
  have ha : ContDiff ℝ (⊤ : ℕ∞) A := (endpointLinear R).contDiff.add contDiff_const
  let φ := periodize l (rescale d η)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_periodize hl (contDiff_rescale η d) (fun _ => rescale_vanishes η hd)
  let G (z : Plane × Plane) : NoiseSpace l :=
    Real.sqrt v • evaluate (μ := spaceTimeMeasure l) hS hμS hq
      ((⟨φ, hφ.continuous⟩ : C(Plane, ℝ)).comp (A z))
  have hg : ContDiff ℝ (⊤ : ℕ∞) G :=
    ((evaluate (μ := spaceTimeMeasure l) hS hμS hq).contDiff.comp
      ((contDiff_superposition hφ).comp ha)).const_smul (Real.sqrt v)
  apply hg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z₀ zero_lt_one] with z hz
  have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
    rw [mem_ball, dist_eq_norm] at hz
    have ht := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at ht
    linarith
  let X := bridgePath s t z.1 z.2 b
  have hX (r : ℝ) : ‖X r‖ ≤ 3 * (‖z₀‖ + 1) + Real.sqrt (t - s) * ‖b‖ := by
    change ‖z.1 + (θ r : ℝ) • (z.2 - z.1) + Real.sqrt (t - s) • b (θ r)‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add ((endpoint_norm z (θ r)).trans
      (mul_le_mul_of_nonneg_left hzn (by norm_num)))
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm b (θ r)) (Real.sqrt_nonneg _))
  apply Lp.ext
  have hcell : ∀ᵐ p ∂spaceTimeMeasure l, p.2 ∈ cell l := by
    exact (ae_restrict_mem (MeasurableSet.univ.prod (KPZ.Maps.measurableSet_cell l))).mono fun _
      hp => hp.2
  filter_upwards [ae_profile_eq η hd hv hl hI hm X, ae_evaluate (μ := spaceTimeMeasure l) hS hμS hq
    ((⟨φ, hφ.continuous⟩ : C(Plane, ℝ)).comp (A z)),
    Lp.coeFn_smul (Real.sqrt v) (evaluate (μ := spaceTimeMeasure l) hS hμS hq
      ((⟨φ, hφ.continuous⟩ : C(Plane, ℝ)).comp (A z))), hcell] with p hp hval hsm hcellp
  change pathProfile η d v l I X p = G z p
  dsimp only [G]
  rw [hp, hsm, Pi.smul_apply, smul_eq_mul, hval]
  by_cases hpi : p.1 ∈ I
  · by_cases hpy : p.2 ∈ B
    · have hpS : p ∈ S := ⟨hpi, hpy⟩
      have he : A z (q p) = X p.1 - p.2 := by
        change endpointLinear R z (q p) + (Real.sqrt (t - s) • b (θ p.1) - y p) =
          (z.1 + (θ p.1 : ℝ) • (z.2 - z.1) + Real.sqrt (t - s) • b (θ p.1)) - p.2
        rw [endpointLinear_apply (R := R), show y p = p.2 from ite_eq_left hpy]
        change z.1 + (θ p.1 : ℝ) • (z.2 - z.1) + (Real.sqrt (t - s) • b (θ p.1) - p.2) = _
        rw [add_sub_assoc]
      simp only [pathProfileFun, indicator_of_mem hpi, indicator_of_mem hpS, Pi.one_apply,
        mul_one, Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, he, φ]
    · have hpS : p ∉ S := fun hpS => hpy hpS.2
      have htop : l = ⊤ := by
        by_contra hn
        apply hpy
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (KPZ.norm_le_of_mem_cell hl hn _ hcellp).trans (le_add_of_nonneg_right (by
          positivity))
      have hd' : d / 8 < ‖X p.1 - p.2‖ := by
        have hnorm : R < ‖p.2‖ := by
          simpa only [B, mem_closedBall, dist_zero_right, not_le] using hpy
        have ht := norm_sub_le (X p.1) (X p.1 - p.2)
        rw [sub_sub_cancel] at ht
        have hh := hX p.1
        dsimp only [R] at hnorm
        linarith only [hnorm, ht, hh, ENNReal.toReal_nonneg (a := l)]
      simp only [pathProfileFun, indicator_of_mem hpi, indicator_of_notMem hpS, Pi.one_apply,
        mul_one, htop, periodize_top, rescale_vanishes η hd hd', mul_zero]
  · have hpS : p ∉ S := fun hpS => hpi hpS.1
    simp only [pathProfileFun, indicator_of_notMem hpi, indicator_of_notMem hpS, mul_zero, zero_mul]

end KPZ.Foundations.Profile
