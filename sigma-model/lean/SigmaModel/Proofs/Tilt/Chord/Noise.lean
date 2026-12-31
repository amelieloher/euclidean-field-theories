module

public import SigmaModel.Statements.Tilt.Chord
import SigmaModel.Proofs.Cal.RestrictedCoupling.NoiseObservation
import SigmaModel.Proofs.Geom.ShortRotation.CutoffSphereNoiseMoment
import SigmaModel.Proofs.Prob.Score.Density

/-! The actual observation noise moment `TiltChordNoise`, P2:L5594 and P2:L5598–5603. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltChordNoise

open CalRestrictedCoupling Compact

private theorem noiseLaw_eq_product {n : ℕ} {g : Grid} (hn : 0 < n) (φ : ℝ → ℝ)
    {t : Tests} (ht : t.Valid) {B : ℝ} (hB : 0 ≤ B) (v : Config g.X n)
    (hv : ∀ y, g.mean φ v y ≠ 0) :
    g.noiseLaw φ t B v = Measure.pi (fun y => normalize (siteMeasure g φ t B y v)) := by
  have (y : g.Y) : IsFiniteMeasure (siteMeasure g φ t B y v) :=
    isFiniteMeasure_siteMeasure hn φ ht hB y v
  rw [EntropyExterior.normalize_pi _ (fun y => siteMeasure_ne_zero g hn φ ht B y v (hv y)),
    pi_siteMeasure hn φ ht hB v, Grid.noiseLaw]
  simp only [noiseDensity_eq]

private theorem observation_marginals {n : ℕ} {g : Grid} (hn : 0 < n) (φ : ℝ → ℝ)
    {t : Tests} (ht : t.Valid) {B : ℝ} (hB : 0 ≤ B) (v : Config g.X n)
    (hv : ∀ y, g.mean φ v y ≠ 0) :
    IsProbabilityMeasure (g.noiseLaw φ t B v) ∧
      ∀ y, MeasurePreserving (fun w => w y) (g.noiseLaw φ t B v)
        (normalize (siteMeasure g φ t B y v)) := by
  have (y : g.Y) : IsFiniteMeasure (siteMeasure g φ t B y v) :=
    isFiniteMeasure_siteMeasure hn φ ht hB y v
  have (y : g.Y) : IsProbabilityMeasure (normalize (siteMeasure g φ t B y v)) :=
    isProbabilityMeasure_normalize (siteMeasure_ne_zero g hn φ ht B y v (hv y))
      (measure_ne_top _ _)
  rw [noiseLaw_eq_product hn φ ht hB v hv]
  exact ⟨inferInstance, fun y => measurePreserving_eval _ y⟩

private noncomputable def cutoff (t : Tests) (B s : ℝ) : ℝ :=
  Real.exp (-B * (t.ζ * t.B (t.h * t.δ) s)) * t.noiseCut.f s

private theorem cutoff_properties {t : Tests} (ht : t.Valid) {B r : ℝ}
    (hB : 0 ≤ B) (hrν : r ≤ t.ν₀) (hrpen : r ≤ Real.sqrt (2 * (t.h * t.δ))) :
    Measurable (cutoff t B) ∧
      (∀ s, 0 ≤ cutoff t B s ∧ cutoff t B s ≤ 1) ∧
      ∀ s ∈ Set.Icc 0 r, cutoff t B s = 1 := by
  have hδ : 0 < t.δ := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscale : 0 < t.h * t.δ := mul_pos ht.1 hδ
  have hζ : 0 ≤ t.ζ := ht.2.2.1.le
  refine ⟨?_, ?_, ?_⟩
  · unfold cutoff
    exact ((measurable_const.mul
      (measurable_const.mul (penalty_smooth t _).continuous.measurable)).exp).mul
      t.noiseCut.smooth.continuous.measurable
  · intro s
    have hpen : 0 ≤ t.B (t.h * t.δ) s := penalty_nonneg t hscale
    have he : Real.exp (-B * (t.ζ * t.B (t.h * t.δ) s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB)
        (mul_nonneg hζ hpen))
    exact ⟨mul_nonneg (Real.exp_pos _).le (t.noiseCut.bounds s).1,
      (mul_le_mul_of_nonneg_right he (t.noiseCut.bounds s).1).trans
        (by simpa only [one_mul] using (t.noiseCut.bounds s).2)⟩
  · intro s hs
    have hsq : s ^ 2 / 2 ≤ t.h * t.δ := by
      have hle := (sq_le_sq₀ hs.1 (Real.sqrt_nonneg _)).mpr (hs.2.trans hrpen)
      rw [Real.sq_sqrt (by positivity)] at hle
      linarith
    simp only [cutoff, penalty_zero t hscale hsq, mul_zero, Real.exp_zero,
      t.noiseCut.one s (hs.2.trans hrν), mul_one]

private theorem siteWeight_eq_cutoff {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {y : g.Y}
    {v : Config g.X n} {u : Sph n} (hu : (u : Amb n) = hat (g.mean φ v y))
    (t : Tests) (B : ℝ) (w : Sph n) :
    siteWeight g φ t B y v w = Real.exp (-B * dist u w ^ 2 / 2) * cutoff t B (dist u w) := by
  rw [dist_comm u w, Subtype.dist_eq, dist_eq_norm, siteWeight, ← hu, cutoff]
  rw [mul_add, Real.exp_add, mul_assoc]
  congr 2
  ring

private theorem normalized_site_moment {n : ℕ} {g : Grid} (φ : ℝ → ℝ) (t : Tests)
    (B p : ℝ) (y : g.Y) (v : Config g.X n) (u : Sph n) :
    let f := siteWeight g φ t B y v
    let M := fun z : Sph n => dist u z ^ p
    let ν := normalize (siteMeasure g φ t B y v)
    Measurable f → Integrable (fun z => f z * M z) (sphUnif n) →
      Integrable M ν ∧ (∫ z, M z ∂ν) =
        (∫ z, f z * M z ∂sphUnif n) / (∫ z, f z ∂sphUnif n) := by
  intro f M ν hfm hI
  have hfn : ∀ z, 0 ≤ f z := siteWeight_nonneg g φ t B y v
  have hI' : Integrable (fun z => M z * f z) (sphUnif n) :=
    hI.congr (ae_of_all _ (fun z => mul_comm (f z) (M z)))
  constructor
  · change Integrable M (normalize ((sphUnif n).withDensity
      (fun z => ENNReal.ofReal (f z))))
    exact ProbScore.integrable_normalize_real_density (w := f) (f := M) hfm hfn hI'
  · change (∫ z, M z ∂normalize ((sphUnif n).withDensity
      (fun z => ENNReal.ofReal (f z)))) =
        (∫ z, f z * M z ∂sphUnif n) / (∫ z, f z ∂sphUnif n)
    rw [ProbScore.integral_normalize_real_density _ hfm hfn M]
    exact (div_eq_inv_mul (∫ z, f z * M z ∂sphUnif n) (∫ z, f z ∂sphUnif n)).symm

theorem proof : TiltChordNoise.Stmt := by
  intro n hn φ _ t ht
  have hn₀ : 0 < n := by omega
  have hν : 0 < t.ν₀ := ht.2.2.2.2.2.2.1
  have hδ : 0 < t.δ := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let r := min 1 (min t.ν₀ (Real.sqrt (2 * (t.h * t.δ))))
  have hrpen : 0 < Real.sqrt (2 * (t.h * t.δ)) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) (mul_pos ht.1 hδ))
  have hr : 0 < r := lt_min (by norm_num) (lt_min hν hrpen)
  refine ⟨max 1 (r ^ 2)⁻¹, le_max_left _ _, ?_⟩
  intro p hp
  obtain ⟨C, hC, hmoment⟩ := CutoffSphereNoiseMoment.proof n hn p r hp hr (min_le_left _ _)
  refine ⟨C, hC, ?_⟩
  intro g _ B hB₀ v hv μ
  have hB : 0 ≤ B := zero_le_one.trans ((le_max_left _ _).trans hB₀)
  have hB' : (r ^ 2)⁻¹ ≤ B := (le_max_right _ _).trans hB₀
  have hv₀ (y : g.Y) : g.mean φ v y ≠ 0 := norm_pos_iff.mp (by linarith [hv y])
  obtain ⟨hprob, hpres⟩ := observation_marginals hn₀ φ ht hB v hv₀
  refine ⟨hprob, fun y => ?_⟩
  let u : Sph n := ⟨hat (g.mean φ v y), by
    rw [Metric.mem_sphere, dist_zero_right, hat, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv₀ y))]⟩
  have hu : (u : Amb n) = hat (g.mean φ v y) := rfl
  obtain ⟨hχm, hχb, hχ₁⟩ := cutoff_properties ht hB
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, hfg, _, hle⟩ := hmoment B hB' (cutoff t B) hχm hχb hχ₁ u
  have hff : siteWeight g φ t B y v =
      fun z => Real.exp (-B * dist u z ^ 2 / 2) * cutoff t B (dist u z) :=
    funext (siteWeight_eq_cutoff hu t B)
  have hd : Continuous (fun z : Sph n => dist u z) := continuous_const.dist continuous_id
  have hsw : Measurable (siteWeight g φ t B y v) := by
    rw [hff]
    exact (((measurable_const.mul (hd.measurable.pow_const 2)).div_const 2).exp).mul
      (hχm.comp hd.measurable)
  obtain ⟨hI, hratio⟩ := normalized_site_moment φ t B p y v u hsw (by
    rw [hff]
    exact hfg)
  rw [hff] at hratio
  have hMm : Measurable (fun z : Sph n => dist u z ^ p) :=
    ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp
      (continuous_const.dist continuous_id)).measurable
  have hch (w : Config g.Y n) : g.noiseChord φ v w y = dist u (w y) := by
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm, Grid.noiseChord, hu]
  simp only [hch]
  have hy := hpres y
  refine ⟨(hy.integrable_comp hMm.aestronglyMeasurable).mpr hI, ?_⟩
  rw [← integral_map hy.measurable.aemeasurable hMm.aestronglyMeasurable,
    hy.map_eq, hratio]
  exact hle

end SigmaModel.TiltChordNoise
