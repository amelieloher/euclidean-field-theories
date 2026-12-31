module

public import SigmaModel.Statements.Cal.ForwardSteps
public import SigmaModel.Proofs.Compact.Transfer.Penalty
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The density of one noisy observation

Given the fine field, the observations are independent, each with the density `noiseDens` around
the normalized block mean. The density is bounded and Lipschitz in the mean and the observation,
uniformly in bounded strength. Used for `CalRestrictedLipschitz` (P2:L4806–4807).
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.CalRestrictedLipschitz

/-- The radial profile of the noise density. -/
@[expose] noncomputable def noiseProfile (t : Tests) (b s : ℝ) : ℝ :=
  Real.exp (-b * (s ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) s)) * t.noiseCut.f s

/-- The normalizer of the noise density around `e`. -/
@[expose] noncomputable def noiseZ (n : ℕ) (t : Tests) (b : ℝ) (e : Amb n) : ℝ :=
  ∫ w : Sph n, noiseProfile t b ‖(w : Amb n) - e‖ ∂sphUnif n

/-- The density of one observation around the unit vector `e`. -/
@[expose] noncomputable def noiseDens {n : ℕ} (t : Tests) (b : ℝ) (e : Amb n) (w : Sph n) : ℝ :=
  noiseProfile t b ‖(w : Amb n) - e‖ / noiseZ n t b e

private theorem continuous_exponent (t : Tests) :
    Continuous (fun s : ℝ => s ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) s) := by
  refine ((continuous_id.pow 2).div_const 2).add (continuous_const.mul ?_)
  have hg := growth_continuous t.penProfile
  unfold Tests.B penalty
  exact (intervalIntegral.continuous_primitive (fun a b =>
    ((hg.comp (continuous_id.div_const _)).sub continuous_const).intervalIntegrable a b) 0).comp
      ((continuous_id.pow 2).div_const 2)

theorem continuous_noiseProfile (t : Tests) (b : ℝ) : Continuous (noiseProfile t b) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_exponent t))).mul
    t.noiseCut.smooth.continuous

theorem noiseProfile_mem {t : Tests} (ht : t.Valid) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    0 ≤ noiseProfile t b s ∧ noiseProfile t b s ≤ 1 := by
  obtain ⟨hh, -, hζ, -, -, -, -, -, -, -, -, -, -, hδ, -⟩ := ht
  have hE : 0 ≤ s ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) s :=
    add_nonneg (by positivity) (mul_nonneg hζ.le (t.penalty_nonneg (mul_pos hh hδ) hs))
  have h1 : Real.exp (-b * (s ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) s)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hb hE)
  exact ⟨mul_nonneg (Real.exp_pos _).le (t.noiseCut.bounds s).1,
    (mul_le_mul h1 (t.noiseCut.bounds s).2 (t.noiseCut.bounds s).1 zero_le_one).trans_eq
      (mul_one 1)⟩

private theorem exp_neg_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hab
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), h2]
    have h5 : Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) := by
      refine mul_le_mul h4 (by linarith) ?_ zero_le_one
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hab)))
    linarith
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact key y x hy h

/-- The profile is Lipschitz on the range of chords, uniformly in bounded strength. -/
private theorem exists_profile_lipschitz {t : Tests} (ht : t.Valid) {Bmax : ℝ} (hB : 0 ≤ Bmax) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b ∈ Icc (0 : ℝ) Bmax, ∀ s ∈ Icc (0 : ℝ) 2, ∀ s' ∈ Icc (0 : ℝ) 2,
      |noiseProfile t b s - noiseProfile t b s'| ≤ L * |s - s'| := by
  have htv := ht
  obtain ⟨hh, -, hζ, -, -, -, -, -, -, -, -, -, -, hδ, -⟩ := htv
  have hc : 0 < t.h * t.δ := mul_pos hh hδ
  set G : ℝ → ℝ := fun v => growth (fun u => 1 - t.penProfile.f u) (v / (t.h * t.δ)) - 1 with hG
  have hGc : Continuous G :=
    ((growth_continuous t.penProfile).comp (continuous_id.div_const _)).sub continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hGc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_two))
  obtain ⟨K, hK⟩ := (t.noiseCut.smooth.contDiffOn (s := Icc (0 : ℝ) 2)).exists_lipschitzOnWith
    (by simp) (convex_Icc _ _) isCompact_Icc
  refine ⟨Bmax * (2 + t.ζ * (M * 2)) + K, by positivity, fun b hb s hs s' hs' => ?_⟩
  have hsq : |s ^ 2 / 2 - s' ^ 2 / 2| ≤ 2 * |s - s'| := by
    have h1 : s ^ 2 / 2 - s' ^ 2 / 2 = (s - s') * ((s + s') / 2) := by ring
    rw [h1, abs_mul, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have hmem : ∀ u ∈ Icc (0 : ℝ) 2, u ^ 2 / 2 ∈ Icc (0 : ℝ) 2 := fun u hu =>
    ⟨by positivity, by nlinarith [hu.1, hu.2]⟩
  have hBs : |t.B (t.h * t.δ) s - t.B (t.h * t.δ) s'| ≤ M * (2 * |s - s'|) := by
    have hi : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => hGc.intervalIntegrable a b
    have h1 : t.B (t.h * t.δ) s - t.B (t.h * t.δ) s' = ∫ v in s' ^ 2 / 2..s ^ 2 / 2, G v :=
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
    rw [h1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun v hv => ?_).trans
      (mul_le_mul_of_nonneg_left hsq hM0)
    refine hM v ?_
    have h2 := uIoc_subset_uIcc hv
    exact (ordConnected_Icc.uIcc_subset (hmem s' hs') (hmem s hs)) h2
  set E : ℝ → ℝ := fun u => u ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) u with hE
  have hE0 : ∀ u, 0 ≤ u → 0 ≤ E u := fun u hu =>
    add_nonneg (by positivity) (mul_nonneg hζ.le (t.penalty_nonneg hc hu))
  have hEs : |E s - E s'| ≤ (2 + t.ζ * (M * 2)) * |s - s'| := by
    have h1 : E s - E s' = (s ^ 2 / 2 - s' ^ 2 / 2) +
        t.ζ * (t.B (t.h * t.δ) s - t.B (t.h * t.δ) s') := by
      simp only [hE]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hζ]
    refine (add_le_add hsq (mul_le_mul_of_nonneg_left hBs hζ.le)).trans_eq ?_
    ring
  have hcut : |t.noiseCut.f s - t.noiseCut.f s'| ≤ K * |s - s'| := by
    have h1 := hK.dist_le_mul s hs s' hs'
    rwa [Real.dist_eq, Real.dist_eq] at h1
  have hexp : ∀ u, 0 ≤ u → 0 ≤ b * E u := fun u hu => mul_nonneg hb.1 (hE0 u hu)
  have hee : |Real.exp (-b * E s) - Real.exp (-b * E s')| ≤
      Bmax * (2 + t.ζ * (M * 2)) * |s - s'| := by
    rw [neg_mul, neg_mul]
    refine (exp_neg_sub (hexp s hs.1) (hexp s' hs'.1)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hb.1, mul_assoc]
    exact mul_le_mul hb.2 hEs (abs_nonneg _) hB
  have h1 : noiseProfile t b s - noiseProfile t b s' =
      (Real.exp (-b * E s) - Real.exp (-b * E s')) * t.noiseCut.f s +
        Real.exp (-b * E s') * (t.noiseCut.f s - t.noiseCut.f s') := by
    simp only [noiseProfile, hE]
    ring
  rw [h1, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (t.noiseCut.bounds s).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (t.noiseCut.bounds s).2).trans hee
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (-b * E s') ≤ 1 := by
      rw [neg_mul]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hexp s' hs'.1))
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans hcut

private theorem chord_range {n : ℕ} (w : Sph n) {e : Amb n} (he : ‖e‖ = 1) :
    ‖(w : Amb n) - e‖ ∈ Icc (0 : ℝ) 2 := by
  refine ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩
  rw [norm_eq_of_mem_sphere, he]
  norm_num

/-- The noise density is positive at its centre. -/
theorem noiseProfile_pos_of_le {t : Tests} {b s : ℝ} (hs : s ≤ t.ν₀) :
    0 < noiseProfile t b s := by
  unfold noiseProfile
  rw [t.noiseCut.one s hs, mul_one]
  exact Real.exp_pos _

/-- **Bounds of the noise density**, uniform in bounded strength. -/
theorem exists_noise_bounds {n : ℕ} (hn : 3 ≤ n) {t : Tests} (ht : t.Valid) {Bmax : ℝ}
    (hB : 0 ≤ Bmax) :
    ∃ Mρ Lρ : ℝ, 0 ≤ Mρ ∧ 0 ≤ Lρ ∧ ∀ b ∈ Icc (0 : ℝ) Bmax, ∀ e : Amb n, ‖e‖ = 1 →
      0 < noiseZ n t b e ∧ (∀ w, 0 ≤ noiseDens t b e w ∧ noiseDens t b e w ≤ Mρ) ∧
      ∀ e' : Amb n, ‖e'‖ = 1 → ∀ w w' : Sph n,
        |noiseDens t b e w - noiseDens t b e' w'| ≤
          Lρ * (‖e - e'‖ + ‖(w : Amb n) - w'‖) := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  obtain ⟨L, hL0, hL⟩ := exists_profile_lipschitz ht hB
  have hν : 0 < t.ν₀ := ht.2.2.2.2.2.2.1
  have hint : ∀ (b : ℝ) (e : Amb n),
      Integrable (fun w : Sph n => noiseProfile t b ‖(w : Amb n) - e‖) (sphUnif n) := by
    intro b e
    exact ((continuous_noiseProfile t b).comp
      (continuous_subtype_val.sub continuous_const).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hZlip : ∀ b ∈ Icc (0 : ℝ) Bmax, ∀ e e' : Amb n, ‖e‖ = 1 → ‖e'‖ = 1 →
      |noiseZ n t b e - noiseZ n t b e'| ≤ L * ‖e - e'‖ := by
    intro b hb e e' he he'
    unfold noiseZ
    rw [← integral_sub (hint b e) (hint b e'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := L * ‖e - e'‖)
      (Filter.Eventually.of_forall fun w => ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    refine (hL b hb _ (chord_range w he) _ (chord_range w he')).trans
      (mul_le_mul_of_nonneg_left ?_ hL0)
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have hZpos : ∀ b ∈ Icc (0 : ℝ) Bmax, ∀ e : Amb n, ‖e‖ = 1 → 0 < noiseZ n t b e := by
    intro b hb e he
    refine integral_pos_of_integrable_nonneg_nonzero
      (x := (⟨e, by simpa using he⟩ : Sph n))
      ((continuous_noiseProfile t b).comp (continuous_subtype_val.sub continuous_const).norm)
      (hint b e) (fun w => (noiseProfile_mem ht hb.1 (norm_nonneg _)).1) ?_
    refine (noiseProfile_pos_of_le ?_).ne'
    change ‖e - e‖ ≤ t.ν₀
    rw [sub_self, norm_zero]
    exact hν.le
  have hBmem : Bmax ∈ Icc (0 : ℝ) Bmax := right_mem_Icc.mpr hB
  obtain ⟨z, hz, hzle⟩ : ∃ z : ℝ, 0 < z ∧ ∀ e : Amb n, ‖e‖ = 1 → z ≤ noiseZ n t Bmax e := by
    have hne : (Metric.sphere (0 : Amb n) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
      simp
    have hc : ContinuousOn (noiseZ n t Bmax) (Metric.sphere (0 : Amb n) 1) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun e he e' he' => ?_).continuousOn
      rw [mem_sphere_zero_iff_norm] at he he'
      rw [Real.dist_eq, dist_eq_norm]
      exact hZlip Bmax hBmem e e' he he'
    obtain ⟨e₀, he₀, hmin⟩ := (isCompact_sphere (0 : Amb n) 1).exists_isMinOn hne hc
    rw [mem_sphere_zero_iff_norm] at he₀
    exact ⟨noiseZ n t Bmax e₀, hZpos Bmax hBmem e₀ he₀, fun e he =>
      hmin (mem_sphere_zero_iff_norm.mpr he)⟩
  have hZlow : ∀ b ∈ Icc (0 : ℝ) Bmax, ∀ e : Amb n, ‖e‖ = 1 → z ≤ noiseZ n t b e := by
    intro b hb e he
    refine (hzle e he).trans (integral_mono (hint Bmax e) (hint b e) fun w => ?_)
    have h0 : 0 ≤ ‖(w : Amb n) - e‖ := norm_nonneg _
    obtain ⟨hh, -, hζ, -, -, -, -, -, -, -, -, -, -, hδ, -⟩ := ht
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (t.noiseCut.bounds _).1
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hb.2 (add_nonneg (by positivity)
      (mul_nonneg hζ.le (t.penalty_nonneg (mul_pos hh hδ) h0))))
  refine ⟨z⁻¹, L / z + L / z ^ 2, inv_nonneg.mpr hz.le, by positivity, fun b hb e he => ?_⟩
  have hZe := hZlow b hb e he
  refine ⟨hZpos b hb e he, fun w => ?_, fun e' he' w w' => ?_⟩
  · have h1 := noiseProfile_mem ht hb.1 (norm_nonneg ((w : Amb n) - e))
    refine ⟨div_nonneg h1.1 (hz.le.trans hZe), ?_⟩
    unfold noiseDens
    rw [inv_eq_one_div]
    exact div_le_div₀ zero_le_one h1.2 hz hZe
  have hZe' := hZlow b hb e' he'
  have hZ0 : 0 < noiseZ n t b e := hz.trans_le hZe
  have hZ0' : 0 < noiseZ n t b e' := hz.trans_le hZe'
  unfold noiseDens
  set f := noiseProfile t b ‖(w : Amb n) - e‖ with hf
  set f' := noiseProfile t b ‖(w' : Amb n) - e'‖ with hf'
  set Z := noiseZ n t b e with hZdef
  set Z' := noiseZ n t b e' with hZdef'
  have hff : |f - f'| ≤ L * (‖e - e'‖ + ‖(w : Amb n) - w'‖) := by
    refine (hL b hb _ (chord_range w he) _ (chord_range w' he')).trans
      (mul_le_mul_of_nonneg_left ?_ hL0)
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h1 : (w : Amb n) - e - ((w' : Amb n) - e') = ((w : Amb n) - w') - (e - e') := by abel
    rw [h1, add_comm (‖e - e'‖)]
    exact norm_sub_le _ _
  have hf'1 := noiseProfile_mem ht hb.1 (norm_nonneg ((w' : Amb n) - e'))
  have hsplit : f / Z - f' / Z' = (f - f') / Z + f' * (Z' - Z) / (Z * Z') := by
    field_simp
    ring
  have h1 : |(f - f') / Z| ≤ L / z * (‖e - e'‖ + ‖(w : Amb n) - w'‖) := by
    rw [abs_div, abs_of_pos hZ0, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hff hz hZe
  have h2 : |f' * (Z' - Z) / (Z * Z')| ≤ L / z ^ 2 * (‖e - e'‖ + ‖(w : Amb n) - w'‖) := by
    rw [abs_div, abs_mul, abs_of_nonneg hf'1.1, abs_of_pos (mul_pos hZ0 hZ0'),
      div_mul_eq_mul_div, sq]
    refine div_le_div₀ (by positivity) ?_ (mul_pos hz hz)
      (mul_le_mul hZe hZe' hz.le hZ0.le)
    have h3 : |Z' - Z| ≤ L * (‖e - e'‖ + ‖(w : Amb n) - w'‖) := by
      rw [abs_sub_comm]
      exact (hZlip b hb e e' he he').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hL0)
    exact (mul_le_of_le_one_left (abs_nonneg _) hf'1.2).trans h3
  rw [hsplit, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### The law of the observations given the fine field -/

theorem norm_hat_of_ne {n : ℕ} {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Normalizing a density which is a positive multiple of a probability density. -/
private theorem normalize_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w f : α → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1) {c : ℝ}
    (hc : 0 < c) (hw : ∀ x, w x = c * f x) :
    SigmaModel.normalize (μ.withDensity fun x => ENNReal.ofReal (w x)) =
      μ.withDensity fun x => ENNReal.ofReal (f x) := by
  have he : (fun x => ENNReal.ofReal (w x)) =
      ENNReal.ofReal c • fun x => ENNReal.ofReal (f x) := by
    funext x
    rw [hw, ENNReal.ofReal_mul hc.le]
    rfl
  have h2 : μ.withDensity (fun x => ENNReal.ofReal (w x)) =
      ENNReal.ofReal c • μ.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [he]
    exact withDensity_smul' _ _ ENNReal.ofReal_ne_top
  have h3 : (μ.withDensity fun x => ENNReal.ofReal (f x)) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf0), h1,
      ENNReal.ofReal_one]
  unfold SigmaModel.normalize
  rw [h2, Measure.smul_apply, h3, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_smul]

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests} {U : Config g.X n → ℝ}
  {Sc : Config g.Y n → Config g.X n} {θ : ℝ} {a : Allocation g}

omit [LinearOrder g.TestLabel] in
/-- The mean of a field of the chart does not vanish. -/
theorem mean_ne_zero (hobs : ObservationStep g d φ t U Sc θ a) {v : Config g.X n}
    (hv : v ∈ chart t.τ) (y : g.Y) : g.mean φ v y ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, hmean, -⟩ := hobs
  intro h
  have := hmean v hv y
  rw [h, norm_zero] at this
  norm_num at this

omit [LinearOrder g.TestLabel] in
/-- **The observations are independent given the fine field.** -/
theorem noiseLaw_eq (hobs : ObservationStep g d φ t U Sc θ a) {v : Config g.X n}
    (hv : v ∈ chart t.τ)
    (hZ : ∀ y, 0 < noiseZ n t d.b (hat (g.mean φ v y))) (hn : 0 < n)
    (h0 : ∀ y w, 0 ≤ noiseDens t d.b (hat (g.mean φ v y)) w) :
    Cal.noiseLaw d v = (productUnif g.Y n).withDensity fun V =>
      ENNReal.ofReal (∏ y, noiseDens t d.b (hat (g.mean φ v y)) (V y)) := by
  classical
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  obtain ⟨-, -, -, hchart, -, -, henergy, -, -, hcut, -⟩ := hobs
  set f : g.Y → Sph n → ℝ := fun y w => noiseDens t d.b (hat (g.mean φ v y)) w with hf
  have hfc : ∀ y, Continuous (f y) := fun y =>
    ((continuous_noiseProfile t d.b).comp
      (continuous_subtype_val.sub continuous_const).norm).div_const _
  have hfi : ∀ y, Integrable (f y) (sphUnif n) := fun y =>
    (hfc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf1 : ∀ y, ∫ w, f y w ∂sphUnif n = 1 := by
    intro y
    simp only [hf, noiseDens]
    rw [integral_div]
    exact div_self (hZ y).ne'
  have hprodi : Integrable (fun V : Config g.Y n => ∏ y, f y (V y)) (productUnif g.Y n) :=
    Integrable.fintype_prod hfi
  have hprod1 : ∫ V, ∏ y, f y (V y) ∂productUnif g.Y n = 1 := by
    unfold productUnif
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun y _ => hf1 y
  unfold Cal.noiseLaw
  refine normalize_withDensity _ _ _ hprodi (fun V => Finset.prod_nonneg fun y _ => h0 y (V y))
    hprod1 (c := Real.exp (-d.b * (U v + t.V v)) *
      ∏ y, noiseZ n t d.b (hat (g.mean φ v y)))
    (mul_pos (Real.exp_pos _) (Finset.prod_pos fun y _ => hZ y)) fun V => ?_
  have hmem : ((v, V) : State g.X g.Y n) ∈ d.chart := by
    rw [hchart]
    exact hv
  rw [ite_eq_left hmem, henergy _ hmem]
  have hc : ∀ y, d.cutoff (Sum.inr y) (v, V) = t.noiseCut.f (g.noiseChord φ v V y) :=
    fun y => hcut y _ hmem
  simp only [hc]
  have hsplit : -d.b * g.Aincoming φ t U (v, V) =
      -d.b * (U v + t.V v) + ∑ y, -d.b * (g.noiseChord φ v V y ^ 2 / 2 +
        t.ζ * t.B (t.h * t.δ) (g.noiseChord φ v V y)) := by
    unfold Grid.Aincoming Grid.Wzero Grid.Nzero
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, Real.exp_add, Real.exp_sum, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun y _ => ?_
  have hz := (hZ y).ne'
  simp only [noiseDens, noiseProfile, Grid.noiseChord] at hz ⊢
  field_simp

end SigmaModel.CalRestrictedLipschitz
