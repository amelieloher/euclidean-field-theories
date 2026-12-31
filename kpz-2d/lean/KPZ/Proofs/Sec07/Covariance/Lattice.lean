module

public import KPZ.Defs.MatrixMeasurements
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Quadrature on the angular-frequency lattice of Lemma 7.3. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Covariance

@[expose] public def grid (h : ℝ) (m : Fin 2 → ℤ) : Plane :=
  h • WithLp.toLp 2 (fun i => (m i : ℝ))

private def tile (h : ℝ) (m : Fin 2 → ℤ) : Set Plane :=
  {x | ∀ i, x i ∈ Ico (h * m i) (h * (m i + 1))}

private theorem tile_measurable (h : ℝ) (m : Fin 2 → ℤ) : MeasurableSet (tile h m) := by
  have he : tile h m = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹'
      Ico (h * m i) (h * (m i + 1)) := by ext x; simp [tile]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private theorem tile_mem_iff {h : ℝ} (hh : 0 < h) (m : Fin 2 → ℤ) (x : Plane) :
    x ∈ tile h m ↔ m = fun i => ⌊x i / h⌋ := by
  constructor
  · intro hx
    funext i
    exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr (by simpa [mul_comm] using (hx i).1),
      (div_lt_iff₀ hh).mpr (by simpa [mul_comm] using (hx i).2)⟩).symm
  · rintro rfl i
    exact ⟨by simpa [mul_comm] using (le_div_iff₀ hh).mp (Int.floor_le (x i / h)),
      by simpa [mul_comm] using (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i / h))⟩

private theorem tile_union {h : ℝ} (hh : 0 < h) : (⋃ m, tile h m) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨_, (tile_mem_iff hh _ x).2 rfl⟩

private theorem tile_disjoint {h : ℝ} (hh : 0 < h) :
    Pairwise (fun m n => Disjoint (tile h m) (tile h n)) := by
  intro m n hmn
  apply disjoint_left.2
  intro x hm hn
  exact hmn (((tile_mem_iff hh m x).1 hm).trans ((tile_mem_iff hh n x).1 hn).symm)

private theorem tile_volume {h : ℝ} (hh : 0 < h) (m : Fin 2 → ℤ) :
    volume (tile h m) = ENNReal.ofReal (h ^ 2) := by
  let B : Set (Fin 2 → ℝ) :=
    univ.pi (fun i => Ico (h * m i) (h * (m i + 1)))
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have he : tile h m = (WithLp.ofLp (p := 2)) ⁻¹' B := by ext x; simp [tile, B]
  rw [he]
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hB.nullMeasurableSet, volume_pi,
    Measure.pi_pi]
  have hi (i : Fin 2) : h * ((m i : ℝ) + 1) - h * m i = h := by ring
  simp only [Real.volume_Ico, hi, Fin.prod_univ_two, ← ENNReal.ofReal_mul hh.le, pow_two]

private theorem tile_dist {h : ℝ} (hh : 0 < h) {m : Fin 2 → ℤ} {x : Plane}
    (hx : x ∈ tile h m) : ‖x - grid h m‖ ≤ 2 * h := by
  have hc (i : Fin 2) : |(x - grid h m) i| ≤ h := by
    change |x i - h * m i| ≤ h
    rw [abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
    linarith [(hx i).2]
  have hsq i := pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  simp only [sq_abs] at hsq
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith only [hsq 0, hsq 1, sq_nonneg h]

@[expose] public def planeEnvelope (x : Plane) : ℝ := ((1 + ‖x‖) ^ 3)⁻¹

public theorem planeEnvelope_integrable : Integrable planeEnvelope := by
  have hi := integrable_one_add_norm (μ := (volume : Measure Plane)) (r := (3 : ℝ))
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(3 : ℝ)) = _
  rw [planeEnvelope, Real.rpow_neg (by positivity)]
  norm_num

public theorem planeEnvelope_nonneg (x : Plane) : 0 ≤ planeEnvelope x := by
  unfold planeEnvelope
  positivity

private theorem envelope_comparison {h : ℝ} (hh : 0 < h) (h8 : h ≤ 8)
    {m : Fin 2 → ℤ} {x : Plane} (hx : x ∈ tile h m) :
    planeEnvelope (grid h m) ≤ 17 ^ 3 * planeEnvelope x := by
  have hd := tile_dist hh hx
  have ht := norm_add_le (x - grid h m) (grid h m)
  rw [sub_add_cancel] at ht
  have hc : 1 + ‖x‖ ≤ 17 * (1 + ‖grid h m‖) := by
    linarith only [hd, ht, h8, norm_nonneg (grid h m)]
  unfold planeEnvelope
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hc 3

private theorem tile_integral_const {h : ℝ} (hh : 0 < h) (m : Fin 2 → ℤ) (c : ℝ) :
    (∫ _ in tile h m, c) = h ^ 2 * c := by
  simp [measureReal_def, tile_volume hh, ENNReal.toReal_ofReal (sq_nonneg h)]

public theorem grid_envelope {h : ℝ} (hh : 0 < h) (h8 : h ≤ 8) :
    Summable (fun m => planeEnvelope (grid h m)) ∧
    h ^ 2 * (∑' m, planeEnvelope (grid h m)) ≤ 17 ^ 3 * ∫ x, planeEnvelope x := by
  let b (m : Fin 2 → ℤ) := ∫ x in tile h m, 17 ^ 3 * planeEnvelope x
  have hi := planeEnvelope_integrable.const_mul (17 ^ 3)
  have hb : HasSum b (∫ x, 17 ^ 3 * planeEnvelope x) := by
    have := hasSum_integral_iUnion (tile_measurable h) (tile_disjoint hh)
      (hi.integrableOn (s := ⋃ m, tile h m))
    simpa only [tile_union hh, Measure.restrict_univ] using this
  have hle (m : Fin 2 → ℤ) : h ^ 2 * planeEnvelope (grid h m) ≤ b m := by
    rw [← tile_integral_const hh]
    have hfin : volume (tile h m) ≠ ⊤ := by rw [tile_volume hh]; simp
    exact setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn (tile_measurable h m)
      (fun x hx => envelope_comparison hh h8 hx)
  have hsum : Summable (fun m => h ^ 2 * planeEnvelope (grid h m)) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (sq_nonneg h) (planeEnvelope_nonneg _))
      hle hb.summable
  have hs : Summable (fun m => planeEnvelope (grid h m)) := by
    exact (summable_mul_left_iff (pow_ne_zero _ hh.ne')).1 hsum
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left, ← integral_const_mul, ← hb.tsum_eq]
  exact hsum.tsum_le_tsum hle hb.summable

public theorem grid_quadrature {h : ℝ} (hh : 0 < h) (h8 : h ≤ 8)
    {f : Plane → ℝ} (hf : Integrable f) {A B : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * planeEnvelope x)
    (hB : ∀ x y, ‖x - y‖ ≤ 2 * h → ‖f x - f y‖ ≤ B * h * planeEnvelope x) :
    ‖h ^ 2 * (∑' m, f (grid h m)) - ∫ x, f x‖ ≤ B * h * ∫ x, planeEnvelope x := by
  have hsum : Summable (fun m => f (grid h m)) :=
    Summable.of_norm_bounded ((grid_envelope hh h8).1.mul_left A) fun m => hA _
  let b (m : Fin 2 → ℤ) := ∫ x in tile h m, f x
  have hb : HasSum b (∫ x, f x) := by
    have := hasSum_integral_iUnion (tile_measurable h) (tile_disjoint hh)
      (hf.integrableOn (s := ⋃ m, tile h m))
    simpa only [tile_union hh, Measure.restrict_univ] using this
  let H (m : Fin 2 → ℤ) := ∫ x in tile h m, B * h * planeEnvelope x
  have hH := planeEnvelope_integrable.const_mul (B * h)
  have hHs : HasSum H (∫ x, B * h * planeEnvelope x) := by
    have := hasSum_integral_iUnion (tile_measurable h) (tile_disjoint hh)
      (hH.integrableOn (s := ⋃ m, tile h m))
    simpa only [tile_union hh, Measure.restrict_univ] using this
  have hle (m : Fin 2 → ℤ) : ‖h ^ 2 * f (grid h m) - b m‖ ≤ H m := by
    have hc : IntegrableOn (fun _ : Plane => f (grid h m)) (tile h m) :=
      integrableOn_const (by rw [tile_volume hh]; simp)
    rw [norm_sub_rev, ← tile_integral_const hh, ← integral_sub hf.integrableOn hc]
    exact (norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_on (hf.integrableOn.sub hc).norm hH.integrableOn (tile_measurable h m)
        fun x hx => hB x _ (tile_dist hh hx)
  rw [← integral_const_mul, ← hHs.tsum_eq, ← hb.tsum_eq, ← tsum_mul_left,
    ← (hsum.mul_left (h ^ 2)).tsum_sub hb.summable]
  have hs : Summable (fun m => ‖h ^ 2 * f (grid h m) - b m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hHs.summable
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hHs.summable)

end KPZ.Covariance
