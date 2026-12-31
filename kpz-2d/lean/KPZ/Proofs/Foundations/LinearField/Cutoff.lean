module

public import KPZ.Proofs.Foundations.LinearField.Torus
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.PSeries
import KPZ.Proofs.Foundations.Maps.Torus

/-! The periodized mollifier and its rapidly summable Fourier coefficients. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

/-- The coefficient of the periodized cutoff, including its constant mode. -/
@[expose] public noncomputable def cutoffCoefficient (η : Mollifier) (d : ℝ)
    (l : ℝ≥0∞) (m : Fin 2 → ℤ) : ℝ :=
  (l.toReal ^ 2)⁻¹ * cosineTransform η (d • angularFrequency l m)

private theorem norm_coord_mul_le (l : ℝ≥0∞) (m : Fin 2 → ℤ) (i : Fin 2) :
    |2 * Real.pi / l.toReal| * |(m i : ℝ)| ≤ ‖angularFrequency l m‖ := by
  simpa only [Real.norm_eq_abs, angularFrequency, PiLp.smul_apply, smul_eq_mul, abs_mul]
    using PiLp.norm_apply_le (angularFrequency l m) i

public theorem frequency_norm_lower {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {m : Fin 2 → ℤ} (hm : m ≠ 0) : 2 * Real.pi / l.toReal ≤ ‖angularFrequency l m‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  have hi' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hpos : 0 < 2 * Real.pi / l.toReal := by positivity
  have hb := norm_coord_mul_le l m i
  rw [abs_of_pos hpos] at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_left hi' hpos.le]

private theorem summable_weight_int : Summable (fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hu : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hs : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2 hu
  constructor
  · exact hs.congr fun n => by
      simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [add_comm (n : ℝ) 1]
  · exact hs.congr fun n => by
      simp only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [add_comm (n : ℝ) 1]

private theorem weighted_cutoff_bound (η : Mollifier) {d : ℝ} (hd : 0 < d) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Plane, (1 + ‖k‖) ^ j * |cosineTransform η (d • k)| ≤ B := by
  obtain ⟨C, hC⟩ := mollifier_transform_decay η hd.ne' j
  obtain ⟨D, hD⟩ := mollifier_transform_decay η hd.ne' 0
  refine ⟨2 ^ j * max (max C D) 0, by positivity, fun k => ?_⟩
  have hCD : |cosineTransform η (d • k)| ≤ D := by simpa only [pow_zero, one_mul] using hD k
  by_cases hk : ‖k‖ ≤ 1
  · have hb : (1 + ‖k‖) ^ j ≤ (2 : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul hb (hCD.trans ((le_max_right C D).trans (le_max_left _ _)))
      (abs_nonneg _) (by positivity)
  · have hb : (1 + ‖k‖) ^ j ≤ (2 * ‖k‖) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hk]) _
    rw [mul_pow] at hb
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hC k).trans
        ((le_max_left C D).trans (le_max_left _ _))) (by positivity))

public theorem summable_cutoff (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (j : ℕ) :
    Summable (fun m => (1 + ‖angularFrequency l m‖) ^ j * |cutoffCoefficient η d l m|) := by
  let a := 2 * Real.pi / l.toReal
  have ha' := ENNReal.toReal_pos hl.ne' hlt.ne
  have ha : 0 < a := by dsimp only [a]; positivity
  let M := max 1 a⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hMa : 1 ≤ M * a := by
    calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
         _ ≤ M * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
  let w : ℤ → ℝ := fun m => ((1 + |(m : ℝ)|) ^ 2)⁻¹
  have hw : Summable (fun m : Fin 2 → ℤ => w (m 0) * w (m 1)) := by
    have hs : Summable (fun p : ℤ × ℤ => w p.1 * w p.2) :=
      summable_mul_of_summable_norm summable_weight_int.norm summable_weight_int.norm
    exact (finTwoArrowEquiv ℤ).summable_iff.mpr hs
  obtain ⟨B, hB, hbound⟩ := weighted_cutoff_bound η hd (j + 4)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    (hw.mul_left ((l.toReal ^ 2)⁻¹ * M ^ 4 * B))
  let k := angularFrequency l m
  have hcoord (i : Fin 2) : 1 + |(m i : ℝ)| ≤ M * (1 + ‖k‖) := by
    have hh := norm_coord_mul_le l m i
    change |a| * |(m i : ℝ)| ≤ ‖k‖ at hh
    rw [abs_of_pos ha] at hh
    have hi := mul_le_mul_of_nonneg_left hh ((zero_le_one : (0 : ℝ) ≤ 1).trans hM)
    have hmul := mul_le_mul_of_nonneg_right hMa (abs_nonneg (m i : ℝ))
    linarith only [hM, hi, hmul]
  let D := (1 + |(m 0 : ℝ)|) ^ 2 * (1 + |(m 1 : ℝ)|) ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hle : D ≤ M ^ 4 * (1 + ‖k‖) ^ 4 := by
    calc
      _ ≤ (M * (1 + ‖k‖)) ^ 2 * (M * (1 + ‖k‖)) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (hcoord 0) 2)
          (pow_le_pow_left₀ (by positivity) (hcoord 1) 2) (by positivity) (by positivity)
      _ = _ := by ring
  change (1 + ‖k‖) ^ j * |cutoffCoefficient η d l m| ≤ _ * (w (m 0) * w (m 1))
  rw [show w (m 0) * w (m 1) = D⁻¹ from (mul_inv _ _).symm, ← div_eq_mul_inv,
    le_div_iff₀ hD, cutoffCoefficient, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l.toReal ^ 2)⁻¹)]
  calc
    _ ≤ (1 + ‖k‖) ^ j * ((l.toReal ^ 2)⁻¹ * |cosineTransform η (d • k)|) *
        (M ^ 4 * (1 + ‖k‖) ^ 4) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (l.toReal ^ 2)⁻¹ * M ^ 4 * ((1 + ‖k‖) ^ (j + 4) * |cosineTransform η (d • k)|) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound k) (by positivity)

private theorem norm_lattice_sub_gt {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) {z : Plane} (hz : z ∈ lattice l) (hn : z ≠ 0) :
    1 / 8 < ‖x - z‖ := by
  have ha : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  obtain ⟨m, rfl⟩ := hz
  have hm : m ≠ 0 := by
    rintro rfl
    apply hn
    ext i
    simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hi' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hxi := hx i
  rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < l.toReal)] at hxi
  have hb := PiLp.norm_apply_le (x - l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))) i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs] at hb
  have ht := abs_sub (x i) (x i - l.toReal * (m i : ℝ))
  rw [sub_sub_cancel, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l.toReal)] at ht
  linarith only [ha, hxi, hb, ht, mul_le_mul_of_nonneg_left hi' (by linarith : 0 ≤ l.toReal)]

private theorem periodize_cutoff_on_cell (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {x : Plane} (hx : x ∈ cell l) :
    periodize l (rescale d η) x = rescale d η x := by
  let z : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
  unfold periodize
  rw [tsum_eq_single z]
  · change rescale d η (x - 0) = _
    rw [sub_zero]
  · intro β hβ
    have hh := norm_lattice_sub_gt hl hlt hx β.2 (fun h => hβ (Subtype.ext h))
    exact Profile.rescale_vanishes η hd (by linarith)

private theorem cutoff_support_cell (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) {x : Plane} (hx : x ∉ cell l) :
    rescale d η x = 0 := by
  apply Profile.rescale_vanishes η hd
  by_contra! h
  apply hx
  intro i
  have hb := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hb
  apply lt_of_lt_of_le _ hl
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  linarith

public theorem cutoff_fourier_series (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (x : Plane) :
    HasSum (fun m => (cutoffCoefficient η d l m : ℂ) * character (angularFrequency l m) x)
      (periodize l (rescale d η) x : ℂ) := by
  have hpos : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hcont := (Profile.contDiff_periodize hpos (Profile.contDiff_rescale η d)
    (fun _ => Profile.rescale_vanishes η hd)).continuous
  apply hasSum_character_of_summable hpos hlt (Complex.continuous_ofReal.comp hcont)
    (fun a ha y => congrArg Complex.ofReal (WeightAux.periodize_add_lattice l _ y ha))
  · apply Summable.of_norm
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using
      summable_cutoff η hd hpos hlt 0
  · intro m
    rw [cutoffCoefficient, Complex.ofReal_mul, ← cutoff_transform η hd]
    congr 1
    symm
    calc
      _ = ∫ y in cell l, (rescale d η y : ℂ) * character (-angularFrequency l m) y := by
        apply setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l)
        intro y hy
        change (periodize l (rescale d η) y : ℂ) * _ = _
        rw [periodize_cutoff_on_cell η hd hd₁ hl hlt hy]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [cutoff_support_cell η hd hd₁ hl hy, Complex.ofReal_zero, zero_mul])

end KPZ.Foundations.LinearField
