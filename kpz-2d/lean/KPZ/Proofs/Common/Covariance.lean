module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Covariance on product spaces and moment bounds for independent copies. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

@[expose] public noncomputable def meanFiberCovariance (μ : Measure E) (P : Measure Ω)
    (X Y : E × Ω → ℝ) : ℝ :=
  ∫ h, cov[fun ω => X (h, ω), fun ω => Y (h, ω); P] ∂μ

private theorem covariance_pair {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ q : Ω × Ω, (f q.1 - f q.2) * (g q.1 - g q.2) ∂(P.prod P)) =
      2 * cov[f, g; P] := by
  have hf₁ := hf.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have hf₂ := hf.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
  have hg₁ := hg.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have hg₂ := hg.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
  have hi₁ : Integrable (fun q : Ω × Ω => f q.1 * g q.1) (P.prod P) := hf₁.integrable_mul hg₁
  have hi₂ : Integrable (fun q : Ω × Ω => f q.1 * g q.2) (P.prod P) := hf₁.integrable_mul hg₂
  have hi₃ : Integrable (fun q : Ω × Ω => f q.2 * g q.1) (P.prod P) := hf₂.integrable_mul hg₁
  have hi₄ : Integrable (fun q : Ω × Ω => f q.2 * g q.2) (P.prod P) := hf₂.integrable_mul hg₂
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (show Integrable
      (fun q : Ω × Ω => f q.1 * g q.1 - f q.1 * g q.2) (P.prod P) from hi₁.sub hi₂)
    (show Integrable
      (fun q : Ω × Ω => f q.2 * g q.1 - f q.2 * g q.2) (P.prod P) from hi₃.sub hi₄),
    integral_sub hi₁ hi₂, integral_sub hi₃ hi₄, integral_prod_mul, covariance_eq_sub hf hg]
  rw [show (∫ q : Ω × Ω, f q.2 * g q.1 ∂(P.prod P)) =
      (∫ w, g w ∂P) * (∫ w, f w ∂P) by
        simpa only [mul_comm] using (integral_prod_mul (μ := P) (ν := P) g f)]
  have he₁ := integral_map (μ := P.prod P)
    (measurePreserving_fst (μ := P) (ν := P)).measurable.aemeasurable
    (f := fun w => f w * g w)
  have he₂ := integral_map (μ := P.prod P)
    (measurePreserving_snd (μ := P) (ν := P)).measurable.aemeasurable
    (f := fun w => f w * g w)
  rw [(measurePreserving_fst (μ := P) (ν := P)).map_eq] at he₁
  rw [(measurePreserving_snd (μ := P) (ν := P)).map_eq] at he₂
  rw [← he₁ (hf.integrable_mul hg).aestronglyMeasurable,
    ← he₂ (hf.integrable_mul hg).aestronglyMeasurable]
  simp only [Pi.mul_apply]
  ring

public theorem memLp_two_fiber {u : E × Ω → ℝ} (hu : MemLp u 2 (μ.prod P)) :
    ∀ᵐ h ∂μ, MemLp (fun ω => u (h, ω)) 2 P := by
  have hu₂ : Integrable (fun q => u q ^ 2) (μ.prod P) := by
    simp_rw [pow_two]
    exact hu.integrable_mul hu
  filter_upwards [hu₂.prod_right_ae, hu.aestronglyMeasurable.prodMk_left] with h hh hm
  exact (memLp_two_iff_integrable_sq hm).2 hh

public theorem frozen_covariance_pair {f g : E × Ω → ℝ}
    (hf : MemLp f 2 (μ.prod P)) (hg : MemLp g 2 (μ.prod P)) :
    Integrable (fun h => cov[fun ω => f (h, ω), fun ω => g (h, ω); P]) μ ∧
    (∫ q : E × (Ω × Ω), (f (q.1, q.2.1) - f (q.1, q.2.2)) *
        (g (q.1, q.2.1) - g (q.1, q.2.2)) ∂(μ.prod (P.prod P))) =
      2 * ∫ h, cov[fun ω => f (h, ω), fun ω => g (h, ω); P] ∂μ := by
  have hp₁ := (MeasurePreserving.id μ).prod
    (measurePreserving_fst (μ := P) (ν := P))
  have hp₂ := (MeasurePreserving.id μ).prod
    (measurePreserving_snd (μ := P) (ν := P))
  have hi := ((hf.comp_measurePreserving hp₁).sub (hf.comp_measurePreserving hp₂)).integrable_mul
    ((hg.comp_measurePreserving hp₁).sub (hg.comp_measurePreserving hp₂))
  change Integrable (fun q : E × (Ω × Ω) => (f (q.1, q.2.1) - f (q.1, q.2.2)) *
    (g (q.1, q.2.1) - g (q.1, q.2.2))) _ at hi
  have he : ∀ᵐ h ∂μ, (∫ q : Ω × Ω, (f (h, q.1) - f (h, q.2)) *
      (g (h, q.1) - g (h, q.2)) ∂(P.prod P)) =
        2 * cov[fun ω => f (h, ω), fun ω => g (h, ω); P] := by
    filter_upwards [memLp_two_fiber hf, memLp_two_fiber hg] with h hfh hgh
    exact covariance_pair hfh hgh
  refine ⟨?_, ?_⟩
  · have h := (hi.integral_prod_left.congr he).const_mul (2 : ℝ)⁻¹
    convert h using 1
    ext x
    ring
  · rw [integral_prod _ hi, integral_congr_ae he, integral_const_mul]

public theorem integral_sq_two_copies_le {X : E × Ω → ℝ} (hX : MemLp X 2 (μ.prod P)) :
    (∫ q : E × (Ω × Ω), (X (q.1, q.2.1) - X (q.1, q.2.2)) ^ 2
      ∂(μ.prod (P.prod P))) ≤ 4 * ∫ q, X q ^ 2 ∂(μ.prod P) := by
  let Q := μ.prod (P.prod P)
  let X₁ (q : E × (Ω × Ω)) := X (q.1, q.2.1)
  let X₂ (q : E × (Ω × Ω)) := X (q.1, q.2.2)
  have hp₁ := (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  have hp₂ := (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := P) (ν := P))
  have hi : Integrable (fun q => X q ^ 2) (μ.prod P) :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX
  have hi₁ : Integrable (fun q => X₁ q ^ 2) Q :=
    (hp₁.map_eq.symm ▸ hi).comp_measurable hp₁.measurable
  have hi₂ : Integrable (fun q => X₂ q ^ 2) Q :=
    (hp₂.map_eq.symm ▸ hi).comp_measurable hp₂.measurable
  have he₁ : (∫ q, X₁ q ^ 2 ∂Q) = ∫ q, X q ^ 2 ∂(μ.prod P) := by
    have hh := integral_map hp₁.aemeasurable (hp₁.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hp₁.map_eq] at hh
    exact hh.symm
  have he₂ : (∫ q, X₂ q ^ 2 ∂Q) = ∫ q, X q ^ 2 ∂(μ.prod P) := by
    have hh := integral_map hp₂.aemeasurable (hp₂.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hp₂.map_eq] at hh
    exact hh.symm
  have hx := (hX.comp_measurePreserving hp₁).sub (hX.comp_measurePreserving hp₂)
  have hxi : Integrable (fun q => (X₁ q - X₂ q) ^ 2) Q :=
    (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).1 hx
  calc
    _ ≤ ∫ q, 2 * X₁ q ^ 2 + 2 * X₂ q ^ 2 ∂Q :=
      integral_mono hxi ((hi₁.const_mul 2).add (hi₂.const_mul 2)) fun q => by
        dsimp only
        nlinarith only [sq_nonneg (X₁ q + X₂ q)]
    _ = _ := by
      rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul, integral_const_mul,
        he₁, he₂]
      ring

public theorem meanFiberCovariance_sub_add {X Y F G : E × Ω → ℝ}
    (hX : MemLp X 2 (μ.prod P)) (hY : MemLp Y 2 (μ.prod P))
    (hF : MemLp F 2 (μ.prod P)) (hG : MemLp G 2 (μ.prod P)) :
    meanFiberCovariance μ P X Y =
      meanFiberCovariance μ P (X - F) Y + meanFiberCovariance μ P F (Y - G) +
        meanFiberCovariance μ P F G := by
  let f (h : E) := cov[fun ω => (X - F) (h, ω), fun ω => Y (h, ω); P]
  let g (h : E) := cov[fun ω => F (h, ω), fun ω => (Y - G) (h, ω); P]
  let c (h : E) := cov[fun ω => F (h, ω), fun ω => G (h, ω); P]
  have hi : Integrable f μ := (frozen_covariance_pair (hX.sub hF) hY).1
  have hj : Integrable g μ := (frozen_covariance_pair hF (hY.sub hG)).1
  have hc : Integrable c μ := (frozen_covariance_pair hF hG).1
  have hij : Integrable (fun h => f h + g h) μ := hi.add hj
  change _ = (∫ h, f h ∂μ) + (∫ h, g h ∂μ) + ∫ h, c h ∂μ
  rw [← integral_add hi hj, ← integral_add hij hc]
  apply integral_congr_ae
  filter_upwards [memLp_two_fiber hX, memLp_two_fiber hY, memLp_two_fiber hF,
    memLp_two_fiber hG] with h hx hy hf hg
  change cov[fun ω => X (h, ω), fun ω => Y (h, ω); P] = f h + g h + c h
  dsimp only [f, g, c, Pi.sub_apply]
  rw [covariance_fun_sub_left hx hf hy, covariance_fun_sub_right hf hy hg]
  ring

private theorem integral_fourth {X : E × Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hX : MemLp X 4 (μ.prod P)) (hXa : eLpNorm X 4 (μ.prod P) ≤ ENNReal.ofReal a) :
    Integrable (fun q => X q ^ 4) (μ.prod P) ∧ (∫ q, X q ^ 4 ∂(μ.prod P)) ≤ a ^ 4 := by
  have hI : Integrable (fun q => X q ^ 4) (μ.prod P) := by
    have h := hX.integrable_norm_rpow'
    change Integrable (fun q => ‖X q‖ ^ (4 : ENNReal).toReal) (μ.prod P) at h
    convert h using 1
    ext q
    change X q ^ (4 : ℕ) = ‖X q‖ ^ (4 : ℝ)
    rw [Real.norm_eq_abs]
    norm_num
    exact (Even.pow_abs (by decide : Even (4 : ℕ)) (X q)).symm
  refine ⟨hI, ?_⟩
  have he (q : E × Ω) : ‖X q‖ₑ ^ ((4 : ENNReal).toReal) = ENNReal.ofReal (X q ^ 4) := by
    rw [← ofReal_norm, ENNReal.toReal_ofNat]
    refine (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (X q)) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    congr 1
    rw [Real.norm_eq_abs]
    norm_num
    exact Even.pow_abs (by decide : Even (4 : ℕ)) (X q)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hX.aestronglyMeasurable,
    show 1 / (4 : ENNReal).toReal = (4 : ℝ)⁻¹ by norm_num] at hXa
  have h := (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 4)).1 hXa
  simp_rw [he] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => by positivity)] at h
  have hpow := ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 4)
  have heq : a ^ (4 : ℝ) = a ^ (4 : ℕ) := by norm_num
  rw [heq] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans_eq hpow)

public theorem fourth_moment_bound {X : E × Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hX : MemLp X 4 (μ.prod P)) (hXa : eLpNorm X 4 (μ.prod P) ≤ ENNReal.ofReal a) :
    (∫ q, X q ^ 4 ∂(μ.prod P)) ≤ a ^ 4 :=
  (integral_fourth ha hX hXa).2

public theorem second_moment_from_fourth {X : E × Ω → ℝ} {A B : ℝ} (hA : 0 < A)
    (hX : MemLp X 4 (μ.prod P)) (hXa : eLpNorm X 4 (μ.prod P) ≤ ENNReal.ofReal (B * A))
    (hB : 0 ≤ B) :
    (∫ q, X q ^ 2 ∂(μ.prod P)) ≤ (B ^ 4 + 1) * A ^ 2 := by
  have ⟨hi, hle⟩ := integral_fourth (mul_nonneg hB hA.le) hX hXa
  have h2 := hX.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
  have h2i := (memLp_two_iff_integrable_sq h2.aestronglyMeasurable).1 h2
  have h := integral_mono h2i ((hi.const_mul (A ^ 2)⁻¹).add (integrable_const (A ^ 2)))
    (fun q => show X q ^ 2 ≤ (A ^ 2)⁻¹ * X q ^ 4 + A ^ 2 from by
      rw [← div_eq_inv_mul, ← sub_le_iff_le_add, le_div_iff₀ (sq_pos_of_pos hA)]
      nlinarith only [sq_nonneg (X q ^ 2 - A ^ 2), mul_nonneg (sq_nonneg (X q)) (sq_nonneg A)])
  change (∫ q, X q ^ 2 ∂(μ.prod P)) ≤
    (∫ q, (A ^ 2)⁻¹ * X q ^ 4 + A ^ 2 ∂(μ.prod P)) at h
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hle (by positivity)) _).trans_eq ?_)
  field_simp

public theorem integral_mul_le_stdDev {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F X : Ω → ℝ}
    (hF : MemLp F 2 P) (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    (∫ ω, F ω * X ω ∂P) ≤ Real.sqrt (variance F P) * Real.sqrt (variance X P) := by
  let G : Ω → ℝ := fun ω => F ω - ∫ w, F w ∂P
  have hG : MemLp G 2 P := hF.sub (memLp_const _)
  have heq : (∫ ω, G ω * X ω ∂P) = ∫ ω, F ω * X ω ∂P := by
    simp only [G, sub_mul]
    have hint : Integrable (fun ω => F ω * X ω) P := hF.integrable_mul hX
    rw [integral_sub hint ((hX.integrable one_le_two).const_mul _), integral_const_mul,
      hmean, mul_zero, sub_zero]
  have hholder : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hbound := integral_mul_norm_le_Lp_mul_Lq hholder
    (by simpa using hG : MemLp G (ENNReal.ofReal 2) P)
    (by simpa using hX : MemLp X (ENNReal.ofReal 2) P)
  rw [variance_eq_integral hF.aemeasurable, variance_eq_integral hX.aemeasurable,
    hmean, ← heq]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  simpa only [← Real.sqrt_eq_rpow, G, Real.norm_eq_abs, Real.rpow_two, sq_abs, abs_mul,
    sub_zero] using hbound

public theorem sub_two_sd_le_of_median {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) {m : ℝ}
    (hm : 1 / 2 ≤ P.real {ω | Y ω ≤ m}) :
    (∫ ω, Y ω ∂P) - 2 * Real.sqrt (variance Y P) ≤ m := by
  by_contra hlt
  rw [not_le] at hlt
  set c : ℝ := (∫ ω, Y ω ∂P) - m with hc
  have hsd : 0 ≤ Real.sqrt (variance Y P) := Real.sqrt_nonneg _
  have hcpos : 2 * Real.sqrt (variance Y P) < c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hcheb := meas_ge_le_variance_div_sq hY hc0
  have hsub : {ω | Y ω ≤ m} ⊆ {ω | c ≤ |Y ω - (∫ ω', Y ω' ∂P)|} := by
    intro ω hω
    have h1 : Y ω ≤ m := hω
    have : c ≤ (∫ ω', Y ω' ∂P) - Y ω := by rw [hc]; linarith
    show c ≤ |Y ω - ∫ ω', Y ω' ∂P|
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  have h1 : P.real {ω | Y ω ≤ m} ≤ variance Y P / c ^ 2 := by
    have := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcheb.trans' (measure_mono hsub)))
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at this
  have hvar : variance Y P = Real.sqrt (variance Y P) ^ 2 :=
    (Real.sq_sqrt (variance_nonneg _ _)).symm
  have h2 : variance Y P / c ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end KPZ
