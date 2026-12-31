module

public import Phi44.Statements.S9.CriticalPoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Critical second moments and the lattice Green quadratic form

The spectral bound of Theorem 9.4(v) gives the finite-sum variance
comparison used in Theorem D, Step 1 (paper line 4938).
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

private theorem ou_integrable_spin_product {g : ℝ}
    (hFree : IsFreeState g (criticalMass g) (criticalLaw g)) (x y : Site) :
    Integrable (fun φ : Field => φ x * φ y) (criticalLaw g) := by
  classical
  let s : Finset Site := {x, y}
  let i : s := ⟨x, by simp [s]⟩
  let j : s := ⟨y, by simp [s]⟩
  refine (hFree.2 s (fun z => z i * z j) (by fun_prop) ⟨1, 2, fun z => ?_⟩).1
  have hb (k : s) : |z k| ≤ 1 + ∑ l, |z l| :=
    (Finset.single_le_sum (fun l _ => abs_nonneg (z l)) (Finset.mem_univ k)).trans (by linarith)
  rw [abs_mul, one_mul, pow_two]
  exact mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i))

private theorem ou_spin_product_eq {g : ℝ}
    (hShift : IsTranslationInvariant (criticalLaw g)) (x y : Site) :
    ∫ φ : Field, φ x * φ y ∂criticalLaw g = twoPoint g (y - x) := by
  unfold twoPoint
  have hm : Measurable (shiftField x) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (k + x)
  calc
    _ = ∫ φ : Field, φ 0 * φ (y - x) ∂((criticalLaw g).map (shiftField x)) := by
      rw [integral_map hm.aemeasurable (by fun_prop)]
      simp [shiftField]
    _ = _ := by rw [hShift x]

private noncomputable def ou_wave (p : Fin 4 → ℝ) (x : Site) : ℂ :=
  Complex.exp ((momentumDot p x : ℂ) * Complex.I)

private theorem ou_continuous_wave (x : Site) : Continuous (fun p => ou_wave p x) := by
  unfold ou_wave momentumDot
  fun_prop

private theorem ou_norm_wave (p : Fin 4 → ℝ) (x : Site) : ‖ou_wave p x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem ou_wave_mul_conj (p : Fin 4 → ℝ) (x y : Site) :
    ou_wave p y * star (ou_wave p x) = ou_wave p (y - x) := by
  unfold ou_wave
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have hd : momentumDot p (y - x) = momentumDot p y - momentumDot p x := by
    simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  push_cast [hd]
  simp
  ring

private theorem ou_pair_integrable {H : (Fin 4 → ℝ) → ℝ}
    (hH : IntegrableOn H brillouinZone) (x : Site) :
    IntegrableOn (fun p => Real.cos (momentumDot p x) * H p) brillouinZone := by
  have h : Continuous (fun p => Real.cos (momentumDot p x)) := by unfold momentumDot; fun_prop
  apply hH.bdd_mul h.aestronglyMeasurable (c := 1)
  exact Filter.Eventually.of_forall fun p => Real.abs_cos_le_one _

private theorem ou_fourier_re {g : ℝ} {H : (Fin 4 → ℝ) → ℝ}
    (hH : IsCriticalSpectralDensity g H) (x : Site) :
    twoPoint g x = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ p in brillouinZone, Real.cos (momentumDot p x) * H p := by
  have hi : IntegrableOn (fun p => ou_wave p x * (H p : ℂ)) brillouinZone :=
    (hH.1.ofReal (𝕜 := ℂ)).bdd_mul
      (ou_continuous_wave x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (ou_norm_wave p x).le)
  have he := congrArg Complex.re (hH.2.2 x)
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, mul_comm Complex.I] at he
  change _ = _ * (∫ p in brillouinZone, ou_wave p x * (H p : ℂ)).re at he
  have hr := integral_re hi
  change (∫ p in brillouinZone, (ou_wave p x * (H p : ℂ)).re) =
    (∫ p in brillouinZone, ou_wave p x * (H p : ℂ)).re at hr
  rw [← hr] at he
  simpa only [ou_wave, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re] using he

private theorem ou_wave_sum_sq (F : Finset Site) (a : Site → ℝ) (p : Fin 4 → ℝ) :
    (∑ x ∈ F, ∑ y ∈ F, a x * a y * Real.cos (momentumDot p (y - x))) =
      ‖∑ x ∈ F, (a x : ℂ) * ou_wave p x‖ ^ 2 := by
  let S := ∑ x ∈ F, (a x : ℂ) * ou_wave p x
  have h : star S * S = ∑ x ∈ F, ∑ y ∈ F,
      ((a x * a y : ℝ) : ℂ) * ou_wave p (y - x) := by
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [← ou_wave_mul_conj, Complex.star_def]
    ring
  have hr := congrArg Complex.re h
  rw [Complex.star_def, Complex.conj_mul'] at hr
  rw [← Complex.ofReal_pow] at hr
  change _ = ‖S‖ ^ 2
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul, ou_wave,
    Complex.exp_ofReal_mul_I_re] using hr.symm

private theorem ou_integral_spin_sum_sq {g : ℝ}
    (hFree : IsFreeState g (criticalMass g) (criticalLaw g))
    (hShift : IsTranslationInvariant (criticalLaw g)) (F : Finset Site) (a : Site → ℝ) :
    ∫ φ : Field, (∑ x ∈ F, a x * φ x) ^ 2 ∂criticalLaw g =
      ∑ x ∈ F, ∑ y ∈ F, a x * a y * twoPoint g (y - x) := by
  have hi (x y : Site) :
      Integrable (fun φ : Field => (a x * a y) * (φ x * φ y)) (criticalLaw g) :=
    (ou_integrable_spin_product hFree x y).const_mul _
  calc
    _ = ∫ φ : Field, ∑ x ∈ F, ∑ y ∈ F, (a x * a y) * (φ x * φ y) ∂criticalLaw g := by
      congr 1
      funext φ
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [integral_finsetSum F (fun x _ => integrable_finsetSum F (fun y _ => hi x y))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum F (fun y _ => hi x y)]
      exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul, ou_spin_product_eq hShift]

private theorem ou_integral_fourier_sum (F : Finset Site) (a : Site → ℝ)
    {H : (Fin 4 → ℝ) → ℝ} (hH : IntegrableOn H brillouinZone) :
    (∑ x ∈ F, ∑ y ∈ F, a x * a y *
      ((2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, Real.cos (momentumDot p (y - x)) * H p)) =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone,
        ‖∑ x ∈ F, (a x : ℂ) * ou_wave p x‖ ^ 2 * H p := by
  have hi (x y : Site) : IntegrableOn (fun p => (a x * a y) *
      (Real.cos (momentumDot p (y - x)) * H p)) brillouinZone :=
    (ou_pair_integrable hH (y - x)).const_mul _
  calc
    _ = (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone,
        ∑ x ∈ F, ∑ y ∈ F, (a x * a y) * (Real.cos (momentumDot p (y - x)) * H p) := by
      rw [integral_finsetSum F (fun x _ => integrable_finsetSum F (fun y _ => hi x y)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum F (fun y _ => hi x y), Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul]; ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      rw [← ou_wave_sum_sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring

/-- Finite linear statistics of the critical law are bounded in second moment
by the corresponding massless lattice Green quadratic form. -/
public theorem ou_critical_variance_le_green (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀, ∀ (F : Finset Site) (a : Site → ℝ),
      Integrable (fun φ : Field => (∑ x ∈ F, a x * φ x) ^ 2) (criticalLaw g) ∧
        (∫ φ : Field, (∑ x ∈ F, a x * φ x) ^ 2 ∂criticalLaw g) ≤
          ∑ x ∈ F, ∑ y ∈ F, a x * a y * latticeGreen (y - x) := by
  obtain ⟨g₀, hg₀, _, _, _, _, h⟩ := hCrit
  refine ⟨g₀, hg₀, fun g hg F a => ?_⟩
  obtain ⟨_, hFree, hInteg, _, _, _, _, _, hShift, _, H, hH, hIR⟩ :=
    h g hg.1 hg.2.le
  let W := fun p : Fin 4 → ℝ => ‖∑ x ∈ F, (a x : ℂ) * ou_wave p x‖ ^ 2
  have hW {K : (Fin 4 → ℝ) → ℝ} (hK : IntegrableOn K brillouinZone) :
      IntegrableOn (fun p => W p * K p) brillouinZone := by
    apply hK.bdd_mul (by
      have hw : Continuous W := by
        dsimp only [W]
        exact ((continuous_finsetSum F fun x _ =>
          continuous_const.mul (ou_continuous_wave x)).norm).pow 2
      exact hw.aestronglyMeasurable) (c := (∑ x ∈ F, |a x|) ^ 2)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
      rw [norm_mul, ou_norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  constructor
  · have hi := integrable_finsetSum F (μ := criticalLaw g) fun x _ =>
      integrable_finsetSum F fun y _ =>
        (ou_integrable_spin_product (hFree _) x y).const_mul (a x * a y)
    convert hi using 1
    funext φ
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · rw [ou_integral_spin_sum_sq (hFree _) hShift]
    simp_rw [ou_fourier_re hH]
    rw [ou_integral_fourier_sum F a hH.1]
    unfold latticeGreen
    simp_rw [div_eq_mul_inv]
    rw [ou_integral_fourier_sum F a hInteg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (hW hH.1) (hW hInteg)
    filter_upwards [ae_restrict_of_ae hIR] with p hp
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hp.2) (sq_nonneg _)

end Phi44.Proofs
