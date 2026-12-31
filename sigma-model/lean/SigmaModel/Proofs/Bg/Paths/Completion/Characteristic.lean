module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Filtration
public import SigmaModel.Proofs.Bg.Paths.Completion.Taylor

/-!
# Characteristic-function telescoping for GaussCompletion

The mesh counterpart of Gaussian identification at L8224 and L8236.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {m : MeasurableSpace Ω}

private lemma integral_weighted_condExp (hm : m ≤ mΩ) {w : Ω → ℂ}
    {f g : Ω → ℝ} {C : ℝ} (hw : @Measurable Ω ℂ m _ w) (hC : ∀ o, ‖w o‖ ≤ C)
    (hf : Integrable f P) (hfg : condExp m P f =ᵐ[P] g) :
    (∫ o, w o * (f o : ℂ) ∂P) = ∫ o, w o * (g o : ℂ) ∂P := by
  have hw' := hw.mono hm le_rfl
  have hint : Integrable (f • w) P :=
    hf.smul_bdd C hw'.aestronglyMeasurable (ae_of_all _ hC)
  have h := condExp_smul_of_aestronglyMeasurable_right hf hint
    hw.stronglyMeasurable.aestronglyMeasurable
  calc
    _ = ∫ o, (f • w) o ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun o => by simp [Complex.real_smul, mul_comm]
    _ = ∫ o, condExp m P (f • w) o ∂P := (integral_condExp hm).symm
    _ = ∫ o, w o * (g o : ℂ) ∂P := by
      apply integral_congr_ae
      filter_upwards [h, hfg] with o ho hg
      rw [ho]
      simp [Complex.real_smul, hg, mul_comm]

private lemma polynomial_integral (hm : m ≤ mΩ) {w : Ω → ℂ} {t s : Ω → ℝ} {C : ℝ}
    (hw : @Measurable Ω ℂ m _ w) (hC : ∀ o, ‖w o‖ ≤ C)
    (ht : MemLp t 2 P) (ht₀ : condExp m P t =ᵐ[P] 0)
    (ht₂ : condExp m P (fun o => t o ^ 2) =ᵐ[P] s) :
    (∫ o, w o * charPolynomial (t o) ∂P) = ∫ o, w o * (1 - (s o : ℂ) / 2) ∂P := by
  have hw' := hw.mono hm le_rfl
  have hwt : Integrable (fun o => w o * (t o : ℂ)) P :=
    (ht.integrable (by norm_num)).ofReal.bdd_mul hw'.aestronglyMeasurable (ae_of_all _ hC)
  have hwt₂ : Integrable (fun o => w o * ((t o ^ 2 : ℝ) : ℂ)) P :=
    ht.integrable_sq.ofReal.bdd_mul hw'.aestronglyMeasurable (ae_of_all _ hC)
  have hw₀ : Integrable w P := Integrable.of_bound hw'.aestronglyMeasurable C (ae_of_all _ hC)
  have hws₂ : Integrable (fun o => w o * (s o : ℂ)) P := by
    have hs : Integrable s P := integrable_condExp.congr ht₂
    exact hs.ofReal.bdd_mul hw'.aestronglyMeasurable (ae_of_all _ hC)
  have h₀ := integral_weighted_condExp hm hw hC (ht.integrable (by norm_num)) ht₀
  have h₂ := integral_weighted_condExp hm hw hC ht.integrable_sq ht₂
  have hlin : ∀ o, w o * charPolynomial (t o) =
      (w o + Complex.I * (w o * (t o : ℂ))) -
        (2 : ℂ)⁻¹ * (w o * ((t o ^ 2 : ℝ) : ℂ)) := by
    intro o
    unfold charPolynomial
    push_cast
    ring
  have hlin' : ∀ o, w o * (1 - (s o : ℂ) / 2) =
      w o - (2 : ℂ)⁻¹ * (w o * (s o : ℂ)) := by intro o; ring
  simp_rw [hlin, hlin']
  have hi : Integrable (fun o => w o + Complex.I * (w o * (t o : ℂ))) P :=
    hw₀.add (hwt.const_mul _)
  rw [integral_sub hi (hwt₂.const_mul _), integral_add hw₀ (hwt.const_mul _),
    integral_sub hw₀ (hws₂.const_mul _)]
  simp only [integral_const_mul, h₀, h₂, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    integral_zero, add_zero]

private lemma one_step_char (hm : m ≤ mΩ) {w : Ω → ℂ} {t r b : Ω → ℝ} {C L : ℝ}
    (hw : @Measurable Ω ℂ m _ w) (hC : ∀ o, ‖w o‖ ≤ C) (hC₀ : 0 ≤ C)
    (ht : MemLp t 3 P) (hr : @Measurable Ω ℝ m _ r) (hb : @Measurable Ω ℝ m _ b)
    (hL : 0 ≤ L) (hr₀ : ∀ o, 0 ≤ r o) (hrb : ∀ o, r o ≤ b o) (hbL : ∀ o, b o ≤ L)
    (ht₀ : condExp m P t =ᵐ[P] 0)
    (ht₂ : condExp m P (fun o => t o ^ 2) =ᵐ[P] fun o => b o - r o) :
    ‖(∫ o, w o * dampedChar (t o) (r o) ∂P) - ∫ o, w o * gaussianChar (b o) ∂P‖ ≤
      C * ((4 + Real.exp 1) * (∫ o, |t o| ^ 3 ∂P) + 3 * L ^ 2) := by
  let W o := w o * gaussianChar (r o)
  have hW : @Measurable Ω ℂ m _ W := hw.mul (continuous_gaussianChar.measurable.comp hr)
  have hWC (o : Ω) : ‖W o‖ ≤ C := by
    rw [show W o = w o * gaussianChar (r o) from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_gaussianChar (hr₀ o))).trans (hC o)
  have hpol := polynomial_integral hm hW hWC (ht.mono_exponent (by norm_num)) ht₀ ht₂
  let f o := w o * dampedChar (t o) (r o)
  let g o := W o * charPolynomial (t o)
  let g' o := W o * (1 - (((b o - r o) : ℝ) : ℂ) / 2)
  let h o := w o * gaussianChar (b o)
  have hAE : AEStronglyMeasurable[mΩ] t P := ht.aestronglyMeasurable
  have hwM : @Measurable Ω ℂ mΩ _ w := hw.mono hm le_rfl
  have hrM : @Measurable Ω ℝ mΩ _ r := hr.mono hm le_rfl
  have hbM : @Measurable Ω ℝ mΩ _ b := hb.mono hm le_rfl
  have hf : Integrable f P := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun o => ?_)
    · exact hwM.aestronglyMeasurable.mul
        (continuous_dampedChar.comp_aestronglyMeasurable (hAE.prodMk hrM.aestronglyMeasurable))
    · dsimp only [f]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dampedChar _ (hr₀ o))).trans (hC o)
  have hh : Integrable h P := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun o => ?_)
    · exact ((hw.mono hm le_rfl).mul
        (continuous_gaussianChar.measurable.comp (hb.mono hm le_rfl))).aestronglyMeasurable
    · dsimp only [h]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_gaussianChar ((hr₀ o).trans (hrb o)))).trans (hC o)
  have hR : Integrable (fun o => |t o| ^ 3) P := by
    simpa only [Real.norm_eq_abs, Nat.cast_ofNat] using
      (ht.integrable_norm_pow' (p := 3))
  have he₁ (o : Ω) : ‖f o - g o‖ ≤ (C * (4 + Real.exp 1)) * |t o| ^ 3 := by
    dsimp only [f, g, dampedChar]
    rw [← mul_assoc, ← show W o = w o * gaussianChar (r o) from rfl,
      ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul (hWC o) (norm_char_remainder _) (norm_nonneg _) hC₀
  have he₂ (o : Ω) : ‖g' o - h o‖ ≤ C * (3 * L ^ 2) := by
    change ‖w o * gaussianChar (r o) * (1 - _) - w o * gaussianChar (b o)‖ ≤ _
    rw [mul_assoc, ← mul_sub, norm_mul, ← Complex.ofReal_ofNat (n := 2),
      ← Complex.ofReal_div]
    refine mul_le_mul (hC o) ((norm_gaussianChar_remainder (hr₀ o) (hrb o)).trans ?_)
      (norm_nonneg _) hC₀
    have hb₀ := (hr₀ o).trans (hrb o)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hbL o)) (add_nonneg hL hb₀)]
  have hfg : Integrable (fun o => f o - g o) P :=
    Integrable.mono' (hR.const_mul _) (hf.aestronglyMeasurable.sub (by
      dsimp only [g, charPolynomial, W]
      fun_prop)) (ae_of_all _ he₁)
  have hgh : Integrable (fun o => g' o - h o) P :=
    Integrable.of_bound (by dsimp only [g', h, W]; fun_prop) _ (ae_of_all _ he₂)
  have hg : Integrable g P := by
    have hh' := hf.sub hfg
    exact hh'.congr (ae_of_all _ fun o => sub_sub_cancel (f o) (g o))
  have hg' : Integrable g' P := by
    have hh' := hgh.add hh
    exact hh'.congr (ae_of_all _ fun o => sub_add_cancel (g' o) (h o))
  have hi₁ : ‖(∫ o, f o ∂P) - ∫ o, g o ∂P‖ ≤
      (C * (4 + Real.exp 1)) * (∫ o, |t o| ^ 3 ∂P) := by
    rw [← integral_sub hf hg, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hfg.norm (hR.const_mul _) he₁)
  have hi₂ : ‖(∫ o, g' o ∂P) - ∫ o, h o ∂P‖ ≤ C * (3 * L ^ 2) := by
    rw [← integral_sub hg' hh]
    exact (norm_integral_le_integral_norm _).trans
      (by simpa using integral_mono hgh.norm (integrable_const (C * (3 * L ^ 2))) he₂)
  change ‖(∫ o, f o ∂P) - ∫ o, h o ∂P‖ ≤ _
  have hgInt : (∫ o, g o ∂P) = ∫ o, g' o ∂P := hpol
  calc
    _ ≤ ‖(∫ o, f o ∂P) - ∫ o, g o ∂P‖ + ‖(∫ o, g' o ∂P) - ∫ o, h o ∂P‖ := by
      rw [← hgInt]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [mul_add, ← mul_assoc]; exact add_le_add hi₁ hi₂

/-- A quantitative conditional characteristic-function comparison for one row. -/
lemma row_characteristic_bound (F : Filtration ℕ mΩ) {N : ℕ}
    (t r b : Fin N → Ω → ℝ) (w : Ω → ℂ) (C L : ℝ)
    (hC₀ : 0 ≤ C) (hL : 0 ≤ L)
    (hw : @Measurable Ω ℂ (F 0) _ w) (hC : ∀ o, ‖w o‖ ≤ C)
    (ht : ∀ k, @Measurable Ω ℝ (F (k.val + 1)) _ (t k) ∧ MemLp (t k) 3 P)
    (hr : ∀ k, @Measurable Ω ℝ (F k.val) _ (r k))
    (hb : ∀ k, @Measurable Ω ℝ (F 0) _ (b k))
    (hr₀ : ∀ k o, 0 ≤ r k o) (hrb : ∀ k o, r k o ≤ b k o)
    (hbL : ∀ k o, b k o ≤ L)
    (ht₀ : ∀ k, condExp (F k.val) P (t k) =ᵐ[P] 0)
    (ht₂ : ∀ k, condExp (F k.val) P (fun o => t k o ^ 2) =ᵐ[P]
      fun o => b k o - r k o) :
    ‖(∫ o, w o * ∏ k, dampedChar (t k o) (r k o) ∂P) -
        ∫ o, w o * ∏ k, gaussianChar (b k o) ∂P‖ ≤
      ∑ k, C * ((4 + Real.exp 1) * (∫ o, |t k o| ^ 3 ∂P) + 3 * L ^ 2) := by
  induction N generalizing w with
  | zero => simp
  | succ N ih =>
    let w' o := w o * gaussianChar (b (Fin.last N) o)
    let W o := w o * ∏ k : Fin N, dampedChar (t k.castSucc o) (r k.castSucc o)
    have hW : @Measurable Ω ℂ (F N) _ W := by
      refine (hw.mono (F.mono (Nat.zero_le N)) le_rfl).mul
        (Finset.measurable_fun_prod _ fun k _ => ?_)
      refine continuous_dampedChar.measurable.comp (.prodMk ?_ ?_)
      · exact (ht k.castSucc).1.mono (F.mono (Nat.succ_le_of_lt k.isLt)) le_rfl
      · exact (hr k.castSucc).mono (F.mono k.isLt.le) le_rfl
    have hWC (o : Ω) : ‖W o‖ ≤ C := by
      dsimp only [W]
      rw [norm_mul, norm_prod]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC o)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun k _ => norm_dampedChar _ (hr₀ k.castSucc o))
    have hw' : @Measurable Ω ℂ (F 0) _ w' :=
      hw.mul (continuous_gaussianChar.measurable.comp (hb (Fin.last N)))
    have hw'C (o : Ω) : ‖w' o‖ ≤ C := by
      dsimp only [w']
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_gaussianChar ((hr₀ (Fin.last N) o).trans (hrb (Fin.last N) o)))).trans (hC o)
    have h₁ := one_step_char (P := P) (F.le N) hW hWC hC₀ (ht (Fin.last N)).2
      (hr (Fin.last N)) ((hb (Fin.last N)).mono (F.mono (Nat.zero_le N)) le_rfl)
      hL (hr₀ (Fin.last N)) (hrb (Fin.last N)) (hbL (Fin.last N))
      (ht₀ (Fin.last N)) (ht₂ (Fin.last N))
    have h₂ := ih (fun k => t k.castSucc) (fun k => r k.castSucc) (fun k => b k.castSucc) w'
      hw' hw'C (fun k => ht k.castSucc) (fun k => hr k.castSucc)
      (fun k => hb k.castSucc) (fun k => hr₀ k.castSucc) (fun k => hrb k.castSucc)
      (fun k => hbL k.castSucc) (fun k => ht₀ k.castSucc) (fun k => ht₂ k.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.prod_univ_castSucc]
    simp only [W, w'] at h₁ h₂
    have hm₁ (o : Ω) :
        w o * ((∏ k : Fin N, dampedChar (t k.castSucc o) (r k.castSucc o)) *
          dampedChar (t (Fin.last N) o) (r (Fin.last N) o)) =
        (w o * ∏ k : Fin N, dampedChar (t k.castSucc o) (r k.castSucc o)) *
          dampedChar (t (Fin.last N) o) (r (Fin.last N) o) := by rw [mul_assoc]
    have hm₂ (o : Ω) :
        w o * ((∏ k : Fin N, gaussianChar (b k.castSucc o)) *
          gaussianChar (b (Fin.last N) o)) =
        (w o * gaussianChar (b (Fin.last N) o)) * ∏ k : Fin N, gaussianChar (b k.castSucc o) := by
      ac_rfl
    simp_rw [hm₁, hm₂]
    rw [add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ o, W o * gaussianChar (b (Fin.last N) o) ∂P)
      _).trans (add_le_add h₁ ?_)
    convert h₂ using 2
    congr 1
    exact integral_congr_ae (ae_of_all _ fun o => by dsimp [W]; ac_rfl)

end SigmaModel.Bg.GaussCompletion
