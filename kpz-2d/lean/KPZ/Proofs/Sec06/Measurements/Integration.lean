module

public import KPZ.Defs.WeakExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integration and normalization of the two covariance series in
Steps 1 and 2 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

public theorem integrate_bound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f ν) (hg : Integrable g ν)
    (hfg : ∀ᵐ x ∂ν, |f x| ≤ g x) :
    Integrable f ν ∧ |∫ x, f x ∂ν| ≤ ∫ x, g x ∂ν := by
  have hn : ∀ᵐ x ∂ν, ‖f x‖ ≤ g x := by simpa only [Real.norm_eq_abs] using hfg
  exact ⟨hg.mono' hf hn, by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hg hn⟩

public theorem integrate_expansion {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {s : Set X} (hs : MeasurableSet s) (k : ℕ) {u D : ℝ} (hu : 0 < u)
    {w f : X → ℝ} {a : ℕ → X → ℝ} (hw : Integrable w ν)
    (hf : IntegrableOn f s ν) (ha : ∀ j ≤ k, Integrable (a j) ν)
    (has : ∀ j ≤ k, ∀ x ∉ s, a j x = 0)
    (h : ∀ᵐ x ∂ν.restrict s,
      |f x - u * expansionPolynomial k u (fun j => a j x)| ≤ D * w x * u ^ (k + 2)) :
    |(∫ x in s, f x ∂ν) / u - expansionPolynomial k u (fun j => ∫ x, a j x ∂ν)| ≤
      D * (∫ x in s, w x ∂ν) * u ^ (k + 1) := by
  have hAi : ∀ j ∈ Finset.range (k + 1), IntegrableOn (fun x => u ^ j * a j x) s ν :=
    fun j hj => ((ha j (by simpa using hj)).const_mul _).integrableOn
  have hPi : IntegrableOn (fun x => expansionPolynomial k u (fun j => a j x)) s ν :=
    integrable_finsetSum _ hAi
  have hP : (∫ x in s, expansionPolynomial k u (fun j => a j x) ∂ν) =
      expansionPolynomial k u (fun j => ∫ x, a j x ∂ν) := by
    unfold expansionPolynomial
    simp only [smul_eq_mul]
    rw [integral_finsetSum _ hAi]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul, ← integral_indicator hs]
    apply congrArg (u ^ j * ·)
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, has j (by simpa using hj) x hx]
  have hi := (integrate_bound (hf.sub (hPi.const_mul u)).aestronglyMeasurable
    ((hw.integrableOn.const_mul D).mul_const (u ^ (k + 2))) h).2
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hf (hPi.const_mul _), integral_const_mul, hP, integral_mul_const,
    integral_const_mul] at hi
  rw [div_sub' hu.ne', abs_div, abs_of_pos hu, div_le_iff₀ hu]
  rw [show D * (∫ x in s, w x ∂ν) * u ^ (k + 1) * u =
      D * (∫ x in s, w x ∂ν) * u ^ (k + 2) by ring]
  exact hi

private theorem abs_ratio_difference {a b x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |a / x - b / y| ≤ |a - b| / c + |b| * |x - y| / c ^ 2 := by
  have hx₀ := hc.trans_le hx
  have hy₀ := hc.trans_le hy
  rw [show a / x - b / y = (a - b) / x + b * (y - x) / (x * y) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hx₀, abs_of_pos (mul_pos hx₀ hy₀), abs_mul, abs_sub_comm y x]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hc hx)
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [pow_two]; exact mul_le_mul hx hy hc.le hx₀.le))

public theorem normalize_coefficients {X : ℝ → ℝ≥0∞ → ℕ → ℝ} {Y : ℕ → ℝ}
    {D c σ : ℝ} (hD : 0 < D) (hc : 0 < c) (k : ℕ)
    (ha : ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ j ≤ k,
      |X d l j| ≤ D ∧ |Y j| ≤ D ∧ |X d l j - Y j| ≤ D * (d ^ σ + l.toReal ^ (-σ)))
    (hX : ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → c ≤ X d l 0) :
    let A := fun d l j => X d l j / X d l 0
    let B := fun j => if j = 0 then 1 else Y j / max c (Y 0)
    B 0 = 1 ∧ ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      A d l 0 = 1 ∧ ExpansionCoefficients (fun x => ‖x‖ₑ) k
        (1 + D / c + D ^ 2 / c ^ 2) σ d l.toReal (A d l) B := by
  intro A B
  refine ⟨by simp [B], ?_⟩
  intro d hd l hl hlt
  have hden := hX d hd l hl hlt
  have hden₀ := hc.trans_le hden
  have hden' : c ≤ max c (Y 0) := le_max_left _ _
  have hC : D / c ≤ 1 + D / c + D ^ 2 / c ^ 2 := by
    linarith only [div_nonneg (sq_nonneg D) (sq_nonneg c)]
  have he : 0 ≤ d ^ σ + l.toReal ^ (-σ) :=
    add_nonneg (Real.rpow_nonneg hd.1.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hA₀ : A d l 0 = 1 := div_self hden₀.ne'
  refine ⟨hA₀, fun j hj => ?_⟩
  simp only [Real.enorm_eq_ofReal_abs]
  obtain ⟨hAj, hBj, hδj⟩ := ha d hd l hl hlt j hj
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · dsimp [A]
    rw [abs_div, abs_of_pos hden₀]
    exact ((div_le_div_of_nonneg_left (abs_nonneg _) hc hden).trans
      (div_le_div_of_nonneg_right hAj hc.le)).trans hC
  · by_cases hj₀ : j = 0
    · subst j
      rw [hA₀, show B 0 = 1 from by simp [B], sub_self, abs_zero]
      exact mul_nonneg (by positivity) he
    · have hδ₀ := (ha d hd l hl hlt 0 (Nat.zero_le _)).2.2
      have hδ : |X d l 0 - max c (Y 0)| ≤ D * (d ^ σ + l.toReal ^ (-σ)) := by
        by_cases H : c ≤ Y 0
        · rwa [max_eq_right H]
        · rw [max_eq_left (le_of_not_ge H), abs_of_nonneg (sub_nonneg.mpr hden)]
          exact (show X d l 0 - c ≤ X d l 0 - Y 0 by linarith).trans
            ((le_abs_self _).trans hδ₀)
      simp only [A, B, hj₀, ite_false]
      refine (abs_ratio_difference hc hden hden').trans ?_
      calc
        _ ≤ D * (d ^ σ + l.toReal ^ (-σ)) / c +
            D * (D * (d ^ σ + l.toReal ^ (-σ))) / c ^ 2 := by
          exact add_le_add (div_le_div_of_nonneg_right hδj hc.le)
            (div_le_div_of_nonneg_right
              (mul_le_mul hBj hδ (abs_nonneg _) hD.le) (sq_nonneg _))
        _ ≤ _ := by
          rw [show D * (d ^ σ + l.toReal ^ (-σ)) / c +
              D * (D * (d ^ σ + l.toReal ^ (-σ))) / c ^ 2 =
              (D / c + D ^ 2 / c ^ 2) * (d ^ σ + l.toReal ^ (-σ)) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) he

public theorem normalize_remainder (k : ℕ) {u D c x b : ℝ} {a : ℕ → ℝ}
    (_hu : 0 < u) (hc : 0 < c) (hb : c ≤ b)
    (h : |x - expansionPolynomial k u a| ≤ D * u ^ (k + 1)) :
    ExpansionError (fun x => ‖x‖ₑ) k (D / c) u (x / b) (fun j => a j / b) := by
  have hb₀ := hc.trans_le hb
  have he : expansionPolynomial k u (fun j => a j / b) = expansionPolynomial k u a / b := by
    simp only [expansionPolynomial, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  unfold ExpansionError
  simp only [he, Real.enorm_eq_ofReal_abs, ← sub_div, abs_div, abs_of_pos hb₀]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (D * u ^ (k + 1)) / c :=
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hb).trans (div_le_div_of_nonneg_right h hc.le)
    _ = _ := by ring

end KPZ.MeasurementExpansion
