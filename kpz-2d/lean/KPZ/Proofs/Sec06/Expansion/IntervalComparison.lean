module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
public import KPZ.Proofs.Sec06.Expansion.FreeScaling
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.Expansion.GaussianWindow

/-! Changing the units of the interval comparison before torus saturation,
as in Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open OneStep

/-- The normalized length is finite, and its real value is the original
period divided by the unit of length. -/
public theorem normalizedPeriod {l : ℝ≥0∞} (hlt : l < ⊤) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (l.toReal/a) = l / ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_toReal hlt.ne,ENNReal.ofReal_div_of_pos ha]
  congr 1
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- At the comparison lengths, the interval size is its initial smoothing
time, which is positive and bounded by (2^N). -/
public theorem comparisonSchedule {l : ℝ≥0∞} (hlt : l < ⊤) {T : ℝ} (hT : T ∈ Icc 0 1)
    {N i : ℕ} (hi : i < N) (hl : (2:ℝ)^(N+2) ≤ l.toReal) :
    let s := (2:ℝ)^i*(1+T)
    let a := Real.sqrt s
    smoothingSchedule l T i = s ∧ smoothingSchedule l T (i+1) = 2*s ∧
      1 ≤ s ∧ s ≤ 2^N ∧ 1 ≤ a ∧
      Real.sqrt 2 ≤ l.toReal/a ∧
      (ENNReal.ofReal (l.toReal/a)).toReal = l.toReal/a ∧
      1 ≤ ENNReal.ofReal (l.toReal/a) := by
  intro s a
  have hs : 1 ≤ s := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith only [hT.1])
  have ha : 1 ≤ a := by
    dsimp only [a]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hs
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hsN : s ≤ 2^N := by
    calc
      s ≤ (2:ℝ)^i*2 := mul_le_mul_of_nonneg_left (by linarith only [hT.2]) (by positivity)
      _ = 2^(i+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : Real.sqrt 2 ≤ l.toReal/a := by
    apply (le_div_iff₀ ha₀).mpr
    have hmul : Real.sqrt 2 * a ≤ 2*s := by
      have hh : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      have ha' : a ≤ s := Real.sqrt_le_iff.mpr ⟨(zero_le_one.trans hs), by
        simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hs (zero_le_one.trans hs)⟩
      exact mul_le_mul hh ha' (Real.sqrt_nonneg s) (by norm_num)
    calc
      _ ≤ 2*s := hmul
      _ ≤ 2*2^N := mul_le_mul_of_nonneg_left hsN (by norm_num)
      _ ≤ 2^(N+2) := by rw [pow_add]; nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]
      _ ≤ _ := hl
  have h₀ : (1:ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv₁ : 1 ≤ l.toReal/a := h₀.trans hdiv
  refine ⟨schedule_before_torus_scale hlt hT hl i (by omega),?_,hs,hsN,ha,hdiv,
    ENNReal.toReal_ofReal (by positivity),?_⟩
  · rw [schedule_before_torus_scale hlt hT hl (i+1) (by omega),pow_succ]
    dsimp only [s]
    ring
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hdiv₁

/-- Scaled interval tests are measurable and periodic in the original
units, and their Gaussian (L^1) difference is the difference of the
normalized tests under the rescaled free law. -/
public theorem intervalTrialTerm_properties
    (η : Mollifier) {l : ℝ≥0∞} (hlt : l < ⊤) {s d : ℝ} (hs : 1 ≤ s)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hl' : 1 ≤ l.toReal / Real.sqrt s)
    (D : ℕ → ℝ) (hD : ∀ j, 0 < D j) {m : ℕ} (a : ℕ)
    (f : (Fin m → Plane) → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f) (q : Fin (a+1)) :
    Measurable (intervalTrialTerm η d l s (2*s) D a f q) ∧
      IsPeriodicTest l (intervalTrialTerm η d l s (2*s) D a f q) := by
  let z := Real.sqrt s
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hz : 0 < z := Real.sqrt_pos.mpr hs₀
  have hz₁ : 1 ≤ z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
  let l' := ENNReal.ofReal (l.toReal/z)
  let f' (X : Fin m → Plane) := f (z • X)
  let R := profileTrialTest η (d/z) l' 1 D f' q 1 0
  have hfm : Measurable f' := hf.comp (continuous_const_smul z).measurable
  have hle : l' = l / ENNReal.ofReal z := normalizedPeriod hlt hz
  have hp' : IsPeriodicTest l' f' := hle ▸ periodic_test_rescale hz hp
  have hl'₀ : 0 < l' := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hl')
  have hRm := profile_measurable_periodic η (div_pos hd hz)
    ((div_le_self hd.le hz₁).trans hd₁) hl'₀ ENNReal.ofReal_lt_top 1 D hD hfm hp' q 0
  have hRm' : Measurable R := hRm.1.comp (measurable_const.prodMk measurable_id)
  let e : Fin (m+2*(q:ℕ)) ↪ Fin (m+2*a) := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  have hφ : Measurable (fun X : Fin (m+2*a) → Plane => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hrw : 2*s-s = s := by ring
  have hr : intervalTrialTerm η d l s (2*s) D a f q =
      (fun X => R (z⁻¹ • (X ∘ e))) := by
    funext X
    unfold intervalTrialTerm
    dsimp only
    rw [hrw,div_self hs₀.ne']
    rfl
  rw [hr]
  exact ⟨(hRm'.comp (continuous_const_smul z⁻¹).measurable).comp hφ,
    fun β hβ X => periodic_test_unscale hz (hle ▸ hRm.2 1) (β ∘ e)
      (fun i => hβ (e i)) (X ∘ e)⟩

/-- Gaussian change of variables for an interval row and its corresponding
row in a second period. -/
public theorem intervalTrialTerm_difference (η : Mollifier) (d e : ℝ) (l L : ℝ≥0∞)
    {s : ℝ} (hs : 0 < s) (D : ℕ → ℝ) {m : ℕ} (a : ℕ)
    (f g : (Fin m → Plane) → ℝ) (q : Fin (a+1)) :
    let z := Real.sqrt s
    let f' (X : Fin m → Plane) := f (z • X)
    let g' (X : Fin m → Plane) := g (z • X)
    let F := profileTrialTest η (d/z) (ENNReal.ofReal (l.toReal/z)) 1 D f' q 1 0
    let G := profileTrialTest η (e/z) (ENNReal.ofReal (L.toReal/z)) 1 D g' q 1 0
    Measurable F → Measurable G →
    (∫ X, |intervalTrialTerm η d l s (2*s) D a f q X -
      intervalTrialTerm η e L s (2*s) D a g q X| ∂freeTupleLaw (m+2*a) (2*s)) =
      ∫ Y, |F Y-G Y| ∂freeTupleLaw (m+2*(q:ℕ)) 2 := by
  intro z f' g' F G hF hG
  have hz : 0 < z := Real.sqrt_pos.mpr hs
  have hzt : 2*s/z^2 = 2 := by
    dsimp only [z]
    rw [Real.sq_sqrt hs.le]
    field_simp
  let j : Fin (m+2*(q:ℕ)) ↪ Fin (m+2*a) := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  have hj := freeTupleLaw_rescale_marginal hz (by positivity : 0 < 2*s) j
  have hm : Measurable (fun Y => |F Y-G Y|) := continuous_abs.measurable.comp (hF.sub hG)
  have h := integral_map (μ := freeTupleLaw (m+2*a) (2*s))
    hj.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hj.map_eq,hzt] at h
  have he : 2*s-s = s := by ring
  unfold intervalTrialTerm
  dsimp only
  simp_rw [he,div_self hs.ne']
  exact h.symm

/-- The input tests in the two length units have the same integrated
absolute difference. -/
public theorem rescaledTest_difference {s : ℝ} (hs : 0 < s)
    {m : ℕ} {f g : (Fin m → Plane) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let z := Real.sqrt s
    (∫ X, |f (z • X)-g (z • X)| ∂freeTupleLaw m 1) = ∫ Y, |f Y-g Y| ∂freeTupleLaw m s := by
  intro z
  have hz : 0 < z := Real.sqrt_pos.mpr hs
  have hmap := freeTupleLaw_rescale hz hs m
  have hzt : s/z^2 = 1 := by dsimp only [z]; rw [Real.sq_sqrt hs.le,div_self hs.ne']
  have hmf : Measurable (fun X : Fin m → Plane => |f (z • X)-g (z • X)|) :=
    (continuous_abs.measurable.comp (hf.sub hg)).comp (continuous_const_smul z).measurable
  have hm : Measurable (fun X : Fin m → Plane => z⁻¹ • X) := (continuous_const_smul z⁻¹).measurable
  have h := integral_map (μ := freeTupleLaw m s) hm.aemeasurable hmf.aestronglyMeasurable
  rw [hmap,hzt] at h
  simp only [smul_smul,mul_inv_cancel₀ hz.ne',one_smul] at h
  exact h

end KPZ.Expansion
