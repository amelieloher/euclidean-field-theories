module

public import SigmaModel.Statements.Entropy.Analytic
public import SigmaModel.Proofs.Entropy.Cumulant.LogTaylor
public import Mathlib.Analysis.Convex.Integral

/-!
# One-sided log MGF estimate
P2:L5362–5368. Normalization by the high absolute moment makes all constants
independent of the pointwise bound of the variable.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg.Cumulants

namespace SigmaModel
namespace EntropyCumulant

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem integrable_power {Y : X → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ x, |Y x| ≤ M) (k : ℕ) :
    Integrable (fun x => Y x ^ k) μ := by
  apply Integrable.of_bound ((hY.pow_const k).aestronglyMeasurable) (M ^ k)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) k

private theorem integrable_abs_power {Y : X → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ x, |Y x| ≤ M) (k : ℕ) :
    Integrable (fun x => |Y x| ^ k) μ :=
  integrable_power μ (by simpa only [Real.norm_eq_abs] using hY.norm)
    (by simpa using hM) k

private theorem integrable_exp_mul {Y : X → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ x, |Y x| ≤ M) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => Real.exp (r * Y x)) μ := by
  apply Integrable.of_bound ((measurable_const.mul hY).exp.aestronglyMeasurable) (Real.exp (r * M))
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hr.le)

private theorem moment_bound {Y : X → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ x, |Y x| ≤ M) {s : ℕ}
    (hs : (∫ x, |Y x| ^ s ∂μ) ≤ 1) {k : ℕ} (hk : k ≤ s) :
    |∫ x, Y x ^ k ∂μ| ≤ 2 := by
  have hi := integrable_abs_power μ hY hM k
  have hj := integrable_abs_power μ hY hM s
  have hp (x : X) : |Y x| ^ k ≤ 1 + |Y x| ^ s := by
    by_cases h : |Y x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hk).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∫ x, |Y x| ^ k ∂μ := by
      simpa only [Real.norm_eq_abs, abs_pow] using
        norm_integral_le_integral_norm (μ := μ) (fun x => Y x ^ k)
    _ ≤ ∫ x, (1 + |Y x| ^ s) ∂μ :=
      integral_mono hi ((integrable_const _).add hj) hp
    _ ≤ _ := by rw [integral_add (integrable_const _) hj]; simp; linarith

private theorem mgf_ge_taylor {Y : X → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ x, |Y x| ≤ M) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    momentTaylor (2 * m + 1) (fun j => ∫ x, Y x ^ j ∂μ) r ≤
      ∫ x, Real.exp (r * Y x) ∂μ := by
  have hi (k : ℕ) : Integrable (fun x => (r * Y x) ^ k / (k.factorial : ℝ)) μ := by
    simp only [mul_pow, div_eq_mul_inv]
    exact ((integrable_power μ hY hM k).const_mul _).mul_const _
  have h := integral_mono (integrable_finsetSum _ (fun k _ => hi k))
    (integrable_exp_mul μ hY hM hr) (fun x => exp_odd_taylor_le m (r * Y x))
  rw [integral_finsetSum _ (fun k _ => hi k)] at h
  convert h using 1
  unfold momentTaylor
  apply sum_congr rfl
  intro k _
  simp only [mul_pow, div_eq_mul_inv, integral_mul_const, integral_const_mul]
  ring

private theorem log_mgf_jensen {Y : X → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ x, |Y x| ≤ M) {r : ℝ} (hr : 0 < r)
    (hmean : |∫ x, Y x ∂μ| ≤ 2) :
    -2 * r ≤ Real.log (∫ x, Real.exp (r * Y x) ∂μ) := by
  have hi := integrable_exp_mul μ hY hM hr
  have hj : Integrable (fun x => r * Y x) μ := by
    simpa using (integrable_power μ hY hM 1).const_mul r
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hj hi
  have hl := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, integral_const_mul] at hl
  exact (by nlinarith [(abs_le.mp hmean).1] : -2 * r ≤ r * ∫ x, Y x ∂μ).trans hl

private theorem pow_le_scaled_power {δ r : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hr : δ ≤ r) {k n : ℕ} (hk : k ≤ n) :
    r ^ k ≤ (δ⁻¹) ^ n * r ^ n := by
  have hr₀ : 0 ≤ r := hδ.le.trans hr
  have hdiv : 1 ≤ r / δ := (le_div_iff₀ hδ).mpr (by simpa using hr)
  have hle : r ≤ r / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  calc
    _ ≤ (r / δ) ^ k := pow_le_pow_left₀ hr₀ hle _
    _ ≤ (r / δ) ^ n := pow_le_pow_right₀ hdiv hk
    _ = _ := by rw [div_eq_mul_inv, mul_pow, mul_comm]

private theorem large_taylor_bound (m : ℕ) (a : ℕ → ℝ) (ha : ∀ j ≤ m, |a j| ≤ 2)
    {δ r : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hr : δ ≤ r) :
    (∑ k ∈ Icc 1 m, subsetCumulant (fun B : Finset (Fin k) => a B.card) univ *
      r ^ k / (k.factorial : ℝ)) + 2 * r ≤
      (2 + ∑ k ∈ Icc 1 m, partitionBudget k 2) * δ⁻¹ ^ (m + 1) * r ^ (m + 1) := by
  have hr₀ : 0 ≤ r := hδ.le.trans hr
  let D := δ⁻¹ ^ (m + 1) * r ^ (m + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h (k : ℕ) (hk : k ∈ Icc 1 m) :
      subsetCumulant (fun B : Finset (Fin k) => a B.card) univ *
        r ^ k / (k.factorial : ℝ) ≤ partitionBudget k 2 * D := by
    have hc := subsetCumulant_bound k (fun B => a B.card) (D := 2)
      (fun B => ha _ ((by simpa using card_le_univ (s := B) : B.card ≤ k).trans
        (mem_Icc.mp hk).2))
    have hp := pow_le_scaled_power hδ hδ₁ hr (k := k) (n := m + 1) (by
      have := (mem_Icc.mp hk).2
      omega)
    have hB := partitionBudget_nonneg k (D := 2) (by norm_num)
    have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ partitionBudget k 2 * r ^ k :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (pow_nonneg hr₀ _)
      _ ≤ partitionBudget k 2 * D := mul_le_mul_of_nonneg_left hp hB
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hB hD) hfac
  have hsum := sum_le_sum h
  rw [← sum_mul] at hsum
  have hp := pow_le_scaled_power hδ hδ₁ hr (k := 1) (n := m + 1) (by omega)
  rw [pow_one] at hp
  change r ≤ D at hp
  calc
    _ ≤ (∑ k ∈ Icc 1 m, partitionBudget k 2) * D + 2 * D := by linarith
    _ = _ := by dsimp [D]; ring

private theorem normalized_log_lower (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (Y : X → ℝ), Measurable Y →
      (∃ M : ℝ, ∀ x, |Y x| ≤ M) → (∫ x, |Y x| ^ (2 * m + 2) ∂μ) ≤ 1 →
      ∀ r : ℝ, 0 < r →
        (∑ k ∈ Icc 1 m, Bg.jointCumulant μ (fun _ : Fin k => Y) *
          r ^ k / (k.factorial : ℝ)) - C * r ^ (m + 1) ≤
          Real.log (∫ x, Real.exp (r * Y x) ∂μ) := by
  let N := 2 * m + 1
  let δ : ℝ := 1 / (4 * (N + 1 : ℝ))
  let C₁ := partitionBudget (m + 1) (4 * (N + 1 : ℝ) * (N + 1 : ℝ) ^ (m + 1))
  let C₂ := (2 + ∑ k ∈ Icc 1 m, partitionBudget k 2) * δ⁻¹ ^ (m + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hC₁ : 0 ≤ C₁ := partitionBudget_nonneg _ (by positivity)
  have hC₂ : 0 ≤ C₂ := by
    apply mul_nonneg _ (by positivity)
    have h := sum_nonneg (s := Icc 1 m) (fun k _ => partitionBudget_nonneg k (D := 2) (by norm_num))
    linarith
  refine ⟨1 + C₁ + C₂, by linarith, ?_⟩
  intro X _ μ _ Y hY ⟨M, hM⟩ hs r hr
  let a (k : ℕ) := ∫ x, Y x ^ k ∂μ
  have h₀ : a 0 = 1 := by simp [a]
  have ha (k : ℕ) (hk : k ≤ N) : |a k| ≤ 2 := moment_bound μ hY hM hs (by dsimp [N] at hk; omega)
  simp_rw [cumulant_moments]
  by_cases hr' : r ≤ δ
  · have hl := log_momentTaylor_lower m N (by dsimp [N]; omega) a h₀ ha hr hr'
    have hp := momentTaylor_pos h₀ ha (r := r) (by rw [abs_of_pos hr]; exact hr')
    have hlog := Real.log_le_log (by linarith : 0 < momentTaylor N a r)
      (mgf_ge_taylor μ hY hM m hr)
    change _ - (1 + C₁ + C₂) * r ^ (m + 1) ≤ _
    have hC := mul_le_mul_of_nonneg_right (show C₁ ≤ 1 + C₁ + C₂ by linarith)
      (pow_nonneg hr.le (m + 1))
    exact (sub_le_sub_left hC _).trans (hl.trans hlog)
  · have hlarge := large_taylor_bound m a (fun k hk => ha k (by dsimp [N]; omega))
      hδ hδ₁ (le_of_not_ge hr')
    have hj := log_mgf_jensen μ hY hM hr (by simpa [a] using ha 1 (by dsimp [N]; omega))
    have hC := mul_le_mul_of_nonneg_right (show C₂ ≤ 1 + C₁ + C₂ by linarith)
      (pow_nonneg hr.le (m + 1))
    change _ + 2 * r ≤ C₂ * r ^ (m + 1) at hlarge
    change _ - (1 + C₁ + C₂) * r ^ (m + 1) ≤ _
    linarith

omit [IsProbabilityMeasure μ] in
private theorem normalized_moment {Y : X → ℝ} (s : ℕ) (hs : 0 < s)
    (B : ℝ) (hB : B = (1 + ∫ x, |Y x| ^ s ∂μ) ^ (1 / (s : ℝ))) :
    0 < B ∧ (∫ x, |Y x / B| ^ s ∂μ) ≤ 1 := by
  have hE : 0 ≤ ∫ x, |Y x| ^ s ∂μ := integral_nonneg fun x => by positivity
  have hA : 0 < 1 + ∫ x, |Y x| ^ s ∂μ := by linarith
  have hBpos : 0 < B := hB ▸ Real.rpow_pos_of_pos hA _
  have hBs : B ^ s = 1 + ∫ x, |Y x| ^ s ∂μ := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [one_div_mul_cancel hs', Real.rpow_one]
  refine ⟨hBpos, ?_⟩
  simp only [abs_div, abs_of_pos hBpos, div_pow, integral_div, hBs]
  exact (div_le_iff₀ hA).mpr (by linarith)

end EntropyCumulant

theorem EntropyLogLower.proof : EntropyLogLower.Stmt := by
  intro m _
  obtain ⟨C, hC, hnorm⟩ := EntropyCumulant.normalized_log_lower m
  refine ⟨C, hC, ?_⟩
  intro X _ μ _ Y hY ⟨M, hM⟩ t ht _
  dsimp only
  let s := 2 * m + 2
  let B : ℝ := (1 + ∫ x, |Y x| ^ s ∂μ) ^ (1 / (s : ℝ))
  let Z := fun x => Y x / B
  obtain ⟨hB, hmoment⟩ := EntropyCumulant.normalized_moment μ s (by dsimp [s]; omega) B rfl
  have hZ : Measurable Z := hY.div_const B
  have hZM : ∀ x, |Z x| ≤ M / B := by
    intro x
    dsimp [Z]
    rw [abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (hM x) hB.le
  have h := hnorm X μ Z hZ ⟨M / B, hZM⟩ hmoment (t * B) (mul_pos ht hB)
  have hYeq : (fun x => B * Z x) = Y := by
    funext x
    dsimp [Z]
    field_simp
  have hsums (k : ℕ) :
      Bg.jointCumulant μ (fun _ : Fin k => Z) * (t * B) ^ k =
        Bg.jointCumulant μ (fun _ : Fin k => Y) * t ^ k := by
    have hc := EntropyCumulant.cumulant_scale μ Z k B
    rw [hYeq] at hc
    rw [hc, mul_pow]
    ring
  have he : (fun x => Real.exp (t * B * Z x)) = fun x => Real.exp (t * Y x) := by
    funext x
    congr 1
    rw [mul_assoc, congrFun hYeq x]
  simp_rw [hsums, he] at h
  exact h

end SigmaModel
