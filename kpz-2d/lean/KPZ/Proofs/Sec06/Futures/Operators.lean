module

public import KPZ.Proofs.Sec06.Futures.Blocks
import KPZ.Proofs.Sec06.Futures.ProfileKernel

/-! The two-future operators in the proof of Lemma 6.7. Each coefficient is the sum
of the block kernels that can contribute at that degree. -/

open MeasureTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

/-- On the test side, the coefficient operator sums the two-future rows
with the Taylor coefficients and the two height factorials. -/
@[expose] public noncomputable def futureCoefficientRow (η : Mollifier) (d : ℝ)
    (l : ℝ≥0∞) (D₁ D₂ : ℕ → ℝ) (T : ℝ) (n₀ n₁ n₂ r₁ r₂ a : ℕ)
    (b : ℕ → ℕ → ℕ → ℝ) (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ)
    (Z : Fin (n₀+n₁+n₂+2*a) → Plane) : ℝ :=
  (r₁.factorial : ℝ) * r₂.factorial *
    ∑ q₁ ∈ Finset.range (a+1), ∑ q₂ ∈ Finset.range (a+1),
      if h : q₁+q₂ ≤ a then
        b q₁ q₂ a * futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f Z
      else 0

private theorem represented_futureCoefficientRow (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ a : ℕ) (b : ℕ → ℕ → ℕ → ℝ) :
    Represented (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b) := by
  classical
  unfold futureCoefficientRow
  apply Represented.mul _ measurable_const (fun _ => le_rfl)
  apply Represented.sum
  intro q₁ _
  apply Represented.sum
  intro q₂ _
  by_cases h : q₁+q₂ ≤ a
  · simp only [dite_eq_left h]
    exact (represented_futureProfileRow η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT
      n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h).mul measurable_const (fun _ => le_rfl)
  · simp only [dite_eq_right h]
    exact Represented.zero

/-- Existence of the measure-side coefficient operator and its action on
arbitrary periodic unit tests. -/
public theorem futureCoefficientOperator (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ a : ℕ) (b : ℕ → ℕ → ℕ → ℝ) :
    ∃ O : PositionMeasures (n₀+n₁+n₂+2*a) →ₗ[ℝ] PositionMeasures (n₀+n₁+n₂),
      ∀ ν, IsProjectedMeasure l (O ν) ∧ ∀ f ∈ unitTests l (n₀+n₁+n₂),
        integrateSigned (O ν) f = integrateSigned ν
          (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f) := by
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨O,hO⟩ := represented_linearMap (represented_futureCoefficientRow η hd hd₁ hl₀ hlt
    D₁ D₂ hD₁ hD₂ hT n₀ n₁ n₂ r₁ r₂ a b)
  let π := projectPositions l (n := n₀+n₁+n₂)
  refine ⟨(VectorMeasure.mapₗ π).comp O,
    fun ν => ⟨projected_map (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne' _, fun f hf => ?_⟩⟩
  change integrateSigned ((O ν).map π) f = _
  rw [integrateSigned_map_bounded _ (measurable_project _ _) hf.1 hf.2.2,
    periodic_comp_project hf.2.1, hO _ _ hf.1 ⟨1,hf.2.2⟩]

public theorem futureCoefficientRow_bound (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ r₁ r₂ a : ℕ} (b : ℕ → ℕ → ℕ → ℝ)
    {C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hB : 0 ≤ B)
    (hb : ∀ q₁ q₂, q₁+q₂ ≤ a → |b q₁ q₂ a| ≤ B)
    (h₁ : ∀ q ≤ a, ∀ f ∈ unitTests l n₁, IsPeriodicTest l (profileTrialTest η d l 1 D₁ f q T r₁) ∧
      ∀ Y, |profileTrialTest η d l 1 D₁ f q T r₁ Y| ≤ C₁)
    (h₂ : ∀ q ≤ a, ∀ f ∈ unitTests l n₂, IsPeriodicTest l (profileTrialTest η d l 1 D₂ f q T r₂) ∧
      ∀ Y, |profileTrialTest η d l 1 D₂ f q T r₂ Y| ≤ C₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    let R := futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f
    Measurable R ∧ IsPeriodicTest l R ∧
      ∀ Z, |R Z| ≤ (r₁.factorial : ℝ) * r₂.factorial * (((a:ℝ)+1)^2 * (B * (C₁*C₂))) := by
  have hrow (q₁ q₂ : ℕ) (h : q₁+q₂ ≤ a) :=
    futureProfileRow_bound η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT
      (n₀ := n₀) (n₁ := n₁) (n₂ := n₂) (r₁ := r₁) (r₂ := r₂)
      h hC₂ (h₁ q₁ (by omega)) (h₂ q₂ (by omega)) f hf
  refine ⟨represented_measurable (represented_futureCoefficientRow η hd hd₁ hl hlt
    D₁ D₂ hD₁ hD₂ hT n₀ n₁ n₂ r₁ r₂ a b) hf.1 ⟨1,hf.2.2⟩, ?_, ?_⟩
  · intro β hβ X
    unfold futureCoefficientRow
    congr 1
    apply Finset.sum_congr rfl
    intro q₁ _
    apply Finset.sum_congr rfl
    intro q₂ _
    split_ifs with h
    · exact congrArg (b q₁ q₂ a * ·) ((hrow q₁ q₂ h).2.1 β hβ X)
    · rfl
  · intro Z
    let B₀ := B * (C₁*C₂)
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    let S := Finset.range (a+1)
    let g (q₁ q₂ : ℕ) :=
      if h : q₁+q₂ ≤ a then b q₁ q₂ a *
        futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f Z else 0
    have hg (q₁ q₂ : ℕ) : |g q₁ q₂| ≤ B₀ := by
      by_cases h : q₁+q₂ ≤ a
      · simp only [g, dite_eq_left h, abs_mul]
        exact mul_le_mul (hb q₁ q₂ h) ((hrow q₁ q₂ h).2.2 _) (abs_nonneg _) hB
      · simp only [g, dite_eq_right h, abs_zero]
        exact hB₀
    change |(r₁.factorial : ℝ) * r₂.factorial * ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r₁.factorial : ℝ) * r₂.factorial)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ q₁ ∈ S, ∑ q₂ ∈ S, |g q₁ q₂| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₁ _ =>
          Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, B₀ := Finset.sum_le_sum fun q₁ _ =>
        Finset.sum_le_sum fun q₂ _ => hg q₁ q₂
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, S, Finset.card_range, Nat.cast_add,
        Nat.cast_one, B₀]; ring

/-- Evaluating a coefficient operator on a product test gives the coefficient
formula in the statement. -/
public theorem integrate_futureCoefficientRow_blockTest (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ r₁ r₂ a : ℕ} (b : ℕ → ℕ → ℕ → ℝ)
    (ν : PositionMeasures (n₀+n₁+n₂+2*a))
    {f₀ : (Fin n₀ → Plane) → ℝ} {f₁ : (Fin n₁ → Plane) → ℝ} {f₂ : (Fin n₂ → Plane) → ℝ}
    (h₀ : f₀ ∈ unitTests l n₀) (h₁ : f₁ ∈ unitTests l n₁) (h₂ : f₂ ∈ unitTests l n₂) :
    integrateSigned ν (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b
      (blockTest f₀ f₁ f₂)) =
      (r₁.factorial : ℝ) * r₂.factorial *
        ∑ q₁ ∈ Finset.range (a+1), ∑ q₂ ∈ Finset.range (a+1),
          if h : q₁+q₂ ≤ a then b q₁ q₂ a * integrateSigned ν (fun Z =>
            f₀ (block (o := 0) (by omega) Z) *
            profileTrialTest η d l 1 D₁ f₁ q₁ T r₁ (block (o := n₀) (by omega) Z) *
            profileTrialTest η d l 1 D₂ f₂ q₂ T r₂ (block (o := n₀+n₁+2*q₁) (by omega) Z))
          else 0 := by
  classical
  let f := blockTest f₀ f₁ f₂
  have hf := blockTest_unit h₀ h₁ h₂
  let g (q₁ q₂ : ℕ) (Z : Fin (n₀+n₁+n₂+2*a) → Plane) :=
    if h : q₁+q₂ ≤ a then b q₁ q₂ a *
      futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f Z else 0
  let S := Finset.range (a+1)
  have hi (q₁ q₂ : ℕ) : ν.Integrable (g q₁ q₂) := by
    by_cases h : q₁+q₂ ≤ a
    · have hR := represented_futureProfileRow η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT
        n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h
      obtain ⟨M,hM⟩ := represented_bounded hR hf.1 ⟨1,hf.2.2⟩
      simp only [g, dite_eq_left h]
      exact (signedIntegrable_bounded ν (represented_measurable hR hf.1 ⟨1,hf.2.2⟩) hM).const_mul _
    · simp [g, h]
  change integrateSigned ν (fun Z => (r₁.factorial : ℝ) * r₂.factorial *
    ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂ Z) = _
  unfold integrateSigned
  have he : ν.integral (fun Z => ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂ Z) (ContinuousLinearMap.mul ℝ ℝ) =
      ∑ q₁ ∈ S, ∑ q₂ ∈ S, ν.integral (g q₁ q₂) (ContinuousLinearMap.mul ℝ ℝ) := by
    rw [VectorMeasure.integral_finsetSum S (fun q₁ _ =>
      VectorMeasure.Integrable.fun_finsetSum S (fun q₂ _ => hi q₁ q₂))]
    apply Finset.sum_congr rfl
    intro q₁ _
    exact VectorMeasure.integral_finsetSum S (fun q₂ _ => hi q₁ q₂)
  have hh := VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ)
    ((r₁.factorial : ℝ) * r₂.factorial) (fun Z => ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂ Z)
  simp only [smul_eq_mul] at hh
  rw [hh, he]
  congr 1
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro q₂ _
  by_cases h : q₁+q₂ ≤ a
  · simp only [g, dite_eq_left h]
    have hh := VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ) (b q₁ q₂ a)
      (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f)
    simp only [smul_eq_mul] at hh
    rw [hh]
    congr 1
    apply congrArg (fun z => ν.integral z (ContinuousLinearMap.mul ℝ ℝ))
    exact funext (futureProfileRow_blockTest η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT h h₁ h₂)
  · simp [g, h]

end KPZ.Futures
