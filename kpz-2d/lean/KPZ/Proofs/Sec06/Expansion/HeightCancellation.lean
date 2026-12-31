module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.HeightDegree
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.Futures.ProfileKernel
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! The two height degrees give exact vanishing of the finite coefficients
when they alone exceed the available insertion degrees, Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial Foundations

private theorem represented_zero_test {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {F : (E → ℝ) → A → ℝ} (hF : Represented F) (a : A) : F 0 a = 0 := by
  obtain ⟨κ,ρ,_,_,h⟩ := hF
  rw [h _ measurable_zero ⟨0,fun _ => by simp⟩]
  simp only [Pi.zero_apply, integral_zero,sub_zero]

/-- Every pair of trial rows vanishes under the height-degree obstruction. -/
public theorem futureCoefficientRow_height_zero (η : Mollifier) {d : ℝ} (hd : 0 < d)
    (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (D₁ D₂ : ℕ → ℝ) (hD₁ : ∀ q, D₁ q ∈ Ioc (0:ℝ) 1) {T : ℝ} (hT : 0 ≤ T)
    (n₀ n₁ n₂ r₁ r₂ a j : ℕ) (haj : a ≤ j)
    (hdeg : 2*j < r₁+r₂ ∨ j < (if 0 < r₁ then 1 else 0)+(if 0 < r₂ then 1 else 0))
    (b : ℕ → ℕ → ℕ → ℝ) (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) :
    futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f = 0 := by
  funext Z
  unfold futureCoefficientRow
  have hh (q₁ q₂ : ℕ) (h : q₁+q₂ ≤ a) :
      futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f Z = 0 := by
    rcases futureDegree_obstruction (h.trans haj) hdeg with hh | hh
    · unfold futureProfileRow
      dsimp only
      rw [profileTrialTest_eq_zero_of_degree η d l 1 D₁ _ q₁ r₁ hh T]
      rfl
    · unfold futureProfileRow
      simp only [profileTrialTest_eq_zero_of_degree η d l 1 D₂ _ q₂ r₂ hh T,Pi.zero_apply]
      exact represented_zero_test (profileTrial_represented η hd hd₁
        (zero_lt_one.trans_le hl) hlt one_pos hT D₁ hD₁ n₁ q₁ r₁) _
  have hterm (q₁ q₂ : ℕ) : (if h : q₁+q₂ ≤ a then
      b q₁ q₂ a * futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f Z else 0) = 0 := by
    split
    · rw [hh,mul_zero]
    · rfl
  simp only [hterm,Finset.sum_const_zero,mul_zero,Pi.zero_apply]

/-- All the interval coefficients are projected, as each summand is
a transfer of a projected coefficient from a later time. -/
public theorem PolynomialData.interval_projected {η : Mollifier} {K n N n₀ n₁ n₂ r₁ r₂ : ℕ}
    {A : ℝ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ} {d T : ℝ} {l : ℝ≥0∞}
    {P : ℕ → PositionMeasures (n₀+n₁+n₂)}
    (D : PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hs : 0 < smoothingSchedule l T N) :
    ∀ p i m j, p+i ≤ N → m+2*j ≤ n+2*K → j ≤ K →
      IsProjectedMeasure l (intervalCoefficient D.intervalMap
        (freePositions l (smoothingSchedule l T N)) i p m j) := by
  intro p
  induction p with
  | zero =>
    intro i m j _ _ _
    simp only [intervalCoefficient]
    split
    · exact freePositions_projected hl hlt hs m
    · exact projected_zero l m
  | succ p ih =>
    intro i m j hi hm hj
    rw [intervalCoefficient]
    apply projected_sum
    intro a ha
    have haj := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hν := ih (i+1) (m+2*a) (j-a) (by omega) (by omega) (by omega)
    exact ((D.interval i m (by omega) (by omega) a (haj.trans hj)).2 _ hν).1

/-- Height-degree cancellations hold for arbitrary tests at the level of
the finite observation coefficients. -/
public theorem PolynomialData.height_zero {η : Mollifier} {K n N n₀ n₁ n₂ r₁ r₂ : ℕ}
    {A : ℝ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ} {d T : ℝ} {l : ℝ≥0∞}
    {P : ℕ → PositionMeasures (n₀+n₁+n₂)}
    (D : PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hT : 0 ≤ T) (hs : 0 < smoothingSchedule l T N)
    (hm : n₀+n₁+n₂ ≤ n) (hα : ∀ q, 0 ≤ αo n₁ r₁ q) {j : ℕ} (hj : j ≤ K)
    (hdeg : 2*j < r₁+r₂ ∨ j < (if 0 < r₁ then 1 else 0)+(if 0 < r₂ then 1 else 0)) :
    P j = 0 := by
  rw [D.polynomial,observationPolynomialCoefficient]
  refine Finset.sum_eq_zero fun a ha => ?_
  have haj := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hν := D.interval_projected hl hlt hs N 0 (n₀+n₁+n₂+2*a) (j-a)
    (by omega) (by omega) (by omega)
  obtain ⟨hρ,hact⟩ := (D.output a (haj.trans hj)).2 _ hν
  apply OneStep.projected_ext projectedPositionVariation hl hlt hρ (projected_zero _ _)
  intro f hf hp hb
  rw [hact f ⟨hf,hp,hb⟩,futureCoefficientRow_height_zero η hd hd₁ hl hlt _ _
    (fun q => ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (hα q) (Nat.cast_nonneg N)))⟩) hT _ _ _ _ _ _ j haj hdeg]
  change VectorMeasure.integral _ (fun _ => 0) _ = VectorMeasure.integral 0 f _
  rw [VectorMeasure.integral_zero_vectorMeasure,VectorMeasure.integral_zero]

end KPZ.Expansion
