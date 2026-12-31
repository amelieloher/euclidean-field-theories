module

public import SigmaModel.Statements.Prob.Jump
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# ProbJumpInverse
P2:L2082–2087. Geometric contraction of the centred Markov iterates and
termwise integration of the discrete resolvent.

-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

theorem ProbJumpInverse.proof : ProbJumpInverse.Stmt := by
  intro S _ P _ μ _ w adj ε D hε hε1 hD hμ hw hpath hcon f C hC hf ⟨M, hM⟩ hedge P' f'
  let ρ : ℝ := 1 - ε / 2
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  let F : ℕ → S → ℝ := fun k x => probMarkovIterate P' f' k ((), x)
  have hF0 : ∀ x, F 0 x = f x - ∫ y, f y ∂μ := fun x => rfl
  have hFs : ∀ k x, F (k+1) x = ∫ y, F k y ∂P x := fun k x => by
    change ∫ y, _ ∂(P' ((), x)) = _
    rw [Kernel.comap_apply]
  have hbd : ∀ (h : S → ℝ), Measurable h → (∃ B, ∀ x, |h x| ≤ B) →
      ∀ (ν : Measure S) [IsProbabilityMeasure ν], Integrable h ν := by
    rintro h hh ⟨B, hB⟩ ν _
    exact Integrable.of_bound hh.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hint : ∀ (h : S → ℝ), Measurable h → (∃ B, ∀ x, |h x| ≤ B) →
      ∫ x, ∫ y, h y ∂P x ∂μ = ∫ x, h x ∂μ := by
    intro h hh hb
    conv_rhs => rw [← hμ]
    have hi : Integrable h (μ.bind P) := by rw [hμ]; exact hbd h hh hb μ
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    rw [Kernel.integral_comp hi, Kernel.const_apply]
  have main : ∀ k, Measurable (F k) ∧ (∃ B, ∀ x, |F k x| ≤ B) ∧
      (∫ x, F k x ∂μ) = 0 ∧ ∀ x y, adj x y → |F k x - F k y| ≤ (ρ ^ k * C) * w x y := by
    intro k
    induction k with
    | zero =>
      refine ⟨hf.sub_const _, ⟨M + |∫ y, f y ∂μ|, fun x => ?_⟩, ?_, ?_⟩
      · rw [hF0]; exact (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
      · simp_rw [hF0]
        rw [integral_sub (hbd f hf ⟨M, hM⟩ μ) (integrable_const _)]
        simp
      · intro x y hxy
        rw [hF0, hF0]
        simpa using hedge x y hxy
    | succ k ih =>
      obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ih
      refine ⟨?_, ⟨B, fun x => ?_⟩, ?_, ?_⟩
      · have : F (k+1) = fun x => ∫ y, F k y ∂P x := funext (hFs k)
        rw [this]
        exact (h1.stronglyMeasurable.integral_kernel).measurable
      · rw [hFs]
        have := norm_integral_le_of_norm_le_const (μ := P x) (C := B)
          (f := F k) (Filter.Eventually.of_forall hB)
        simpa using this
      · simp_rw [hFs]; rw [hint _ h1 ⟨B, hB⟩, h3]
      · intro x y hxy
        rw [hFs, hFs]
        have := hcon (F k) (ρ ^ k * C) (by positivity) h1 ⟨B, hB⟩ h4 x y hxy
        refine this.trans (le_of_eq ?_)
        simp only [ρ]; ring
  have hsup : ∀ k x, |F k x| ≤ ρ ^ k * (C * D) := by
    intro k x
    obtain ⟨h1, hB, h3, h4⟩ := main k
    have h5 := hpath (F k) (ρ ^ k * C) (by positivity) h4
    have h6 : F k x = ∫ y, (F k x - F k y) ∂μ := by
      rw [integral_sub (integrable_const _) (hbd _ h1 hB μ), h3]
      simp
    rw [h6]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := ρ ^ k * C * D)
      (f := fun y => F k x - F k y) (Filter.Eventually.of_forall fun y => h5 x y)
    simpa [mul_assoc] using this
  have hgeo (B : ℝ) : HasSum (fun k => ε * (ρ ^ k * B)) (2 * B) := by
    have h1 := ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_right B).mul_left ε
    have h2 : ε * ((1 - ρ)⁻¹ * B) = 2 * B := by
      have : 1 - ρ = ε / 2 := by simp only [ρ]; ring
      rw [this]; field_simp
    rwa [h2] at h1
  have hle : ∀ k x, ‖ε * F k x‖ ≤ ε * (ρ ^ k * (C * D)) := fun k x => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hε, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hsup k x) hε.le
  have hsum : ∀ x, Summable fun k => ε * F k x := fun x =>
    Summable.of_norm_bounded (hgeo (C * D)).summable fun k => hle k x
  let g : S → ℝ := fun x => ∑' k, ε * F k x
  have hgm : Measurable g := Measurable.tsum fun k => (main k).1.const_mul ε
  have hgb : ∀ x, |g x| ≤ 2 * C * D := by
    intro x
    rw [mul_assoc]
    exact tsum_of_norm_bounded (hgeo (C * D)) fun k => hle k x
  have hintg : ∀ (ν : Measure S) [IsProbabilityMeasure ν],
      ∫ x, g x ∂ν = ∑' k, ε * ∫ x, F k x ∂ν := by
    intro ν _
    have hb : ∀ k, Integrable (fun x => ε * F k x) ν := fun k =>
      (hbd _ (main k).1 (main k).2.1 ν).const_mul ε
    have h1 := integral_tsum_of_summable_integral_norm (μ := ν) (F := fun k x => ε * F k x) hb
      (Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => by
        calc
          (∫ x, ‖ε * F k x‖ ∂ν) ≤ ∫ _, ε * (ρ ^ k * (C * D)) ∂ν :=
            integral_mono (hb k).norm (integrable_const _) fun x => hle k x
          _ = ε * (ρ ^ k * (C * D)) := by simp) (hgeo (C * D)).summable)
    simp only [g]
    rw [← h1]
    exact tsum_congr fun k => integral_const_mul _ _
  refine ⟨g, hgm, hgb, fun x => ⟨hsum x, rfl⟩, ?_, ?_, ?_⟩
  · rw [hintg μ]
    simp [(main _).2.2.1]
  · intro x
    rw [hintg (P x)]
    have h1 : g x = ε * F 0 x + ∑' k, ε * F (k+1) x := (hsum x).tsum_eq_zero_add
    rw [h1, hF0]
    simp_rw [hFs]
    ring
  · intro x y hxy
    have h1 : g x - g y = ∑' k, (ε * F k x - ε * F k y) :=
      ((hsum x).tsum_sub (hsum y)).symm
    rw [h1, ← Real.norm_eq_abs, mul_assoc]
    refine tsum_of_norm_bounded (hgeo (C * w x y)) fun k => ?_
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos hε, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (((main k).2.2.2 x y hxy).trans (le_of_eq (by ring))) hε.le

end SigmaModel
