module

public import SigmaModel.Statements.Exp.WeightContinuity
import SigmaModel.Proofs.Exp.Invariant.Sample

/-! # Common-law value comparison for WeightFactorContinuity (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

open MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- A pointwise integrand modulus passes through the mixed integral with the finite draw count. -/
theorem mixed_value_difference (X Y : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : X.WeightWithIntegrable Y C) (hY : Y.WeightWithIntegrable Y C)
    (h : let B := Bg.Polymer.supportUnion Y.supp C
      let m := StepOn.patternOf C
      ∀ σ : Y.drawn B m → Option Y.g.block, ∀ q : Config G n,
        ‖X.integrand B C V (Y.choice B m σ) q -
          Y.integrand B C V (Y.choice B m σ) q‖ ≤ ε) :
    let B := Bg.Polymer.supportUnion Y.supp C
    let m := StepOn.patternOf C
    ‖X.weightWith Y C V - Y.selections.weight C V‖ ≤
      (Fintype.card (Y.drawn B m → Option Y.g.block) : ℝ) * ε := by
  intro B m
  let μ := productUnif (Y.fixed B m) n
  let ν := Y.noise n B m
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure μ := by dsimp [μ, productUnif]; infer_instance
  let : IsProbabilityMeasure ν := ExpInvariant.probability_noise Y B m
  unfold StepOn.weightWith StepOn.selections StepOn.weightIn
  dsimp only
  split
  · rename_i hgood
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ σ : Y.drawn B m → Option Y.g.block,
        ‖(∫ η, ∫ Z, X.integrand B C V (Y.choice B m σ) (Y.sample B m V η Z) ∂ν ∂μ) -
          (∫ η, ∫ Z, Y.integrand B C V (Y.choice B m σ) (Y.sample B m V η Z) ∂ν ∂μ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _σ : Y.drawn B m → Option Y.g.block, ε := by
        apply Finset.sum_le_sum
        intro σ _
        let f := fun p : Config (Y.fixed B m) n × (Y.free B m × Fin n → ℝ) =>
          X.integrand B C V (Y.choice B m σ) (Y.sample B m V p.1 p.2)
        let g := fun p : Config (Y.fixed B m) n × (Y.free B m × Fin n → ℝ) =>
          Y.integrand B C V (Y.choice B m σ) (Y.sample B m V p.1 p.2)
        have hf : Integrable f (μ.prod ν) := hX V hgood σ
        have hg : Integrable g (μ.prod ν) := hY V hgood σ
        rw [← integral_prod f hf, ← integral_prod g hg, ← integral_sub hf hg]
        have hi : ‖∫ p, f p - g p ∂(μ.prod ν)‖ ≤ ε := by
          refine (norm_integral_le_of_norm_le_const (μ := μ.prod ν)
            (Filter.Eventually.of_forall fun p => h σ (Y.sample B m V p.1 p.2))).trans_eq ?_
          simp
        exact hi
      _ = _ := by simp [nsmul_eq_mul]
  · simp only [sub_self, norm_zero]
    positivity

open Classical in
/-- The draw count is bounded using only the fixed geometry of the selection. -/
theorem draw_count_bound (Y : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) :
    Fintype.card (Y.drawn B m → Option Y.g.block) ≤ (Y.g.block.card + 1) ^ B.card := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by omega) (Finset.card_filter_le _ _)

end SigmaModel.WeightFactor
