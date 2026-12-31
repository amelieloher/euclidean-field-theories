module

public import SigmaModel.Statements.Step.Contract

/-! The fixed noise event in the Gaussian-tail estimate (L1820–L1823). -/

public section

namespace SigmaModel.StepTail

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (P : Finset G')

/-- The calm event is measurable, since it tests finitely many continuous quadratic functions. -/
theorem calm_measurable (K : ℝ) : MeasurableSet (X.calm P K) := by
  classical
  have he : X.calm P K = ⋂ y : X.free P ∅,
      {Z | ∑ i : Fin n, Z (y, i) ^ 2 ≤ X.p ^ 2 / K} := by
    ext Z
    simp [StepOn.calm]
  rw [he]
  apply MeasurableSet.iInter
  intro y
  apply measurableSet_le _ measurable_const
  exact (continuous_finsetSum _ fun i _ => (continuous_apply (y, i)).pow 2).measurable

/-- A large site vector forces at least one large scalar coordinate. -/
theorem calm_compl_subset (K : ℝ) (hK : 0 < K) (hn : 0 < n) (hp : 0 ≤ X.p) :
    (X.calm P K)ᶜ ⊆ {Z | X.p / Real.sqrt ((n : ℝ) * K) < ‖Z‖} := by
  intro Z hZ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : 0 < (n : ℝ) * K := mul_pos hn' hK
  let t := X.p / Real.sqrt ((n : ℝ) * K)
  have ht : 0 ≤ t := div_nonneg hp (Real.sqrt_nonneg _)
  change t < ‖Z‖
  by_contra! hz
  apply hZ
  intro y
  have h (i : Fin n) : Z (y, i) ^ 2 ≤ t ^ 2 := by
    have ha := (norm_le_pi_norm Z (y, i)).trans hz
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) ha 2
  calc
    _ ≤ ∑ _ : Fin n, t ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = X.p ^ 2 / K := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [t]
      rw [div_pow, Real.sq_sqrt hk.le]
      field_simp

end SigmaModel.StepTail
