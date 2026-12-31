module

public import SigmaModel.Proofs.Step.WindowRetained.CalmMargins
public import SigmaModel.Proofs.Exp.SquareTangent.Jets
public import SigmaModel.Proofs.Step.Tail.Calm

/-! The calm event implies the local prediction noise hypothesis, L2026–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Choosing the calm constant at least the square of the prediction constant makes
the entire ambient site vector meet the margin hypothesis. -/
theorem calm_noise_bound (B : Finset G') (Z : X.free B ∅ × Fin n → ℝ)
    {K K₀ : ℝ} (hK₀ : 0 < K₀) (hK : K₀ ^ 2 ≤ K) (hp : 0 ≤ X.p)
    (hZ : Z ∈ X.calm B K) (x : X.free B ∅) :
    ‖(WithLp.toLp 2 fun i => Z (x,i) : Amb n)‖ ≤ K₀⁻¹ * X.p := by
  have hK' : 0 < K := (sq_pos_of_pos hK₀).trans_le hK
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ X.p ^ 2 / K := hZ x
    _ ≤ X.p ^ 2 / K₀ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hK₀) hK
    _ = (K₀⁻¹ * X.p) ^ 2 := by rw [div_eq_mul_inv, mul_pow, inv_pow, mul_comm]

/-- The same bound holds for the projected noise at any parent spin. -/
theorem calm_projected_noise (B : Finset G') (V : Config G' n)
    (Z : X.free B ∅ × Fin n → ℝ)
    {K K₀ : ℝ} (hK₀ : 0 < K₀) (hK : K₀ ^ 2 ≤ K) (hp : 0 ≤ X.p)
    (hZ : Z ∈ X.calm B K) (x : X.free B ∅) :
    ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ≤ K₀⁻¹ * X.p :=
  (ExpSquareTangent.norm_tang_le (X.parent V x) _).trans
    (calm_noise_bound X B Z hK₀ hK hp hZ x)

/-- The prediction estimates at all interior blocks give the read margins for the whole
unmarked sampled region. -/
theorem calm_margins_of_prediction (B Q : Finset G') (V : Config G' n)
    (Z : X.free B ∅ × Fin n → ℝ)
    {K K₀ : ℝ} (hK₀ : 0 < K₀) (hK : K₀ ^ 2 ≤ K) (hp : 0 ≤ X.p)
    (hZ : Z ∈ X.calm B K) (hQ : Q ⊆ B)
    (hV : ∀ e ∈ X.T'.bondsIn Q, ‖X.T'.diff V e‖ < 4 * X.u')
    (hM : ∀ o, wide X.g X.T' X.M 1 {o} ⊆ B →
      X.IsGood ⟨B,∅,V,X.parent V⟩ (wide X.g X.T' X.M 1 {o}) →
      (∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
        ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ≤ K₀⁻¹ * X.p) →
      (∀ e, endWeight X.g X.T X.T' e o ≠ 0 →
        ‖X.T.diff (X.calmState B V Z).q e‖ < X.u / 8) ∧
      ∀ x ∈ X.sites {o}, X.turnSq V (X.calmState B V Z).q x < (X.Kc * X.u / 2) ^ 2) :
    CalmReadMargins X (X.calmState B V Z) Q := by
  have h (o : G') (ho : wide X.g X.T' X.M 1 {o} ⊆ Q) := hM o
    (ho.trans hQ) (fun e he _ => by
      apply hV
      simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at he ⊢
      exact ⟨ho he.1,ho he.2⟩)
    (fun x _ => calm_projected_noise X B V Z hK₀ hK hp hZ x)
  exact ⟨fun o ho => (h o ho).1, fun o ho => (h o ho).2⟩

end SigmaModel.WindowRetained
