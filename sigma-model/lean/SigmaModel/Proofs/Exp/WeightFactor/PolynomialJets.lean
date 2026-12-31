module

public import SigmaModel.Proofs.Exp.WeightFactor.Polynomial
public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets

/-! # Polynomial exponent comparison at fixed physical spins (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem polynomial_power_bound {b K : ℝ} (hb : 1 ≤ b) (hK : b ≤ K)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) : |b^((p.2 : ℤ)-p.1)| ≤ K := by
  have hK₁ : 1 ≤ K := hb.trans hK
  simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
  have hb₀ : 0 ≤ b := by linarith
  have hab : |b| ≤ K := by rwa [abs_of_nonneg hb₀]
  have hi : |b⁻¹| ≤ K := by
    rw [abs_of_nonneg (inv_nonneg.mpr hb₀)]
    exact (inv_le_one_of_one_le₀ hb).trans hK₁
  rcases hp with h|h|h|h|h <;> subst p <;> norm_num <;>
    first | exact hK₁ | exact hab | exact (by simpa only [abs_inv] using hi)

/-- The polynomial exponent uses only the physical input spins, so its pointwise jet
difference is the scalar coefficient difference bound. -/
theorem polyExp_rotation_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    {σ : ℕ → ℕ → ℝ} {U t K : ℝ} (ha : CoefBound X.poly σ U)
    (hb : CoefBound Y.poly σ U) (hc : CoefBound (X.poly-Y.poly) σ t)
    (hXb : 1 ≤ X.b) (hK : X.b ≤ K) (ht : 0 ≤ t)
    (s : StepState n G G') (V : E → Config G' n) (r j : ℕ) (x : E) (o : G') (P : Finset G') :
    LiftFlatScore.JetAt r (fun z => X.polyExp {s with V := V z} j o P -
      Y.polyExp {s with V := V z} j o P) x (5*K*(X.sites {o}).card*2*t) := by
  classical
  have he : (fun z => X.polyExp {s with V := V z} j o P -
      Y.polyExp {s with V := V z} j o P) =
      fun _ : E => X.polyExp s j o P-Y.polyExp s j o P := by
    funext z
    rfl
  rw [he]
  apply (LiftFlatScore.JetAt.const r _ x).mono
  rw [Real.norm_eq_abs]
  refine (polyExp_difference h ha hb hc s j o P).trans ?_
  have hpow : (∑ p ∈ polyOrders.filter (·.1 = j), |X.b^((p.2 : ℤ)-p.1)|) ≤ 5*K := by
    calc
      _ ≤ ∑ _p ∈ polyOrders.filter (·.1 = j), K := Finset.sum_le_sum fun p hp =>
        polynomial_power_bound hXb hK p (Finset.mem_filter.mp hp).1
      _ = ((polyOrders.filter (·.1 = j)).card:ℝ)*K := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast (Finset.card_filter_le _ _).trans (by decide : polyOrders.card ≤ 5)
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
    (Nat.cast_nonneg (α := ℝ) (X.sites {o}).card)) (by positivity : 0 ≤ 2*t)
  exact H.trans_eq (by ring)

end SigmaModel.WeightFactor

