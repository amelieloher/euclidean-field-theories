module

public import SigmaModel.Proofs.Step.Long.Rotation
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Change the anchor of a polynomial prediction error in the full operator jet
(L1834, L1840). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore MovedLongAux
open scoped Matrix

theorem prediction_comparison_budget {G : Type} [AddCommGroup G] {n m : ℕ}
    (T : Periods G) (o y : G) (u d ρ : ℝ) (A : Fin m → G → Skew n)
    (V : Config G n) (f : Config G n → Amb n) (hu : 0 ≤ u) (hd : 1 ≤ d)
    (hρ : 0 ≤ ρ) (hm : m ≤ 8)
    (hy : 1 + (T.graphDist y o : ℝ) ≤ d)
    (hA : ∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist Y o : ℝ)) ^ 8 * ‖v‖)
    (hf : PolynomialJetAt T y 8 u f V ρ) :
    LiftFlatScore.JetAt 8 (fun t => f (rotateSpins A t V)) 0 (8 ^ 8 * d ^ 64 * ρ) := by
  have h := polynomial_operator T y o hu hf A hA
  refine ⟨h.1, fun k hk => (h.2 k hk).trans ?_⟩
  have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have hpow : ((m : ℝ) * (1 + (T.graphDist y o : ℝ)) ^ 8) ^ k ≤ 8 ^ 8 * d ^ 64 := by
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact (pow_le_pow_left₀ (by positivity) hm' k).trans
        (pow_le_pow_right₀ (by norm_num) hk)
    · exact (pow_le_pow_left₀ (by positivity) hy _).trans
        (pow_le_pow_right₀ hd (by omega))
  exact mul_le_mul_of_nonneg_right hpow hρ

end SigmaModel.Orbit
