module

public import SigmaModel.Proofs.Step.Long.Prediction
public import SigmaModel.Proofs.Step.Long.Rotation

/-! Higher prediction derivatives with their powers of the rotation scale (L1840, L1866). -/

public section

namespace SigmaModel.Orbit

open MovedLongAux
open scoped Matrix

/-- Preserve the order-dependent powers in the full predictor and charge the comparison
error separately. -/
theorem predicted_path_orders (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] (T : Periods G)
      (P : G → ℝ) (o y : G) (u B ρ : ℝ) (m : ℕ) (A : Fin m → G → Skew n)
      (V : Config G n) (p : Config G n → Amb n),
      0 ≤ u → 0 ≤ B → m ≤ 8 →
      (∀ k : ℕ, Summable fun z => |P z| * (1 + (T.graphDist z y : ℝ)) ^ k) →
      (∀ k ≤ 64, (∑' z, |P z| * (1 + (T.graphDist z y : ℝ)) ^ k) ≤ B) →
      (∀ i z v, ‖Matrix.toEuclideanLin (A i z : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist z o : ℝ)) ^ 8 * ‖v‖) →
      PolynomialJetAt T y 8 u (fun U => p U - ∑' z, P z • (U z : Amb n)) V ρ →
      ContDiffAt ℝ 8 (fun t => p (rotateSpins A t V)) 0 ∧
        ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun t => p (rotateSpins A t V)) 0‖ ≤
          C * B * (u * (1 + (T.graphDist y o : ℝ)) ^ 8) ^ j +
            (m * (1 + (T.graphDist y o : ℝ)) ^ 8) ^ j * ρ := by
  obtain ⟨C, hC, hpred⟩ := predictor_derivatives n
  refine ⟨C, hC, ?_⟩
  intro G _ T P o y u B ρ m A V p hu hB hm hs hb hA hfar
  have h := hpred T P o y u B m A V hu hm hB hs hb hA
  have he := polynomial_operator T y o hu hfar A hA
  let F := fun z => ∑' y, P y • (rotateSpins A z V y : Amb n)
  let E := fun z => p (rotateSpins A z V) - F z
  have hfun : (fun t => p (rotateSpins A t V)) = F + E := by
    funext t
    exact (add_sub_cancel _ _).symm
  rw [hfun]
  have hF : ContDiffAt ℝ 8 F 0 := h.1.contDiffAt
  have hE : ContDiffAt ℝ 8 E 0 := he.1
  refine ⟨hF.add hE, fun j hj => ?_⟩
  rw [iteratedFDeriv_add_apply (hF.of_le (by exact_mod_cast hj))
    (hE.of_le (by exact_mod_cast hj))]
  exact (norm_add_le _ _).trans (add_le_add (h.2 j hj) (he.2 j hj))

end SigmaModel.Orbit
