module

public import SigmaModel.Proofs.Moves.PairTrace.Flow

/-!
# CompactPairTrace (P2:L1543–1547)
Sum the scalar flow derivatives in the standard orthonormal basis.
-/

public section

namespace SigmaModel.PairTrace

open Compact
open scoped InnerProductSpace
noncomputable section

@[expose] def basisSpin {n : ℕ} (i : Fin n) : Sph n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

private theorem sum_alignment {n : ℕ} (u v : Sph n) :
    ∑ i : Fin n, ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ *
      ⟪(basisSpin i : Amb n), (v : Amb n)⟫_ℝ = ⟪(u : Amb n), (v : Amb n)⟫_ℝ := by
  simpa only [EuclideanSpace.basisFun_apply, basisSpin,
    real_inner_comm (u : Amb n)] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (u : Amb n) (v : Amb n)

private theorem sum_sq_alignment {n : ℕ} (u : Sph n) :
    ∑ i : Fin n, ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ ^ 2 = 1 := by
  rw [show (∑ i : Fin n, ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ ^ 2) =
    ∑ i : Fin n, ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ *
      ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ by simp [pow_two], sum_alignment]
  simp

theorem pair_deriv_sq_sum {n : ℕ} (a b : ℝ) (u v : Sph n) :
    let s := 1 - ⟪(u : Amb n), (v : Amb n)⟫_ℝ
    ∑ i : Fin n, (deriv (pairDeficit a b (basisSpin i) u v) 0)^2 =
      s * (2-s) * ((a-b)^2 + 2*a*b*s) := by
  let r := ⟪(u : Amb n), (v : Amb n)⟫_ℝ
  let c := fun i : Fin n => ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ
  let d := fun i : Fin n => ⟪(basisSpin i : Amb n), (v : Amb n)⟫_ℝ
  have h (i : Fin n) : deriv (pairDeficit a b (basisSpin i) u v) 0 =
      (a*r-b)*c i + (b*r-a)*d i := by
    simpa only [projectedFlow_zero] using (pairDeficit_deriv a b (basisSpin i) u v 0).deriv
  simp_rw [h]
  change (∑ i : Fin n, ((a*r-b)*c i + (b*r-a)*d i)^2) = _
  have he (i : Fin n) : ((a*r-b)*c i + (b*r-a)*d i)^2 =
      (a*r-b)^2*c i^2 + (b*r-a)^2*d i^2 +
      (2*(a*r-b)*(b*r-a))*(c i*d i) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ i, c i^2 = 1 from sum_sq_alignment u,
    show ∑ i, d i^2 = 1 from sum_sq_alignment v,
    show ∑ i, c i*d i = r from sum_alignment u v]
  change _ = (1-r)*(2-(1-r))*((a-b)^2+2*a*b*(1-r))
  ring

theorem pair_second_sum {n : ℕ} (a b : ℝ) (u v : Sph n) :
    let s := 1 - ⟪(u : Amb n), (v : Amb n)⟫_ℝ
    ∑ i : Fin n, deriv (deriv (pairDeficit a b (basisSpin i) u v)) 0 =
      (n-1 : ℝ)*(1-s)*(a-b)^2 - 2*a*b*s*(n-3+s) := by
  let r := ⟪(u : Amb n), (v : Amb n)⟫_ℝ
  let c := fun i : Fin n => ⟪(basisSpin i : Amb n), (u : Amb n)⟫_ℝ
  let d := fun i : Fin n => ⟪(basisSpin i : Amb n), (v : Amb n)⟫_ℝ
  have h (i : Fin n) : deriv (deriv (pairDeficit a b (basisSpin i) u v)) 0 =
      (a*r-b)*a + (b*r-a)*b - (2*a*(a*r-b))*c i^2 -
        (2*b*(b*r-a))*d i^2 - (a*(b*r-a)+b*(a*r-b))*(c i*d i) := by
    rw [(pairDeficit_second a b (basisSpin i) u v).deriv]
    change (a*r-b)*a*(1-c i^2)+(b*r-a)*b*(1-d i^2) -
      (a*c i+b*d i)*((a*r-b)*c i+(b*r-a)*d i) = _
    ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ i, c i^2 = 1 from sum_sq_alignment u,
    show ∑ i, d i^2 = 1 from sum_sq_alignment v,
    show ∑ i, c i*d i = r from sum_alignment u v]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ = (n-1 : ℝ)*(1-(1-r))*(a-b)^2 - 2*a*b*(1-r)*(n-3+(1-r))
  ring

end
end SigmaModel.PairTrace

namespace SigmaModel

open Compact PairTrace

theorem CompactPairTrace.proof : CompactPairTrace.Stmt := by
  intro n _ q η
  have h (i : Fin n) : (fun t => normalizedExtension
      (fun v : Config (Fin 2) n => 1 - inner ℝ (v 0 : Amb n) (v 1 : Amb n))
      (fun x => projectedFlow (η x) t (basisSpin i) (q x))) =
        pairDeficit (η 0) (η 1) (basisSpin i) (q 0) (q 1) := by
    funext t
    rw [normalizedExtension_flow]
    simp [flowConfig, pairDeficit]
  unfold flowTrace flowFirst
  change (∑ i : Fin n, deriv (deriv (fun t => normalizedExtension _
    (fun x => projectedFlow (η x) t (basisSpin i) (q x)))) 0) = _ ∧
    (∑ i : Fin n, (deriv (fun t => normalizedExtension _
    (fun x => projectedFlow (η x) t (basisSpin i) (q x))) 0)^2) = _
  simp_rw [h]
  exact ⟨pair_second_sum _ _ _ _, pair_deriv_sq_sum _ _ _ _⟩

end SigmaModel
