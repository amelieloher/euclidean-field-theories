module

public import SigmaModel.Proofs.Drift.TorusMatch.ExpBudget
public import SigmaModel.Proofs.Drift.TorusMatch.LowCoefCompare
import SigmaModel.Proofs.Step.FormalBounds.WickNorm
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Uniform spatial decay of the common-carrier cumulant error, L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates
open scoped Matrix

private theorem volume_budget {T N K x y z : ℝ} {p : ℕ}
    (hT : 1 ≤ T) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hx : 0 ≤ x) (hx' : x ≤ K*T^p) (hy : 0 ≤ y) (hy' : y ≤ K*T^p)
    (hz' : z ≤ T) :
    x+6*z*N*(y+x^2) ≤ (K+6*N*(K+K^2))*T^(2*p+1) := by
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hp : T^p ≤ T^(2*p+1) := pow_le_pow_right₀ hT (by omega)
  have hpp : T^p ≤ T^(2*p) := pow_le_pow_right₀ hT (by omega)
  have hsq : x^2 ≤ K^2*T^(2*p) := by
    refine (pow_le_pow_left₀ hx hx' 2).trans_eq ?_
    rw [mul_pow, pow_mul]
    ring
  have hy'' := hy'.trans (mul_le_mul_of_nonneg_left hpp hK)
  have hpair : 6*z*N*(y+x^2) ≤ 6*T*N*((K+K^2)*T^(2*p)) := by
    have he : y+x^2 ≤ (K+K^2)*T^(2*p) := by
      rw [add_mul]
      exact add_le_add hy'' hsq
    have hnon : 0 ≤ y+x^2 := add_nonneg hy (sq_nonneg _)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' (by norm_num)) hN)
      he hnon (by positivity)
  calc
    _ ≤ K*T^(2*p+1) + 6*T*N*((K+K^2)*T^(2*p)) :=
      add_le_add (hx'.trans (mul_le_mul_of_nonneg_left hp hK)) hpair
    _ = _ := by rw [pow_succ T]; ring

/-- The explicit polynomial-volume expression in the cut comparison
has a uniform exponential bound for a fixed block side. -/
theorem uniform_window_decay (n D L : ℕ) {q c B N : ℝ}
    (hq : 0 < q) (hc : 0 < c) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
      ∀ (g : StepGrid), g.side = L → ∀ (y : Lattice) (R : ℝ), 0 ≤ R →
        let ρ := min (q/8) (c/4)
        let C := (Fintype.card (planeBall (g.mat *ᵥ y) ((g.side+1)*R)) : ℝ)
        let M₁ := wickConstant n (2*D) B * (1+C)^(2*D)
        let M₂ := wickConstant n ((2*D)*2) B * (1+C)^((2*D)*2)
        2*(wickConstant n D B * N + 6 * WindowTail.connectedConstant n D D B * N^2 *
          DriftHighPrediction.latticeExpSum ρ)*Real.exp (-ρ*R) +
        Real.exp (-(q/2)*R)*N * (M₁+6*(planeBall y R).card*N*(M₂+M₁^2)) ≤
          K*Real.exp (-a*R) := by
  let ρ := min (q/8) (c/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  let A := 2*(wickConstant n D B * N + 6 * WindowTail.connectedConstant n D D B * N^2 *
    DriftHighPrediction.latticeExpSum ρ)
  have hA : 0 ≤ A := by
    unfold A
    have := wickConstant_nonneg n D hB
    have := WindowTail.connectedConstant_nonneg n D D hB
    have : 0 ≤ DriftHighPrediction.latticeExpSum ρ := (DriftHighPrediction.latticeExpSum_pos hρ).le
    positivity
  let p := (2*D)*2
  let V := 1+9*(L+1 : ℝ)^2
  have hV : 9 ≤ V := by
    unfold V
    nlinarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
  let W := max (wickConstant n (2*D) B) (wickConstant n p B)
  have hW : 0 ≤ W := (wickConstant_nonneg n (2*D) hB).trans (le_max_left _ _)
  let E := W+6*N*(W+W^2)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨K,hK,habs⟩ := absorb_power_exp (2*(2*p+1)) (show 0 < q/2 by positivity)
  let a := min ρ (q/4)
  have ha : 0 < a := lt_min hρ (by positivity)
  refine ⟨A+N*E*V^(2*p+1)*K+1,a,by positivity,ha,?_⟩
  intro g hg y R hR
  let T := V*(1+R)^2
  have hT : 1 ≤ T := by
    unfold T
    have h₁ : 1 ≤ (1+R)^2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le (by linarith) h₁
  let C := (Fintype.card (planeBall (g.mat *ᵥ y) ((g.side+1)*R)) : ℝ)
  let M₁ := wickConstant n (2*D) B * (1+C)^(2*D)
  let M₂ := wickConstant n p B * (1+C)^p
  have hC : 1+C ≤ T := by
    unfold C T V
    rw [hg]
    exact scaled_ball_card _ L hR
  have hC₀ : 0 ≤ C := Nat.cast_nonneg _
  have hM₁ : 0 ≤ M₁ := mul_nonneg (wickConstant_nonneg n (2*D) hB) (by positivity)
  have hM₂ : 0 ≤ M₂ := mul_nonneg (wickConstant_nonneg n p hB) (by positivity)
  have h₁ : M₁ ≤ W*T^p := by
    unfold M₁
    refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hW
    exact (pow_le_pow_left₀ (by positivity) hC _).trans
      (pow_le_pow_right₀ hT (by dsimp [p]; omega))
  have h₂ : M₂ ≤ W*T^p := by
    unfold M₂
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) hC _)
      (by positivity) hW
  have hz := (ball_card_real y hR).trans
    (mul_le_mul_of_nonneg_right hV (sq_nonneg (1+R)))
  have hv := volume_budget hT hN hW hM₁ h₁ hM₂ h₂ hz
  change A*Real.exp (-ρ*R) + Real.exp (-(q/2)*R)*N*
    (M₁+6*(planeBall y R).card*N*(M₂+M₁^2)) ≤ _
  have hρa : Real.exp (-ρ*R) ≤ Real.exp (-a*R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left ρ (q/4)) hR])
  have hqa : Real.exp (-(q/4)*R) ≤ Real.exp (-a*R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right ρ (q/4)) hR])
  calc
    _ ≤ A*Real.exp (-a*R) + Real.exp (-(q/2)*R)*N*(E*T^(2*p+1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hρa hA)
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = A*Real.exp (-a*R) + (N*E*V^(2*p+1))*
        ((1+R)^(2*(2*p+1))*Real.exp (-(q/2)*R)) := by
      unfold T
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ A*Real.exp (-a*R) + (N*E*V^(2*p+1))*(K*Real.exp (-a*R)) := by
      have h' := habs R hR
      rw [show q/2/2 = q/4 by ring] at h'
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h'.trans
        (mul_le_mul_of_nonneg_left hqa hK.le)) (by positivity))
    _ ≤ _ := by
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

end SigmaModel.DriftTorusMatch

