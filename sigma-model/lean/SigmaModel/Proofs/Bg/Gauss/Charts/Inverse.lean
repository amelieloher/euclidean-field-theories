module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Local inversion estimates for `JetNormMatrixLogDet` at L1509–1514,
using the geometric series in a normed algebra. -/

public section

open Filter

namespace SigmaModel.Bg.ChartEstimates

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

private theorem normInverseOneSub (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x : A => Ring.inverse (1 - x)) 0‖ ≤ j.factorial := by
  have hp := hasFPowerSeriesOnBall_inverse_one_sub ℝ A
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin j), ∏ i, ‖v i‖ := by
      refine norm_sum_le_of_le _ fun σ _ => ?_
      have h := ContinuousMultilinearMap.le_opNorm (formalMultilinearSeries_geometric ℝ A j)
        (fun i => v (σ i))
      rw [formalMultilinearSeries_geometric_apply_norm, one_mul] at h
      exact h.trans_eq (Fintype.prod_equiv σ _ _ (fun _ => rfl))
    _ = _ := by simp [Fintype.card_perm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem inverseDerivativeBound {G : V → A} {x : V} {r : ℕ} (hG : ContDiffAt ℝ r G x)
    (u : Aˣ) (hu : ↑u = G x) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hGK : ∀ j ≤ r, ‖iteratedFDeriv ℝ j G x‖ ≤ K) (hInv : ‖(↑u⁻¹ : A)‖ ≤ L) :
    ContDiffAt ℝ r (fun v => Ring.inverse (G v)) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun v => Ring.inverse (G v)) x‖ ≤
        (r.factorial : ℝ) ^ 2 * (1 + L * K) ^ r * L := by
  let J : A := ↑u⁻¹
  let P := ContinuousLinearMap.mul ℝ A J
  let Q := (ContinuousLinearMap.mul ℝ A).flip J
  have hP : ‖P‖ ≤ L := P.opNorm_le_bound hL fun v =>
    (norm_mul_le J v).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  have hQ : ‖Q‖ ≤ L := Q.opNorm_le_bound hL fun v =>
    (norm_mul_le v J).trans (by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left hInv (norm_nonneg _))
  let T := fun v => 1 - P (G v)
  have hT : T x = 0 := by
    change 1 - J * G x = 0
    rw [← hu]
    simp [J]
  have hTd : ContDiffAt ℝ r T x :=
    contDiffAt_const.sub (P.contDiff.contDiffAt.comp x hG)
  let F := fun v : A => Ring.inverse (1 - v)
  have hF : ContDiffAt ℝ r F (T x) := by
    rw [hT]
    exact (analyticAt_inverse_one_sub ℝ A).contDiffAt
  have hd : ContDiffAt ℝ r (Q ∘ F ∘ T) x :=
    Q.contDiff.contDiffAt.comp x (hF.comp x hTd)
  have he : (fun v => Ring.inverse (G v)) = Q ∘ F ∘ T := by
    funext v
    have hh : 1 - T v = J * G v := by simp [T, P, ContinuousLinearMap.mul_apply']
    change Ring.inverse (G v) = Ring.inverse (1 - T v) * J
    rw [hh, Ring.inverse_mul (Or.inl u⁻¹.isUnit), show Ring.inverse J = (u : A) by
      simp [J]]
    simp [J, mul_assoc]
  rw [he]
  refine ⟨hd, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i T x‖ ≤ (1 + L * K) ^ i := by
    intro i hi hij
    have hi' : (i : WithTop ℕ∞) ≤ r := by exact_mod_cast hij.trans hj
    change ‖iteratedFDeriv ℝ i ((fun _ => 1) - (P ∘ G)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply contDiffAt_const
      (P.contDiff.contDiffAt.comp x (hG.of_le hi')),
      iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, zero_sub, norm_neg]
    refine (P.norm_iteratedFDeriv_comp_left (hG.of_le hi') le_rfl).trans ?_
    calc
      _ ≤ L * K := mul_le_mul hP (hGK i (hij.trans hj)) (norm_nonneg _) hL
      _ ≤ 1 + L * K := by linarith
      _ ≤ _ := le_self_pow₀ (by nlinarith) (by omega)
  have h := normCompAt (hTd.of_le hj') (hF.of_le hj') (D := 1 + L * K)
    (C := r.factorial) (fun i hi => by
      rw [hT]
      exact (normInverseOneSub (A := A) i).trans (by exact_mod_cast Nat.factorial_le (hi.trans hj)))
    hD
  calc
    _ ≤ ‖Q‖ * ‖iteratedFDeriv ℝ j (F ∘ T) x‖ :=
      Q.norm_iteratedFDeriv_comp_left (hF.comp x hTd) hj'
    _ ≤ L * (j.factorial * r.factorial * (1 + L * K) ^ j) :=
      mul_le_mul hQ h (norm_nonneg _) hL
    _ ≤ L * (r.factorial * r.factorial * (1 + L * K) ^ r) := by
      have hf : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
      have hp : 1 ≤ 1 + L * K := le_add_of_nonneg_right (mul_nonneg hL hK)
      gcongr
    _ = _ := by ring

end SigmaModel.Bg.ChartEstimates
