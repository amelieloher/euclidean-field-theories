module

public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Rotation series for `FarPrediction` (L1336, L1378–L1395). -/

public section

namespace SigmaModel.FarPrediction

open ContinuousLinearMap NormedSpace ObsJets
open scoped Matrix

private theorem exp_smooth {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (exp : SpinEnd n → SpinEnd n) :=
  contDiff_iff_contDiffAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).contDiffAt

private theorem norm_exp_le_one {n : ℕ} {A : SpinEnd n} (hA : A ∈ skewAdjoint (SpinEnd n)) :
    ‖exp A‖ ≤ 1 := by
  let : NormedAlgebra ℚ (SpinEnd n) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h := exp_mem_unitary_of_mem_skewAdjoint hA
  apply opNorm_le_bound _ zero_le_one
  intro v
  have he : ‖exp A v‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      inner_map_map_of_mem_unitary h v v
  nlinarith [norm_nonneg (exp A v), norm_nonneg v]

private theorem norm_derivative_pow {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] {r : ℕ} {f : E → R} {z : E} {b : ℝ}
    (hf : ContDiff ℝ r f) (hb : 0 ≤ b)
    (h : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f z‖ ≤ b ^ j) (k : ℕ) (hk : 0 < k)
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (fun x => f x ^ k) z‖ ≤ ((k : ℝ) * b) ^ j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst k
      simpa using h j hj
    simp only [pow_succ _ k]
    refine (norm_iteratedFDeriv_mul_le (hf.pow k) hf z (by exact_mod_cast hj)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (((k : ℝ) * b) ^ i * b ^ (j - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := by simpa using (Finset.mem_range.mp hi)
        rw [mul_assoc]
        gcongr
        · exact ih (Nat.pos_of_ne_zero hk') i (hij.trans hj)
        · exact h (j - i) ((Nat.sub_le ..).trans hj)
      _ = ((k : ℝ) + 1) ^ j * b ^ j := by
        rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hsum : i + (j - i) = j := Nat.add_sub_of_le (by simpa using Finset.mem_range.mp hi)
        have hb' : b ^ i * b ^ (j - i) = b ^ j := by rw [← pow_add, hsum]
        rw [mul_pow]
        calc
          _ = (j.choose i : ℝ) * (k : ℝ) ^ i * (b ^ i * b ^ (j - i)) := by ring
          _ = _ := by rw [hb', one_pow]; ring
      _ = ((↑(k + 1) : ℝ) * b) ^ j := by rw [Nat.cast_add, Nat.cast_one, mul_pow]

private theorem exp_ball_bounds (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ r, ∀ A : SpinEnd n, ‖A‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) A‖ ≤ C := by
  classical
  have hb (j : Fin (r + 1)) : ∃ C : ℝ, ∀ A : SpinEnd n, ‖A‖ ≤ 1 →
      ‖iteratedFDeriv ℝ (j : ℕ) (exp : SpinEnd n → SpinEnd n) A‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : SpinEnd n) 1).exists_bound_of_continuousOn
      ((exp_smooth (n := n)).continuous_iteratedFDeriv (m := (j : ℕ)) (by simp)).continuousOn
    exact ⟨C, fun A hA => hC A (by simpa [Metric.mem_closedBall, dist_zero_right] using hA)⟩
  choose b hb using hb
  let C := max 1 (Finset.univ.sup' Finset.univ_nonempty b)
  refine ⟨C, le_max_left _ _, fun j hj A hA => ?_⟩
  let i : Fin (r + 1) := ⟨j, by omega⟩
  exact (hb i A hA).trans ((Finset.le_sup' b (Finset.mem_univ i)).trans (le_max_right _ _))

private theorem exp_linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hball : ∀ j ≤ r, ∀ A : SpinEnd n, ‖A‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) A‖ ≤ C)
    (L : E →L[ℝ] SpinEnd n) (hL : ∀ z, L z ∈ skewAdjoint (SpinEnd n))
    (z : E) (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (exp ∘ L) z‖ ≤ (C * ‖L‖) ^ j := by
  let : NormedAlgebra ℚ (SpinEnd n) := NormedAlgebra.restrictScalars ℚ ℝ _
  obtain ⟨k, hk⟩ := exists_nat_gt (‖L z‖ + 1)
  have hk₀ : 0 < (k : ℝ) := by linarith [norm_nonneg (L z)]
  let S : E →L[ℝ] SpinEnd n := (k : ℝ)⁻¹ • L
  have hS : ‖S z‖ ≤ 1 := by
    simp only [S, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk₀)]
    rw [inv_mul_le_iff₀ hk₀, mul_one]
    linarith
  have hs (v : E) : S v ∈ skewAdjoint (SpinEnd n) :=
    (skewAdjoint.submodule ℝ _).smul_mem _ (hL v)
  have hB (i : ℕ) (hi : i ≤ r) :
      ‖iteratedFDeriv ℝ i (exp ∘ S) z‖ ≤ (C * ‖S‖) ^ i := by
    cases i with
    | zero => simpa [norm_iteratedFDeriv_zero] using norm_exp_le_one (hs z)
    | succ i =>
      rw [S.iteratedFDeriv_comp_right (exp_smooth.of_le (by simp) :
        ContDiff ℝ (↑r) (exp : SpinEnd n → SpinEnd n)) z (by exact_mod_cast hi)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      exact mul_le_mul_of_nonneg_right ((hball _ hi _ hS).trans
        (by simpa using pow_le_pow_right₀ hC (Nat.succ_le_succ (Nat.zero_le i)))) (by positivity)
  have he : exp ∘ L = fun v => (exp (S v)) ^ k := by
    funext v
    change exp (L v) = _
    rw [← exp_nsmul]
    congr 1
    simp [S, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hk₀.ne']
  rw [he]
  refine (norm_derivative_pow ((exp_smooth.comp S.contDiff).of_le (by simp))
    (by positivity) hB k (by exact_mod_cast hk₀) j hj).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have hnorm : ‖S‖ ≤ (k : ℝ)⁻¹ * ‖L‖ := by
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk₀)] using
      opNorm_smul_le (k : ℝ)⁻¹ L
  calc
    _ ≤ (k : ℝ) * (C * ((k : ℝ)⁻¹ * ‖L‖)) := by gcongr
    _ = C * ‖L‖ := by field_simp

private noncomputable def rotationLinear {I : Type*} {m n : ℕ}
    (A : Fin m → I → Skew n) (i : I) : (Fin m → ℝ) →L[ℝ] SpinEnd n :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (matrixEnd n (A j i))

private theorem rotationLinear_skew {I : Type*} {m n : ℕ} (A : Fin m → I → Skew n)
    (i : I) (z : Fin m → ℝ) : rotationLinear A i z ∈ skewAdjoint (SpinEnd n) := by
  simp only [rotationLinear, sum_apply, smulRight_apply, proj_apply]
  apply (skewAdjoint.submodule ℝ (SpinEnd n)).sum_mem
  intro j _
  apply (skewAdjoint.submodule ℝ (SpinEnd n)).smul_mem
  apply skewAdjoint.mem_iff.mpr
  rw [← matrixEnd_star, ← map_neg]
  exact congrArg (matrixEnd n) (skewAdjoint.mem_iff.mp (A j i).2)

private theorem rotationLinear_norm {I : Type*} {m n : ℕ} (A : Fin m → I → Skew n)
    (i : I) {w : ℝ} (hw : 0 ≤ w)
    (hA : ∀ j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
    ‖rotationLinear A i‖ ≤ (m : ℝ) * w := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  simp only [rotationLinear, sum_apply, smulRight_apply, proj_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin m, ‖z‖ * w := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : ‖matrixEnd n (A j i)‖ ≤ w :=
        opNorm_le_bound _ hw fun v => by simpa [matrixEnd_apply] using hA j v
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm z j) hj (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Uniform derivative bounds in all rotation parameters, including polynomially growing fields. -/
theorem rotated_spin_bound (n r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {I : Type} {m : ℕ} (A : Fin m → I → Skew n) (V : Config I n) (i : I),
      ContDiff ℝ r (fun z => (rotateSpins A z V i : Amb n)) ∧
      ∀ w : ℝ, 0 ≤ w →
      (∀ j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
      ∀ z (j : ℕ), j ≤ r →
        ‖iteratedFDeriv ℝ j (fun z => (rotateSpins A z V i : Amb n)) z‖ ≤
          (C * m * w) ^ j := by
  obtain ⟨C, hC, hball⟩ := exp_ball_bounds n r
  refine ⟨C, hC, ?_⟩
  intro I m A V i
  let L := rotationLinear A i
  let E : SpinEnd n →L[ℝ] Amb n := apply ℝ (Amb n) (V i : Amb n)
  have he : (fun z => (rotateSpins A z V i : Amb n)) = E ∘ (exp ∘ L) := by
    funext z
    simp [rotateSpins_ambient, E, L, rotationLinear, sum_apply]
  rw [he]
  have hs : ContDiff ℝ r (exp ∘ L) := exp_smooth.of_le (by simp) |>.comp L.contDiff
  refine ⟨E.contDiff.comp hs, fun w hw hA z j hj => ?_⟩
  have hE : ‖E‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro B
    simpa [E] using B.le_opNorm (V i : Amb n)
  rw [E.iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast hj)]
  refine (E.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hE).trans ?_
  refine (exp_linear_bound hC hball L (rotationLinear_skew A i) z j hj).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  calc
    C * ‖L‖ ≤ C * ((m : ℝ) * w) :=
      mul_le_mul_of_nonneg_left (rotationLinear_norm A i hw hA) (by linarith)
    _ = _ := by ring

end SigmaModel.FarPrediction
