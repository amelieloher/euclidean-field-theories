module

public import SigmaModel.Proofs.Cal.Trace.Polynomial

/-!
# Uniform coefficient bounds for the harmonic readouts, P2:L5149–5151
-/

public section

namespace SigmaModel.CalTrace

open MvPolynomial Cal Bg

noncomputable section

theorem coeffNorm_sum_le {σ I : Type*} (S : Finset I) (F : I → MvPolynomial σ ℝ) :
    rotorCoeffNorm (∑ j ∈ S, F j) ≤ ∑ j ∈ S, rotorCoeffNorm (F j) := by
  classical
  let T := S.biUnion fun j => (F j).support
  have hT : (∑ j ∈ S, F j).support ⊆ T := support_sum
  rw [EntropyHarmonic.coeffNorm_eq_sum _ T hT]
  calc
    _ ≤ ∑ a ∈ T, ∑ j ∈ S, ‖(F j).coeff a‖ :=
      Finset.sum_le_sum fun a _ => by rw [coeff_sum]; exact norm_sum_le _ _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      exact (EntropyHarmonic.coeffNorm_eq_sum _ T
        (fun a ha => Finset.mem_biUnion.mpr ⟨j, hj, ha⟩)).symm

/-- The realizations in Fischer decomposition may be chosen with a uniform
coefficient bound at each dimension and degree. -/
theorem exists_bounded_fischer {n d : ℕ} (hn : 3 ≤ n)
    (P : ∀ l, SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℕ → ℝ)
    (hP : ∀ l, IsSpinHarmonic (P l) (c l)) :
    ∃ K : ℝ, 0 < K ∧
    ∀ a : Fin n →₀ ℕ, monomialDegree a = d →
      ∃ (B : ∀ j : Fin (d/2+1), SpinTensor n (d-2*j.val) →L[ℝ] ℝ)
        (Q : Fin (d/2+1) → MvPolynomial (Fin n) ℝ),
        (∀ j, ‖B j‖ ≤ K ∧ rotorCoeffNorm (Q j) ≤ K ∧
          (Q j).IsHomogeneous (d-2*j.val)) ∧
        (∀ j u, eval (fun h => u h) (Q j) =
          B j (spinHarmonic (P (d-2*j.val)) (c (d-2*j.val)) u)) ∧
        ∀ u : Amb n, ‖u‖^2 * monomialValue a u =
          ∑ j : Fin (d/2+1), ‖u‖^(2*j.val+2) * eval (fun h => u h) (Q j) := by
  classical
  let I := {a : Fin n →₀ ℕ // monomialDegree a = d}
  have : Finite I := Finite.of_injective
    (fun a : I => (⟨a.1, (degree_eq a.1).trans a.2⟩ :
      EntropyHarmonic.DegreeIndices (Fin n) d))
    (fun a b h => Subtype.ext (congrArg (Subtype.val : EntropyHarmonic.DegreeIndices (Fin n) d → _)
      h))
  have := Fintype.ofFinite I
  have h (a : I) :
      ∃ (B : ∀ j : Fin (d/2+1), SpinTensor n (d-2*j.val) →L[ℝ] ℝ)
        (Q : Fin (d/2+1) → MvPolynomial (Fin n) ℝ),
        (∀ j, (Q j).IsHomogeneous (d-2*j.val)) ∧
        (∀ j u, eval (fun h => u h) (Q j) =
          B j (spinHarmonic (P (d-2*j.val)) (c (d-2*j.val)) u)) ∧
        ∀ u : Amb n, ‖u‖^2 * monomialValue a.1 u =
          ∑ j : Fin (d/2+1), ‖u‖^(2*j.val+2) * eval (fun h => u h) (Q j) := by
    have h := exists_fischer hn a.1 P c hP
    dsimp only at h
    rwa [a.2] at h
  choose B Q hQ heval hsum using h
  let R (a : I) (j : Fin (d/2+1)) := 1 + ‖B a j‖ + rotorCoeffNorm (Q a j)
  let K := 1 + ∑ a : I, ∑ j, R a j
  have hR a j : 0 ≤ R a j := by
    unfold R
    linarith [norm_nonneg (B a j), EntropyHarmonic.coeffNorm_nonneg (Q a j)]
  have hK : 0 < K := by
    have h0 : (0 : ℝ) ≤ ∑ a : I, ∑ j, R a j :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => hR a j
    unfold K
    linarith
  refine ⟨K, hK, fun a ha => ?_⟩
  let A : I := ⟨a, ha⟩
  refine ⟨B A, Q A, fun j => ?_, heval A, hsum A⟩
  have hj := Finset.single_le_sum (fun x _ => hR A x) (Finset.mem_univ j)
  have hA : (∑ j, R A j) ≤ ∑ a : I, ∑ j, R a j :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun x _ => hR a x) (Finset.mem_univ A)
  refine ⟨?_, ?_, hQ A j⟩
  · unfold K
    dsimp only [R] at hj
    linarith [EntropyHarmonic.coeffNorm_nonneg (Q A j)]
  · unfold K
    dsimp only [R] at hj
    linarith [norm_nonneg (B A j)]

theorem scaled_fischer_polynomial {n d : ℕ} {Q : Fin (d/2+1) → MvPolynomial (Fin n) ℝ}
    (hQ : ∀ j, (Q j).IsHomogeneous (d-2*j.val)) {K : ℝ}
    (hK : ∀ j, rotorCoeffNorm (Q j) ≤ K) {ρ : Fin (d/2+1) → ℝ} (hρ : ∀ j, |ρ j| ≤ 3)
    :
    (∑ j, ρ j • Q j).totalDegree ≤ d ∧
    rotorCoeffNorm (∑ j, ρ j • Q j) ≤ (d/2+1 : ℕ) * (3*K) := by
  refine ⟨totalDegree_finsetSum_le fun j _ => ?_, (coeffNorm_sum_le _ _).trans ?_⟩
  · have hh := ((hQ j).C_mul (ρ j)).totalDegree_le
    rw [← smul_eq_C_mul] at hh
    exact hh.trans (Nat.sub_le _ _)
  · calc
      _ ≤ ∑ _j : Fin (d/2+1), 3*K := Finset.sum_le_sum fun j _ => by
        rw [EntropyHarmonic.coeffNorm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hρ j) (hK j) (EntropyHarmonic.coeffNorm_nonneg _) (by norm_num)
      _ = _ := by simp [nsmul_eq_mul]

end
end SigmaModel.CalTrace
