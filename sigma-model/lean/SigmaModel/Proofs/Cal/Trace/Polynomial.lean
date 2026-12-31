module

public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Proofs.Cal.HarmonicTrace
public import SigmaModel.Proofs.Entropy.Harmonic.Coefficients

/-!
# Polynomial readouts for CalTrace

The Fischer components and the polynomial formed by rescaling their harmonic
readouts, P2:L5139–5151.
-/

public section

namespace SigmaModel.CalTrace

open MvPolynomial Cal Bg
open scoped BigOperators

noncomputable section

variable {n l : ℕ}

theorem degree_eq (a : Fin n →₀ ℕ) : a.degree = monomialDegree a := by
  rw [Finsupp.degree_apply]
  exact Finsupp.sum_fintype a (fun _ j => j) fun _ => rfl

theorem eval_monomial_one (a : Fin n →₀ ℕ) (z : Amb n) :
    eval (fun i => z i) (monomial a (1 : ℝ)) = monomialValue a z := by
  unfold monomialValue
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

private theorem spinPower_expansion (l : ℕ) (v : Amb n) :
    spinPower l v =
      ∑ w : Fin l → Fin n, (∏ j, v (w j)) • EuclideanSpace.single w 1 := by
  classical
  ext w
  simp [spinPower, Pi.single_apply, mul_ite]

/-- A linear readout of a tensor power has a homogeneous polynomial representative. -/
theorem exists_homogeneous_readout (L : SpinTensor n l →L[ℝ] ℝ) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.IsHomogeneous l ∧
      ∀ v : Amb n, eval (fun i => v i) P = L (spinPower l v) := by
  classical
  let Q : (Fin l → Fin n) → MvPolynomial (Fin n) ℝ :=
    fun w => L (EuclideanSpace.single w 1) • ∏ j, X (w j)
  refine ⟨∑ w, Q w, IsHomogeneous.sum _ _ _ ?_, fun v => ?_⟩
  · intro w _
    rw [show Q w = C (L (EuclideanSpace.single w 1)) * ∏ j, X (w j) from
      smul_eq_C_mul _ _]
    apply IsHomogeneous.C_mul
    simpa using
      (IsHomogeneous.prod Finset.univ (fun j : Fin l => X (w j)) (fun _ => 1)
        fun j _ => isHomogeneous_X ℝ (w j))
  · rw [spinPower_expansion, map_sum, map_sum]
    simp [Q, smul_eq_mul, mul_comm]

/-- Readouts of the harmonic instead of the entire tensor power. -/
theorem exists_harmonic_readout (P : SpinTensor n l →L[ℝ] SpinTensor n l)
    (c : ℝ) (B : SpinTensor n l →L[ℝ] ℝ) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.IsHomogeneous l ∧
      ∀ v : Amb n, eval (fun i => v i) Q = B (spinHarmonic P c v) := by
  obtain ⟨Q, hQ, heval⟩ := exists_homogeneous_readout (c • B.comp P)
  exact ⟨Q, hQ, fun v => by rw [heval]; simp [spinHarmonic]⟩

/-- The Fischer decomposition in scalar polynomial coordinates. The radial exponent
in the trace test includes one additional factor of the squared norm. -/
theorem exists_fischer (hn : 3 ≤ n) (a : Fin n →₀ ℕ)
    (P : ∀ l, SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℕ → ℝ)
    (hP : ∀ l, IsSpinHarmonic (P l) (c l)) :
    let d := monomialDegree a
    ∃ (B : ∀ s : Fin (d / 2 + 1), SpinTensor n (d - 2 * s.val) →L[ℝ] ℝ)
      (Q : Fin (d / 2 + 1) → MvPolynomial (Fin n) ℝ),
      (∀ s, (Q s).IsHomogeneous (d - 2 * s.val)) ∧
      (∀ s v, eval (fun i => v i) (Q s) =
        B s (spinHarmonic (P (d - 2 * s.val)) (c (d - 2 * s.val)) v)) ∧
      ∀ v : Amb n, ‖v‖ ^ 2 * monomialValue a v =
        ∑ s : Fin (d / 2 + 1), ‖v‖ ^ (2 * s.val + 2) * eval (fun i => v i) (Q s) := by
  dsimp only
  obtain ⟨_, _, h⟩ := CalHarmonicTrace.proof n (monomialDegree a) hn P c hP
  obtain ⟨B, _, hB⟩ := h _ (isHomogeneous_monomial 1 (degree_eq a))
  choose Q hQ hev using fun s => exists_harmonic_readout (P _) (c _) (B s)
  refine ⟨B, Q, hQ, hev, fun v => ?_⟩
  rw [← eval_monomial_one, hB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [hev, pow_add]; ring

end
end SigmaModel.CalTrace
