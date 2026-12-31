module

public import SigmaModel.Proofs.Entropy.Harmonic.HalfSpace

/-! # The sign of separately harmonic profile polynomials (P2:L5386–5396).
Specializing all but one block gives a polynomial nonpositive on two coordinate
half-spaces when the remaining blocks have strictly positive coordinates.
-/

public section

open MvPolynomial Finset Set

namespace SigmaModel.EntropyHarmonic

noncomputable section

variable {A : Type*} {n : ℕ} [DecidableEq A]

private def slice (a : A) (u : A × Fin n → ℝ) :
    MvPolynomial (A × Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (fun b => if b.1 = a then X b.2 else C (u b))

private theorem slice_deriv (a : A) (u : A × Fin n → ℝ)
    (P : MvPolynomial (A × Fin n) ℝ) (i : Fin n) :
    pderiv i (slice a u P) = slice a u (pderiv (a, i) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P b hP =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP]
    obtain ⟨b, j⟩ := b
    by_cases hb : b = a
    · subst b
      simp [slice, pderiv_X, Pi.single_apply]
    · simp [slice, hb, pderiv_X, Prod.ext_iff]

private theorem eval_slice (a : A) (u : A × Fin n → ℝ) (x : Fin n → ℝ)
    (P : MvPolynomial (A × Fin n) ℝ) :
    eval x (slice a u P) = eval (fun b => if b.1 = a then x b.2 else u b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P b hP =>
    simp only [map_mul, hP, eval_X]
    by_cases hb : b.1 = a <;> simp [slice, hb]

private theorem slice_harmonic (a : A) (u : A × Fin n → ℝ)
    (P : MvPolynomial (A × Fin n) ℝ) (h : profileLaplacian a P = 0) :
    (∑ i, pderiv i (pderiv i (slice a u P))) = 0 := by
  simp_rw [slice_deriv, ← map_sum]
  rw [← profileLaplacian, h, map_zero]

private def coordinateAxis (i : Fin n) : Sph n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

omit [DecidableEq A] in
private theorem admissible_of_coordinate (i : Fin n) (u : A × Fin n → ℝ)
    (hu : ∀ a, 0 < u (a, i)) : AdmissibleProfile u := by
  refine ⟨coordinateAxis i, fun a => ?_⟩
  simpa [coordinateAxis, PiLp.single_apply] using hu a

private theorem slice_constant (hn : 3 ≤ n) (P : MvPolynomial (A × Fin n) ℝ)
    (hΔ : ∀ a, profileLaplacian a P = 0)
    (hP : ∀ u, AdmissibleProfile u → eval u P ≤ 0)
    (a : A) (u : A × Fin n → ℝ) (hu : ∀ b, 0 < u b) :
    slice a u P = C ((slice a u P).coeff 0) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have hsign (k : Fin n) (x : Fin n → ℝ) (hx : 0 < x k) :
      eval x (slice a u P) ≤ 0 := by
    rw [eval_slice]
    apply hP
    apply admissible_of_coordinate k
    intro b
    by_cases hb : b = a <;> simp [hb, hx, hu]
  exact constant_of_two_halfSpaces hn _ (slice_harmonic a u P (hΔ a)) hij (hsign i) (hsign j)

end

end SigmaModel.EntropyHarmonic

namespace SigmaModel

theorem EntropyHarmonicSign.proof : EntropyHarmonicSign.Stmt := by
  classical
  intro n m hn hm A _ P hP hΔ hsign
  have hzero (b : A × Fin n) : pderiv b P = 0 := by
    obtain ⟨a, i⟩ := b
    apply MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ))
    · intro b
      exact Set.Ioi_infinite _
    · intro u hu
      have hc := EntropyHarmonic.slice_constant hn P hΔ hsign a u
        (fun b => hu b (Set.mem_univ b))
      have he := congrArg (pderiv i) hc
      rw [EntropyHarmonic.slice_deriv, pderiv_C] at he
      have hv := congrArg (eval (fun j => u (a, j))) he
      rw [EntropyHarmonic.eval_slice, map_zero] at hv
      have hu' : (fun b : A × Fin n => if b.1 = a then u (a, b.2) else u b) = u := by
        funext b
        obtain ⟨b, j⟩ := b
        by_cases hb : b = a <;> simp [hb]
      simpa [hu'] using hv
  have he := hP.sum_X_mul_pderiv
  simp [hzero] at he
  rcases he with h | h <;> simp_all

end SigmaModel
