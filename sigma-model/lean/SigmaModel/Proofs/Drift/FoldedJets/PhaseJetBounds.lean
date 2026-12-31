module

public import SigmaModel.Proofs.Drift.FoldedJets.PolynomialJets
public import SigmaModel.Proofs.Drift.FoldedJets.ExponentialJets
public import SigmaModel.Proofs.Drift.FoldedJets.Wick
import all SigmaModel.Proofs.Step.Expectation.Gaussian

/-!
# Polynomial majorants for the uncut exponential jets, L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LiftFlatScore

noncomputable section

theorem exponential_polynomial_jet_bound {ι : Type} [Fintype ι]
    (f : ℝ → (ι → ℝ) → ℝ) (hf : ∀ z, ContDiffAt ℝ 4 (f · z) 0)
    (h0 : ∀ z, f 0 z = 0) (h1 : ∀ z, deriv (f · z) 0 = 0)
    (hp : ∀ j ≤ 4, ∃ p : MvPolynomial ι ℝ,
      ∀ z, iteratedDeriv j (f · z) 0 = p.eval z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ k : ℕ, ∀ z,
      LiftFlatScore.JetAt 4 (fun g => Real.exp (f g z)) 0 (B*(1+‖z‖)^k) := by
  classical
  choose p hp using fun j : Fin 5 => hp j.val (by omega)
  let q (j : Fin 5) : MvPolynomial ι ℝ :=
    if j.val = 0 then 1 else if j.val = 4 then p 4 + 3 * p 2 ^ 2 else p j
  apply scalar_polynomial_jet_bound (fun g z => Real.exp (f g z))
    (fun z => (hf z).exp) q
  intro j z
  have h := exp_jets (f · z) (hf z) (h0 z) (h1 z) j.val (by exact Nat.le_of_lt_succ j.isLt)
  rw [h]
  unfold q
  split_ifs with h₀ h₄
  · simp
  · have he : j = 4 := Fin.ext h₄
    subst j
    norm_num [MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_pow]
    rw [← hp (4 : Fin 5) z, ← hp (2 : Fin 5) z]
    rfl
  · exact hp j z

theorem finite_term_eval_poly {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X]
    [AddCommGroup Y] {n : ℕ} (I : FormalInput X Y) (j : ℕ) (e : Amb n) (v : Y → Amb n) :
    ∃ p : MvPolynomial (X × Fin n) ℝ, ∀ z,
      (∑ y, (I.term j y).eval
        (legValue e v (fun x => WithLp.toLp 2 fun i => z (x,i)))) = p.eval z := by
  classical
  choose p hp using fun y => term_polynomial I j y
  refine ⟨∑ y, FormalGaussian.pull e v (p y), fun z => ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← hp y, WindowRetained.eval_polynomial, FormalGaussian.pull_eval]

end

end SigmaModel.DriftFoldedJets
