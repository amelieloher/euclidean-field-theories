module

public import SigmaModel.Proofs.Step.WindowRetained.FiniteEval
public import SigmaModel.Proofs.Step.WindowTail.Coefficients
public import SigmaModel.Proofs.Step.WindowTail.Connected
public import SigmaModel.Proofs.Step.WindowTail.PlaneJets
public import SigmaModel.Proofs.Step.Evaluation.WickDegree

/-! Absolute connected covariance jets for origins far from the common pole,
LowWindowRetainedBound, L2050–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical FormalBoundsEstimates StepEvaluation WindowTail

/-- Wick contraction has degree at most twice the letter degree. -/
theorem gram_mean_letter_degree {G G' : Type} {F : Gram G G'} {d : ℕ}
    (hF : LetterDegree d F) (n : ℕ) (C : G → G → ℝ) :
    LetterDegree (2*d) (gramMean n C F) := by
  unfold gramMean
  apply LetterDegree.gramSum
  intro m
  by_cases h : MvPowerSeries.coeff m F = 0
  · rw [h, zero_smul]
    exact LetterDegree.zero
  · have hm : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun hn => h (hF m hn)
    apply LetterDegree.smul
    apply LetterDegree.of_polynomial
    exact (polyMean_degree n C _).trans (Nat.mul_le_mul_left _
      ((MvPolynomial.totalDegree_monomial_le _ _).trans hm))

/-- A connected product of two retained coefficients has uniformly bounded degree. -/
theorem gram_cov_letter_degree {G G' : Type} {F H : Gram G G'} {d : ℕ}
    (hF : LetterDegree d F) (hH : LetterDegree d H) (n : ℕ) (C : G → G → ℝ) :
    LetterDegree (4*d) (gramCov n C F H) := by
  unfold gramCov
  have h₁ := gram_mean_letter_degree (hF.mul hH) n C
  have h₂ := (gram_mean_letter_degree hF n C).mul (gram_mean_letter_degree hH n C)
  exact (h₁.mono (by omega)).sub (h₂.mono (by omega))

/-- Connected coefficients of a windowed pair retain the exponential distance
decay, including all their tested output derivatives. -/
theorem far_pair_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (q c B N : ℝ),
      TailBounds (X₀.shortIn n) 3000 q c B N → 1 ≤ X₀.b →
      X₀.u'*(1+2*(X₀.M':ℝ))^8 ≤ 1 → 0 ≤ X₀.u' →
      ∀ Y o (J : Finset (Leg Lattice Lattice)) j k, j ≤ 5 → k ≤ 5 →
      Periods.plane.SmoothLe 8 X₀.u' Y
        (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V : Config Lattice n => (gramCov n (X₀.shortIn n).ops.cov
          (((X₀.shortIn n).term j Y).inWindow J)
          (((X₀.shortIn n).term k o).inWindow J)).eval (X₀.legs Y V 0))
        (9*(connectedConstant n 3000 3000 B * N * N *
          Real.exp (-(min q c/2)*Periods.plane.dist Y o))*(C*X₀.b^24000)) := by
  obtain ⟨C,hC,hjet⟩ := noiseless_jet n 12000
  refine ⟨C,hC,?_⟩
  intro X₀ q c B N h hb hsmall hu Y o J j k hj hk
  let I := X₀.shortIn n
  let F := (I.term j Y).inWindow J
  let H := (I.term k o).inWindow J
  have hF := degree_inWindow (h.degree Y j hj) J
  have hH := degree_inWindow (h.degree o k hk) J
  have hN := (connected_covariance I h.lawful h.coarse h.q_pos.le h.c_pos.le h.B_nonneg
    h.cov Y o (norm_inWindow (h.terms Y j hj) J)
    (norm_inWindow (h.terms o k hk) J) hF hH).2
  have hd : LetterDegree 12000 (gramCov n I.ops.cov F H) :=
    gram_cov_letter_degree hF hH n I.ops.cov
  have Hjet := smoothLe_of_unit_jet X₀ Y (fun V => hjet X₀ hb Y V _ _ hd hN)
    (noiseless_depends X₀ Y _) hsmall hu
  have hn : I.n = n := rfl
  have hc' : I.coarse = Periods.plane := rfl
  rw [hn,hc'] at Hjet
  simpa only [Nat.cast_ofNat,show (8+1:ℝ) = 9 by norm_num,Nat.reduceMul,mul_assoc] using Hjet

end SigmaModel.WindowRetained
