module

public import SigmaModel.Proofs.Drift.FoldedJets.FormalReadout
import all SigmaModel.Proofs.Drift.FoldedJets.FormalReadout

/-!
# The positive combined-order entries of DriftFormalFoldedJets,
L2296–2302.
-/

public section

namespace SigmaModel.DriftFoldedJets

noncomputable section

variable {d L s : ℕ} [NeZero L] [NeZero s]
    (D : FoldedSetup (L*s) d (Site s s)) (S : ReadoutInput d L s)

theorem formal_jet_read (hQ : D.data.Q = S.Q) (hT : D.data.T = S.V)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (J : Fin m → Site s s) (w : Fin m → Amb d) (t : ℝ) :
    driftFoldedFormalJets D.I t m J w =
      driftDerivative (D.formalEnergy m) J w +
      (if m = 2 then t*driftDerivative D.formalSecond J w
        else if m = 4 then driftDerivative D.formalSecond J w else 0) +
      t^(3-m/2)*driftDerivative D.formalFourth J w := by
  have hE := formal_energy_smooth D S hQ hT m hm (r := m)
  have hS : ContDiffAt ℝ m D.formalSecond 0 := formal_second_smooth D
  have hF : ContDiffAt ℝ m D.formalFourth 0 := formal_fourth_smooth D
  unfold driftFoldedFormalJets
  simp only [Finset.sum_add_distrib]
  rcases hm with rfl | rfl | rfl
  · simp only [ite_true,← Finset.mul_sum]
    change driftDerivative (fun v => D.formalEnergy 2 v + t*D.formalSecond v +
      t^(3-2/2 : ℕ)*D.formalFourth v) J w = _
    rw [derivative_sum_two _ _ (hE.add ((contDiffAt_const (c := t)).mul hS))
      ((contDiffAt_const (c := t^(3-2/2 : ℕ))).mul hF),
      derivative_sum_two _ _ hE ((contDiffAt_const (c := t)).mul hS),derivative_const_mul _ hS,
      derivative_const_mul _ hF]
  · simp only [show (4:ℕ) ≠ 2 by decide,ite_false,ite_true,← Finset.mul_sum]
    change driftDerivative (fun v => D.formalEnergy 4 v + D.formalSecond v +
      t^(3-4/2 : ℕ)*D.formalFourth v) J w = _
    rw [derivative_sum_two _ _ (hE.add hS) ((contDiffAt_const (c := t^(3-4/2 : ℕ))).mul hF),
      derivative_sum_two _ _ hE hS,derivative_const_mul _ hF]
  · simp only [show (6:ℕ) ≠ 2 by decide, show (6:ℕ) ≠ 4 by decide,
      ite_false,Finset.sum_const_zero,add_zero,← Finset.mul_sum]
    change driftDerivative (fun v => D.formalEnergy 6 v +
      t^(3-6/2 : ℕ)*D.formalFourth v) J w = _
    rw [derivative_sum_two _ _ hE ((contDiffAt_const (c := t^(3-6/2 : ℕ))).mul hF),
      derivative_const_mul _ hF]

theorem positive_jet_match (hQ : D.data.Q = S.Q) (hT : D.data.T = S.V)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : ℕ) (hj : j < 4-m/2) (hpos : m ≠ 2 ∨ j ≠ 0)
    (J : Fin m → Site s s) (w : Fin m → Amb d) :
    iteratedDeriv j (fun t => mapPath S m t J w) 0 =
      iteratedDeriv j (fun t => driftFoldedFormalJets D.I t m J w) 0 := by
  simp_rw [formal_jet_read D S hQ hT m hm J w]
  rcases hm with rfl | rfl | rfl
  · have h₁ := derivative_first_action D S hQ hT (.inl rfl) J w
    have h₂ := derivative_second_action D S hQ hT (.inl rfl) J w
    have he₁ := energy_outer_derivative_zero D.I 4 2 (by decide) (by decide) J w
    have he₂ := energy_outer_derivative_zero D.I 6 2 (by decide) (by decide) J w
    change driftDerivative (D.formalEnergy 4) J w = 0 at he₁
    change driftDerivative (D.formalEnergy 6) J w = 0 at he₂
    rw [he₁,zero_add] at h₁
    rw [he₂,zero_add] at h₂
    simp only [ite_true,Nat.reduceDiv,Nat.reduceSub] at h₁ h₂ ⊢
    have hpoly := DriftJetDefects.time_coefficients
      (contDiffAt_const (c := driftDerivative (D.formalEnergy 2) J w))
      (contDiffAt_const (c := driftDerivative D.formalSecond J w))
      (contDiffAt_const (c := driftDerivative D.formalFourth J w))
    norm_num [driftFiniteCoeff,iteratedDeriv_const,iteratedDeriv_one] at hpoly h₁ h₂
    have hj' : j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl
    · simp only [iteratedDeriv_one]
      linarith [hpoly.1]
    · linarith [hpoly.2]
  · have h₁ := derivative_first_action D S hQ hT (.inr rfl) J w
    have h₂ := derivative_second_action D S hQ hT (.inr (.inl rfl)) J w
    have he₂ := energy_outer_derivative_zero D.I 6 4 (by decide) (by decide) J w
    change driftDerivative (D.formalEnergy 6) J w = 0 at he₂
    rw [he₂,zero_add] at h₂
    simp only [show (4:ℕ) ≠ 2 by decide,ite_false,ite_true,Nat.reduceDiv,Nat.reduceSub,
      pow_one] at h₁ h₂ ⊢
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    all_goals
      unfold driftFiniteCoeff at h₁ h₂
      norm_num [iteratedDeriv_fun_add,iteratedDeriv_const,
        iteratedDeriv_mul_const_field,iteratedDeriv_pow,Nat.descFactorial,
        iteratedDeriv_fun_id] at *
      linarith
  · have h₂ := derivative_second_action D S hQ hT (.inr (.inr rfl)) J w
    have hj' : j = 0 := by omega
    subst j
    simpa [driftFiniteCoeff] using h₂.symm

end

end SigmaModel.DriftFoldedJets



