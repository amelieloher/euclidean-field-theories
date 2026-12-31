module

public import SigmaModel.Proofs.Drift.FoldedJets.SquareReadout
public import SigmaModel.Proofs.Drift.FoldedJets.ActionComparison
public import SigmaModel.Proofs.Drift.TorusMatch.OuterJets
public import SigmaModel.Proofs.Step.Orders.ConnectedOrders

/-!
# The five positive combined-order jets of DriftFormalFoldedJets,
L2296–2302.
-/

public section

namespace SigmaModel.DriftFoldedJets

open DriftJetDefects DriftFiniteConditionalAux
open scoped Matrix

noncomputable section

variable {d L s : ℕ} [NeZero L] [NeZero s]
    (D : FoldedSetup (L*s) d (Site s s)) (S : ReadoutInput d L s)

private theorem derivative_sum_two {Y : Type} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (f g : (Y → Amb d) → ℝ) (hf : ContDiffAt ℝ m f 0) (hg : ContDiffAt ℝ m g 0)
    (J : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative (fun v => f v + g v) J w = driftDerivative f J w +
      driftDerivative g J w := by
  unfold driftDerivative
  change iteratedFDeriv ℝ m (f+g) 0 _ = _
  rw [iteratedFDeriv_add_apply hf hg]
  rfl

private theorem derivative_const_mul {Y : Type} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (f : (Y → Amb d) → ℝ) (hf : ContDiffAt ℝ m f 0) (a : ℝ)
    (J : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative (fun v => a*f v) J w = a*driftDerivative f J w := by
  unfold driftDerivative
  change iteratedFDeriv ℝ m (fun v => a • f v) 0 _ = a • iteratedFDeriv ℝ m f 0 _
  rw [iteratedFDeriv_const_smul_apply' (a := a) hf,smul_apply]

theorem formal_second_smooth {m : ℕ} : ContDiffAt ℝ m D.formalSecond 0 := by
  unfold FoldedSetup.formalSecond
  apply ContDiffAt.sum
  intro y _
  have h := (FormalOrders.low_orders D.I D.orders y).2.2.2.2.2.2.1
  exact (DriftTorusMatch.outer_eval_jet (d := d) (r := m) h).smooth

theorem formal_fourth_smooth {m : ℕ} : ContDiffAt ℝ m D.formalFourth 0 := by
  unfold FoldedSetup.formalFourth
  apply ContDiffAt.sum
  intro y _
  have h := (FormalOrders.low_orders D.I D.orders y).2.2.2.2.2.2.2
  exact (DriftTorusMatch.outer_eval_jet (d := d) (r := m) h).smooth

theorem energy_two_smooth {m : ℕ} : ContDiffAt ℝ m (D.formalEnergy 2) 0 := by
  have he (v : Site s s → Amb d) : D.formalEnergy 2 v =
      driftFiniteQuadratic (1 - Matrix.of D.I.ops.avg * Matrix.of D.I.ops.cov *
        (Matrix.of D.I.ops.avg)ᵀ) v := by
    have h := coarse_time_coeff D.I v 0
    norm_num [driftFiniteCoeff,FoldedSetup.formalEnergy] at h
    change coarseTime D.I v 0 = D.formalEnergy 2 v at h
    exact h.symm.trans (coarse_origin D.I v D.exactData)
  rw [funext he]
  unfold driftFiniteQuadratic
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro x _
  apply ContDiffAt.sum
  intro y _
  exact contDiffAt_const.mul (((contDiff_apply _ _ x).contDiffAt).inner ℝ
    (contDiff_apply _ _ y).contDiffAt)

theorem formal_coeff_diagonal (hQ : D.data.Q = S.Q) (hT : D.data.T = S.V)
    (v : Site s s → Amb d) :
    let c (j : ℕ) := driftFiniteCoeff j D.data.f +
      driftFiniteCoeff j (fun t => driftFiniteEffectiveAction S.Q (S.V t) t 0)
    D.formalEnergy 4 v + D.formalSecond v = c 1 +
      diagonalCoeff (mapPath S 2) 1 v + diagonalCoeff (mapPath S 4) 0 v ∧
    D.formalEnergy 6 v + D.formalFourth v = c 2 +
      diagonalCoeff (mapPath S 2) 2 v + diagonalCoeff (mapPath S 4) 1 v +
      diagonalCoeff (mapPath S 6) 0 v := by
  intro c
  have h := D.action_coefficients v
  unfold FoldedSetup.effectiveCoeff at h
  rw [hQ,hT] at h
  let fallback : Site (L*s) (L*s) × Fin d := (0, ⟨0,D.dimension⟩)
  have hh := map_diag_coefficients S fallback v
  dsimp only at hh
  have hs (v : Site s s → Amb d) : ContDiffAt ℝ 2
      (fun t => driftFiniteEffectiveAction S.Q (S.V t) t v) 0 := by
    rw [← hQ,← hT]
    exact D.data.smoothEffective v
  rw [coeff_sub ((hs v).of_le (by decide)) ((hs 0).of_le (by decide)),
    coeff_sub (hs v) (hs 0)] at hh
  unfold c
  exact ⟨by linarith [h.1,hh.1],by linarith [h.2,hh.2]⟩

theorem formal_energy_smooth (hQ : D.data.Q = S.Q) (hT : D.data.T = S.V)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) {r : ℕ} :
    ContDiffAt ℝ r (D.formalEnergy m) 0 := by
  rcases hm with rfl | rfl | rfl
  · exact energy_two_smooth D
  · have he : D.formalEnergy 4 = fun v => driftFiniteCoeff 1 D.data.f +
        driftFiniteCoeff 1 (fun t => driftFiniteEffectiveAction S.Q (S.V t) t 0) +
        diagonalCoeff (mapPath S 2) 1 v + diagonalCoeff (mapPath S 4) 0 v -
        D.formalSecond v := by
      funext v
      linarith [(formal_coeff_diagonal D S hQ hT v).1]
    rw [he]
    exact (((contDiffAt_const.add
      (map_diag_coeff_smooth S 1 2 (by decide) (.inl rfl)).contDiffAt).add
      (map_diag_coeff_smooth S 0 4 (by decide) (.inr (.inl rfl))).contDiffAt).sub
      (formal_second_smooth D))
  · have he : D.formalEnergy 6 = fun v => driftFiniteCoeff 2 D.data.f +
        driftFiniteCoeff 2 (fun t => driftFiniteEffectiveAction S.Q (S.V t) t 0) +
        diagonalCoeff (mapPath S 2) 2 v + diagonalCoeff (mapPath S 4) 1 v +
        diagonalCoeff (mapPath S 6) 0 v - D.formalFourth v := by
      funext v
      linarith [(formal_coeff_diagonal D S hQ hT v).2]
    rw [he]
    exact ((((contDiffAt_const.add
      (map_diag_coeff_smooth S 2 2 (by decide) (.inl rfl)).contDiffAt).add
      (map_diag_coeff_smooth S 1 4 (by decide) (.inr (.inl rfl))).contDiffAt).add
      (map_diag_coeff_smooth S 0 6 (by decide) (.inr (.inr rfl))).contDiffAt).sub
      (formal_fourth_smooth D))

theorem derivative_first_action (hQ : D.data.Q = S.Q) (hT : D.data.T = S.V)
    {m : ℕ} (hm : m = 2 ∨ m = 4) (J : Fin m → Site s s) (w : Fin m → Amb d) :
    driftDerivative (D.formalEnergy 4) J w + driftDerivative D.formalSecond J w =
      if m = 2 then driftFiniteCoeff 1 (fun t => mapPath S m t J w)
      else driftFiniteCoeff 0 (fun t => mapPath S m t J w) := by
  let c := driftFiniteCoeff 1 D.data.f +
    driftFiniteCoeff 1 (fun t => driftFiniteEffectiveAction S.Q (S.V t) t 0)
  let F := diagonalCoeff (mapPath S 2) 1
  let G := diagonalCoeff (mapPath S 4) 0
  have he : (fun v => D.formalEnergy 4 v + D.formalSecond v) = fun v => c + F v + G v :=
    funext fun v => (formal_coeff_diagonal D S hQ hT v).1
  have hF : ContDiffAt ℝ m F 0 :=
    (map_diag_coeff_smooth S 1 2 (by decide) (.inl rfl)).contDiffAt
  have hG : ContDiffAt ℝ m G 0 :=
    (map_diag_coeff_smooth S 0 4 (by decide) (.inr (.inl rfl))).contDiffAt
  have hE := formal_energy_smooth D S hQ hT 4 (.inr (.inl rfl)) (r := m)
  have hc : driftDerivative (fun _ : Site s s → Amb d => c) J w = 0 := by
    unfold driftDerivative
    rw [iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
    rfl
  rw [← derivative_sum_two _ _ hE (formal_second_smooth D),he,
    derivative_sum_two _ _ (contDiffAt_const.add hF) hG,
    derivative_sum_two _ _ contDiffAt_const hF,hc,zero_add]
  unfold F G
  rw [map_diag_coeff_read S 1 2 m (by decide) (.inl rfl),
    map_diag_coeff_read S 0 4 m (by decide) (.inr (.inl rfl))]
  rcases hm with rfl | rfl <;> simp

theorem derivative_second_action (hQ : D.data.Q = S.Q) (hT : D.data.T = S.V)
    {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (J : Fin m → Site s s) (w : Fin m → Amb d) :
    driftDerivative (D.formalEnergy 6) J w + driftDerivative D.formalFourth J w =
      driftFiniteCoeff (3-m/2) (fun t => mapPath S m t J w) := by
  let c := driftFiniteCoeff 2 D.data.f +
    driftFiniteCoeff 2 (fun t => driftFiniteEffectiveAction S.Q (S.V t) t 0)
  let F := diagonalCoeff (mapPath S 2) 2
  let G := diagonalCoeff (mapPath S 4) 1
  let H := diagonalCoeff (mapPath S 6) 0
  have he : (fun v => D.formalEnergy 6 v + D.formalFourth v) =
      fun v => c + F v + G v + H v :=
    funext fun v => (formal_coeff_diagonal D S hQ hT v).2
  have hF : ContDiffAt ℝ m F 0 :=
    (map_diag_coeff_smooth S 2 2 (by decide) (.inl rfl)).contDiffAt
  have hG : ContDiffAt ℝ m G 0 :=
    (map_diag_coeff_smooth S 1 4 (by decide) (.inr (.inl rfl))).contDiffAt
  have hH : ContDiffAt ℝ m H 0 :=
    (map_diag_coeff_smooth S 0 6 (by decide) (.inr (.inr rfl))).contDiffAt
  have hE := formal_energy_smooth D S hQ hT 6 (.inr (.inr rfl)) (r := m)
  have hc : driftDerivative (fun _ : Site s s → Amb d => c) J w = 0 := by
    unfold driftDerivative
    rw [iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
    rfl
  rw [← derivative_sum_two _ _ hE (formal_fourth_smooth D),he,
    derivative_sum_two _ _ ((contDiffAt_const.add hF).add hG) hH,
    derivative_sum_two _ _ (contDiffAt_const.add hF) hG,
    derivative_sum_two _ _ contDiffAt_const hF,hc,zero_add]
  unfold F G H
  rw [map_diag_coeff_read S 2 2 m (by decide) (.inl rfl),
    map_diag_coeff_read S 1 4 m (by decide) (.inr (.inl rfl)),
    map_diag_coeff_read S 0 6 m (by decide) (.inr (.inr rfl))]
  rcases hm with rfl | rfl | rfl <;> simp

end

end SigmaModel.DriftFoldedJets

