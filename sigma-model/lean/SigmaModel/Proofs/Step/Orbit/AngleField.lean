module

public import SigmaModel.Proofs.Step.Orbit.CoarseChords
public import SigmaModel.Proofs.Step.Orbit.GoodGerm
public import SigmaModel.Proofs.Step.Orbit.PredictionPath
public import SigmaModel.Proofs.Step.OrbitSupport.Geometry

/-! Close parent and mean jets at the angle sites of the short orbit (L1831–L1840). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore OrbitDomination MovedLongAux OrbitSupport

theorem predicted_zero_chord {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G]
    [AddCommGroup G'] {n : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)
    (V : Config G' n) (y : angleSites X x Q) (hu : 0 < X.u) (hK : 0 < X.Kc)
    (h : X.turnSq V (movedSample X x Q V 0) y < (X.Kc * X.u / 2) ^ 2) :
    ‖(X.predicted (meanState X x Q V) y : Amb n) - X.parent V y‖ < X.Kc * X.u / 2 := by
  classical
  have hz : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 := by
    ext i
    rfl
  have he : movedSample X x Q V 0 y = X.predicted (meanState X x Q V) y := by
    simp only [movedSample, StepOn.sample, angleSites_free X x Q y, dite_true,
      tangentSample, withFixed_empty, meanState, StepOn.predicted, Pi.zero_apply, hz,
      tang, inner_zero_right, zero_smul, sub_zero, smul_zero, add_zero]
  rw [StepOn.turnSq, he] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- A common bound on positive derivatives plus the zero-order chord controls the
ambient jets after subtracting the old anchor's parent. -/
theorem angle_field_jets {𝕜 : Type} [RCLike 𝕜] {n r m : ℕ}
    (X₀ : StepData) (x : Lattice) (Q : Finset Lattice)
    (V : Config Lattice n) (A : Fin m → Lattice → Skew n)
    (B : ℝ) (hu : 0 < X₀.u) (hK : 0 < X₀.Kc)
    (hV : ∀ b ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X₀.g.index x)),
      ‖Periods.plane.diff V b‖ < 4 * X₀.u') :
    let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
    let U := fun t => rotateSpins A t V
    let e₀ := V (X₀.g.index x)
    ∀ y : angleSites X x Q,
      euclNorm (X₀.g.index y - X₀.g.index x) ≤ (X₀.M' : ℝ) - 1 →
      4 * X₀.u' * stepNorm (X₀.g.index y - X₀.g.index x) + X₀.Kc * X₀.u / 2 ≤ B →
      X.turnSq V (movedSample X x Q V 0) y < (X₀.Kc * X₀.u / 2) ^ 2 →
      ContDiffAt ℝ r (fun t => (X.parent (U t) y : Amb n)) 0 →
      ContDiffAt ℝ r (fun t => (X.predicted (meanState X x Q (U t)) y : Amb n)) 0 →
      (∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j
        (fun t => (X.parent (U t) y : Amb n)) 0‖ ≤ B) →
      (∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j
        (fun t => (X.predicted (meanState X x Q (U t)) y : Amb n)) 0‖ ≤ B) →
      LiftFlatScore.JetAt r (fun t => (X.parent (U t) y : Amb n) - e₀) 0 B ∧
      LiftFlatScore.JetAt r
        (fun t => (X.predicted (meanState X x Q (U t)) y : Amb n) - e₀) 0 B := by
  intro X U e₀ y hy hB hch hes hps he hp
  have he0 : ‖(X.parent V y : Amb n) - e₀‖ ≤
      4 * X₀.u' * stepNorm (X₀.g.index y - X₀.g.index x) :=
    coarse_ball_chord V (X₀.g.index x) (X₀.g.index y) X₀.M' X₀.u' hy hV
  have hp0 := predicted_zero_chord X x Q V y hu hK hch
  have hU₀ : U 0 = V := ExpLogTuples.rotate_zero A V
  constructor
  · refine ⟨hes.sub contDiffAt_const, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero, hU₀]
      exact he0.trans (by linarith [mul_pos hK hu])
    · have hd := iteratedFDeriv_sub_apply (hes.of_le (by exact_mod_cast hj))
        (show ContDiffAt ℝ j (fun _ : Fin m → ℝ => (e₀ : Amb n)) 0 from contDiffAt_const)
      change iteratedFDeriv ℝ j (fun t => (X.parent (U t) y : Amb n) - e₀) 0 = _ at hd
      rw [hd, iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, sub_zero]
      exact he j hj (Nat.pos_of_ne_zero hj0)
  · refine ⟨hps.sub contDiffAt_const, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero, hU₀]
      have hEq : (X.predicted (meanState X x Q V) y : Amb n) - e₀ =
          ((X.predicted (meanState X x Q V) y : Amb n) - X.parent V y) +
            ((X.parent V y : Amb n) - e₀) := by abel
      rw [hEq]
      change ‖_‖ < X₀.Kc * X₀.u / 2 at hp0
      exact (norm_add_le _ _).trans ((add_le_add hp0.le he0).trans (by linarith))
    · have hd := iteratedFDeriv_sub_apply (hps.of_le (by exact_mod_cast hj))
        (show ContDiffAt ℝ j (fun _ : Fin m → ℝ => (e₀ : Amb n)) 0 from contDiffAt_const)
      change iteratedFDeriv ℝ j
        (fun t => (X.predicted (meanState X x Q (U t)) y : Amb n) - e₀) 0 = _ at hd
      rw [hd, iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, sub_zero]
      exact hp j hj (Nat.pos_of_ne_zero hj0)

end SigmaModel.Orbit

