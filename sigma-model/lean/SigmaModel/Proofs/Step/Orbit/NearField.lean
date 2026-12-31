module

public import SigmaModel.Proofs.Step.Orbit.CoarseChords
public import SigmaModel.Proofs.Step.Orbit.PlanePrediction
public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Exp.LogTuples.Jets

/-! The old pole's projected output field inside the coarse test ball (L1836). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore ObsLoads OrbitSupport
open scoped Matrix

/-- The value of the projected output spin is small by the chord walk. The positive
jets cost the same polynomial rotation weight. -/
theorem near_field_jet (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : Lattice) (M m r : ℕ) (u : ℝ),
      0 ≤ u → m ≤ 8 → r ≤ 8 →
      ∀ (V : Config Lattice n) (A : Fin m → Lattice → Skew n),
      (∀ b ∈ Periods.plane.bondsIn (Periods.plane.ball M o),
        ‖Periods.plane.diff V b‖ < 4 * u) →
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (Periods.plane.graphDist y o : ℝ)) ^ 8 * ‖v‖) →
      ∀ z : Lattice, euclNorm z ≤ (M : ℝ) - 1 → 256 * u * (1 + euclNorm z) ^ 8 ≤ 1 →
      LiftFlatScore.JetAt r
        (fun t => tang (V o : Amb n) (rotateSpins A t V (o + z) : Amb n)) 0
        (C * u * (1 + euclNorm z) ^ 8) := by
  obtain ⟨C, hC, hspin⟩ := FarPrediction.rotated_spin_bound n 8
  let D := 8 + 256 * (8 * C) ^ 8
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro o M m r u hu hm hr V A hV hA z hz hs
  let w := 256 * u * (1 + euclNorm z) ^ 8
  let U := fun t => rotateSpins A t V (o + z)
  let v := fun t => (U t : Amb n) - V o
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hA' (i : Fin m) (v : Amb n) :
      ‖Matrix.toEuclideanLin (A i (o + z) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        w * ‖v‖ := by
    refine (hA i (o + z) v).trans ?_
    have hd : Periods.plane.graphDist (o + z) o = stepNorm z := by
      rw [graphDist_symm, plane_graphDist, add_sub_cancel_left]
    rw [hd]
    have hnorm := ExpLocalTerms.stepNorm_le_two z
    have hw' : 1 + (stepNorm z : ℝ) ≤ 2 * (1 + euclNorm z) := by linarith
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ u * (2 * (1 + euclNorm z)) ^ 8 := by gcongr
      _ = w := by dsimp [w]; rw [mul_pow]; ring
  have hU₀ : U 0 = V (o + z) := by
    exact congrFun (ExpLogTuples.rotate_zero A V) (o + z)
  have hsm : ContDiffAt ℝ r (fun t => (U t : Amb n)) 0 :=
    (hspin A V (o + z)).1.contDiffAt.of_le (by exact_mod_cast hr)
  have hjet : LiftFlatScore.JetAt r v 0 (D * u * (1 + euclNorm z) ^ 8) := by
    refine ⟨hsm.sub contDiffAt_const, fun j hj => ?_⟩
    by_cases hj₀ : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      dsimp [v]
      rw [hU₀]
      have h := coarse_ball_chord V o (o + z) M u (by simpa using hz) hV
      rw [add_sub_cancel_left] at h
      have hwz : euclNorm z ≤ (1 + euclNorm z) ^ 8 := by
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_self_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by norm_num))
      refine h.trans ?_
      calc
        _ ≤ 4 * u * (2 * euclNorm z) := by gcongr; exact ExpLocalTerms.stepNorm_le_two z
        _ ≤ 8 * u * (1 + euclNorm z) ^ 8 := by nlinarith [mul_le_mul_of_nonneg_left hwz hu]
        _ ≤ _ := by dsimp [D]; gcongr; linarith [pow_nonneg (show 0 ≤ 8 * C by positivity) 8]
    · have hd := iteratedFDeriv_sub_apply (hsm.of_le (by exact_mod_cast hj))
        (show ContDiffAt ℝ j (fun _ : Fin m → ℝ => (V o : Amb n)) 0 from contDiffAt_const)
      change iteratedFDeriv ℝ j v 0 = _ at hd
      rw [hd, iteratedFDeriv_const_of_ne hj₀, Pi.zero_apply, sub_zero]
      have h := (hspin A V (o + z)).2 w hw hA' 0 j (hj.trans hr)
      refine h.trans ?_
      rw [mul_pow]
      have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
      have hpow : (C * (m : ℝ)) ^ j ≤ (8 * C) ^ 8 := by
        have hh : C * (m : ℝ) ≤ 8 * C := by
          rw [mul_comm 8]
          exact mul_le_mul_of_nonneg_left hm' (by positivity)
        exact (pow_le_pow_left₀ (by positivity) hh j).trans
          (pow_le_pow_right₀ (by linarith) (hj.trans hr))
      have hwj : w ^ j ≤ w := by
        simpa using pow_le_pow_of_le_one hw hs (Nat.pos_of_ne_zero hj₀)
      refine (mul_le_mul hpow hwj (by positivity) (by positivity)).trans ?_
      dsimp [D, w]
      nlinarith only [show 0 ≤ 8 * u * (1 + euclNorm z) ^ 8 by positivity]
  have hL : ‖tangL (V o : Amb n)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    rw [one_mul]
    exact DensityTransferBound.tang_norm_le (V o) v
  have hEq : (fun t => tang (V o : Amb n) (U t : Amb n)) = tangL (V o : Amb n) ∘ v := by
    funext t
    change tangL (V o : Amb n) (U t : Amb n) =
      tangL (V o : Amb n) ((U t : Amb n) - V o)
    rw [map_sub]
    have h0 : tangL (V o : Amb n) (V o : Amb n) = 0 := by
      change tang (V o : Amb n) (V o : Amb n) = 0
      simp [tang]
    rw [h0, sub_zero]
  change LiftFlatScore.JetAt r (fun t => tang (V o : Amb n) (U t : Amb n)) 0 _
  rw [hEq]
  exact (hjet.map (tangL (V o : Amb n))).mono (mul_le_of_le_one_left hjet.nonneg hL)

end SigmaModel.Orbit
