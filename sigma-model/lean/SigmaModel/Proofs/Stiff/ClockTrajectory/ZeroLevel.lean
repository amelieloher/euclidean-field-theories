module

public import SigmaModel.Defs.Stiff.Systems
public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Drift.Finite.LevelZero
import SigmaModel.Proofs.Drift.MapContraction.FoldLimit
import SigmaModel.Proofs.Drift.MapContraction.MatchJets
import SigmaModel.Proofs.Drift.OneStep.FoldTimePath
import SigmaModel.Proofs.Stiff.ClockTrajectory.ChartSpin

/-!
# `ClockTrajectory`: the jets of level zero (`ZeroLevel`)
P2:L2980, L2993. At level zero the form is the nearest neighbour one and the polynomials vanish,
so the energy on every torus does not depend on the inverse coupling. Hence the folds of all
coefficients of positive order vanish and the folds of the others are the jets of the nearest
neighbour energy at the pole. For the scalar kernel the side tends to infinity.
-/

public section

open Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.ClockTrajectory

variable {d : ℕ}

/-- The jet equations of level zero: the right side does not depend on the inverse coupling. -/
private theorem level_jet (hd : 0 < d) {T : DriftSeries d Lattice}
    (hE : IsDriftEnergyJet Finset.univ laplaceForm 0 T) (R : ℕ) [NeZero R] (hR : 3 ≤ R)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Site R R) (w : Fin m → Amb d) (j : ℕ)
    (hj : j < 4 - m / 2) :
    iteratedDeriv j (fun t => ((T.eval t).fold (Periods.square R R)).entry m I w) 0 =
      if j = 0 then poleJet (fun q : Config (Site R R) (d+1) => torusEnergy 1 q) I w else 0 := by
  rw [hE R hR m hm I w j hj, poleJet_eq_chartSpin]
  have h : (fun t => driftDerivative (fun v : Site R R → Amb d =>
      driftFormalEnergy (Periods.square R R) Finset.univ laplaceForm 0
        (fun x => driftChartSpin (v x)) t) I w) =
      fun _ => driftDerivative (fun v : Site R R → Amb d =>
        torusEnergy 1 (fun x => driftChartSpin (v x))) I w := by
    funext t
    congr 2
    funext v
    exact (DriftLevelZero.proof (d+1) R (by omega) hR).1 _ t
  rw [h, iteratedDeriv_const]

/-- `ZeroLevel` for every localized series with the energy jets of level zero. -/
theorem zeroLevel_of_energyJet (hd : 0 < d) {h : ℝ} (hh : 0 < h) {T : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (hE : IsDriftEnergyJet Finset.univ laplaceForm 0 T)
    (hK : T.K 0 = convKer laplaceForm) : ZeroLevel T := by
  -- the scalar coefficients of positive order vanish on every torus
  have hfoldK : ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ a : Fin 3, a ≠ 0 → ∀ x y : Site R R,
      foldKernel (Periods.square R R).lift (Periods.square R R).proj (T.K a) x y = 0 := by
    intro R _ hR a ha x y
    have hw : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : Amb d)‖ = 1 := by simp
    have hj : a.val < 4 - 2 / 2 := a.isLt
    have he := level_jet hd hE R hR 2 (Or.inl rfl) ![x, y]
      (fun _ => EuclideanSpace.single ⟨0, hd⟩ 1) a.val hj
    have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
    rw [ite_eq_right ha0] at he
    simp only [DriftTensors.entry, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_self_eq_norm_sq, hw, one_pow, mul_one,
      DriftMapOneStepBounds.fold_eval_K hh hT, Fin.sum_univ_three, Fin.val_zero, pow_zero,
      one_mul, Fin.val_one, Fin.val_two] at he
    rw [DriftMapContraction.quadratic_jet] at he
    have h0 := (mul_eq_zero.1 he).resolve_left (by exact_mod_cast Nat.factorial_ne_zero a.val)
    fin_cases a
    · exact absurd rfl ha
    · exact h0
    · exact h0
  have hplane : ∀ a : Fin 3, a ≠ 0 → ∀ x y, T.K a x y = 0 := by
    intro a ha x y
    obtain ⟨κ, hκ, hs, -⟩ := hT.1 a
    have hκa : Summable (fun z => |κ z|) := hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
    have hlim := DriftMapContraction.tendsto_square_foldKernel κ hκa x y
    rw [← hκ] at hlim
    have h0 : κ (y - x) = 0 := by
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun s => ?_)
      exact (hfoldK (s+3) (by omega) a ha _ _).symm
    rw [hκ]
    exact h0
  intro t
  refine ⟨fun y => ?_, fun R _ hR => ?_⟩
  · change (∑ a : Fin 3, t ^ (a : ℕ) * T.K a 0 y) = laplaceForm y
    rw [Fin.sum_univ_three, hplane 1 (by decide), hplane 2 (by decide), hK]
    simp [convKer]
  refine ⟨?_, ?_⟩
  · funext I w
    have he : ∀ j : Fin 2, iteratedDeriv j.val (fun t =>
        ((T.eval t).fold (Periods.square R R)).entry 4 I w) 0 =
          if j.val = 0 then poleJet (fun q : Config (Site R R) (d+1) => torusEnergy 1 q) I w
            else 0 :=
      fun j => level_jet hd hE R hR 4 (Or.inr (Or.inl rfl)) I w j.val j.isLt
    have hfun : (fun t => ((T.eval t).fold (Periods.square R R)).entry 4 I w) =
        fun t => driftFoldTensor (Periods.square R R) (T.F 0) I w +
          t ^ 1 * driftFoldTensor (Periods.square R R) (T.F 1) I w + t ^ 2 * 0 := by
      funext s
      simp only [DriftTensors.entry, DriftMapOneStepBounds.fold_eval_F hh hT, Fin.sum_univ_two,
        Fin.val_zero, pow_zero, one_mul, Fin.val_one, mul_zero, add_zero]
    have h0 := he 0
    have h1 := he 1
    have j0 := DriftMapContraction.quadratic_jet
      (driftFoldTensor (Periods.square R R) (T.F 0) I w)
      (driftFoldTensor (Periods.square R R) (T.F 1) I w) 0 0
    have j1 := DriftMapContraction.quadratic_jet
      (driftFoldTensor (Periods.square R R) (T.F 0) I w)
      (driftFoldTensor (Periods.square R R) (T.F 1) I w) 0 1
    rw [← hfun] at j0 j1
    simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Matrix.cons_val_zero,
      ite_true] at j0 h0
    simp only [Fin.val_one, Nat.factorial_one, Nat.cast_one, one_mul, Matrix.cons_val_one,
      one_ne_zero, ite_false, Matrix.cons_val_zero] at j1 h1
    have hF0 := j0.symm.trans h0
    have hF1 := j1.symm.trans h1
    rw [DriftMapOneStepBounds.fold_eval_F hh hT, Fin.sum_univ_two, hF0, hF1, mul_zero, add_zero,
      Fin.val_zero, pow_zero, one_mul]
  · funext I w
    have he := level_jet hd hE R hR 6 (Or.inr (Or.inr rfl)) I w 0 (by decide)
    simpa only [iteratedDeriv_zero, DriftTensors.entry, DriftTensors.fold, DriftSeries.eval,
      ite_true] using he

end SigmaModel.ClockTrajectory
