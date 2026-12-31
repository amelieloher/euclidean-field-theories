module

public import SigmaModel.Proofs.Drift.MapFolding.FoldedPositivity
public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier
public import SigmaModel.Proofs.Obs.EdgeLift.Forms

/-! Fourier data of the folded precision for LocPinnedCovariance (L3164–L3174).
The multiplier calculation adapts sigma-model's
SigmaModel/Proofs/Lift/Chart/Fourier.lean. -/

public section

open Finset
open scoped Matrix

namespace SigmaModel.LocPin

open Bg Bg.TorusGreenLemmas

theorem symbol_eq_omega (p : Fin 2 → ℝ) : latticeSymbol p = latticeOmega p := by
  unfold latticeSymbol latticeOmega
  apply sum_congr rfl
  intro i _
  rw [show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
  ring_nf

theorem fold_eigen {t w : ℕ} [NeZero t] [NeZero w] {κ : Lattice → ℝ}
    (hs : Summable fun z => |κ z|) (he : ∀ z, κ (-z) = κ z) (k x : Site t w) :
    ∑ y, (foldKernel (Periods.square t w).lift (Periods.square t w).proj
      (convKer κ) x y : ℂ) * rectWave k y =
      (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x := by
  let T := Periods.square t w
  let χ : AddChar (Site t w) ℂ :=
    { toFun := rectWave k, map_zero_eq_one' := wave_zero k, map_add_eq_mul' := wave_add k }
  have hn : Summable (fun z => ‖(κ z : ℂ)‖) := by simpa using hs
  have hp (z : Lattice) : χ (T.proj z) =
      latticeWave (ObsEdgeLift.realMomentum (torusMomentum k)) z :=
    (Bg.TorusFourier.proof t w).1 k z
  have hw := (Bg.QuotientFourierMultiplier.proof Lattice (Site t w) T.proj
    (fun z => (κ z : ℂ)) χ hn).2.2 x
  simp_rw [hp] at hw
  rw [show (∑' z, (κ z : ℂ) * latticeWave (ObsEdgeLift.realMomentum (torusMomentum k)) z) =
    (formSymbol κ (torusMomentum k) : ℂ) from ObsEdgeLift.waveSymbol_real he hs _] at hw
  convert hw using 1
  refine sum_congr rfl fun y _ => congrArg (· * rectWave k y) ?_
  rw [LiftChartBounds.fold_conv_displacement, Complex.ofReal_tsum]

theorem form_fold_posSemidef {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    (Matrix.of (foldKernel T.lift T.proj (convKer κ))).PosSemidef := by
  apply DriftMapFold.fold_conv_posSemidef T
    (ObsEdgeLift.weighted_summable F.rate_pos.le (by simpa [FormDistLe] using hκ.decay))
    (ObsEdgeLift.form_even hκ)
  intro p hp
  exact (mul_nonneg F.lower_pos.le (sum_nonneg fun i _ => by
    linarith [Real.cos_le_one (p i)])).trans (hκ.elliptic p hp).1

end SigmaModel.LocPin
