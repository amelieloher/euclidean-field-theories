module

public import SigmaModel.Proofs.Obs.Trace.Star
public import SigmaModel.Proofs.Obs.Trace.RowMass
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
import SigmaModel.Proofs.Tools.Kernels.BlockColumns

/-! Row bounds and block covariance in an ordinary free tower (L897-L918). -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace
open ObsTorus ObsFold

/-- Uniform inputs to the variance argument, fixed before the starting depth and chain length. -/
structure TraceTower where
  φ : ℝ → ℝ
  L : ℕ
  large : 4 ≤ L
  A : ℕ → ℝ
  F : FormClass
  κ : ℕ → Lattice → ℝ
  C : ℕ → Lattice → Lattice → ℝ
  regular : (ordinaryGrid φ L).IsRegular A
  form : ∀ i, IsForm F (κ i)
  tower : IsFreeTower (fun _ => ordinaryGrid φ L) κ C
  a : ℝ
  B : ℝ
  M : ℝ
  rate_pos : 0 < a
  row_pos : 0 < B
  cov_pos : 0 < M
  rows : ∀ k h x, StarLe a (ancestor (fun _ => ordinaryGrid φ L) k x h)
    (predChain (fun _ => ordinaryGrid φ L) C k h x) B
  mass : ∀ i x, HasSum ((ordinaryGrid φ L).pred (C i) x) 1
  cov : ∀ i, KernelLe (fun x y => euclNorm (x - y)) a (C i) M M
  symmetric : ∀ i x y, C i x y = C i y x

namespace TraceTower

variable (D : TraceTower)

abbrev grid : ℕ → StepGrid := fun _ => ordinaryGrid D.φ D.L
noncomputable abbrev row (k h : ℕ) := predChain D.grid D.C k h
abbrev anc (k h : ℕ) (x : Lattice) := ancestor D.grid k x h

theorem side_pos : 0 < D.L := by have := D.large; omega

theorem pred_abs (i : ℕ) : AbsBound ((D.grid i).pred (D.C i)) := by
  rw [pred_eq D.regular.lawful]
  exact ((cov_abs (D.tower.cov i)).mul (avg_abs D.regular).transpose).2

theorem chain_abs (k h : ℕ) : AbsBound (D.row k h) := by
  induction h with
  | zero => exact absBound_one
  | succ h ih => exact (ih.mul (D.pred_abs (k + h))).2

theorem chain_mass (k h : ℕ) (x : Lattice) : HasSum (D.row k h x) 1 := by
  induction h with
  | zero => exact delta_mass x
  | succ h ih =>
    have hh := kerMul_mass (D.chain_abs k h) (D.pred_abs (k + h)) (D.mass (k + h)) x
    rwa [ih.tsum_eq] at hh

theorem chain_shift (k h : ℕ) (x Y Z : Lattice) :
    D.row k h (x + D.L ^ h • Z) (Y + Z) = D.row k h x Y := by
  induction h generalizing x Y Z with
  | zero => simp [row, predChain, kerOne]
  | succ h ih =>
    let z := D.L • Z
    have hz : D.L ^ (h + 1) • Z = D.L ^ h • z := by rw [pow_succ, mul_smul]
    change kerMul (D.row k h) ((D.grid (k + h)).pred (D.C (k + h)))
      (x + D.L ^ (h + 1) • Z) (Y + Z) = _
    rw [hz, kerMul, ← (Equiv.addRight z).tsum_eq]
    apply tsum_congr
    intro w
    have hs : Summable (fun u => |D.κ (k + h) u|) := by
      simpa only [convKer, sub_zero, Real.norm_eq_abs] using
        (conv_abs (D.form (k + h))).row 0
    have hp := DriftHighPrediction.prediction_translate D.regular hs (D.tower.cov (k + h)) w Y Z
    rw [LiftBandFine.ordinary_mat] at hp
    change D.row k h (x + D.L ^ h • z) (w + z) *
      (D.grid (k + h)).pred (D.C (k + h)) (w + z) (Y + Z) =
      D.row k h x w * (D.grid (k + h)).pred (D.C (k + h)) w Y
    rw [ih, hp]

theorem anc_shift (k h : ℕ) (x Z : Lattice) :
    D.anc k h (x + D.L ^ h • Z) = D.anc k h x + Z := by
  simp only [anc, LiftBandFine.ancestor_pow D.φ D.side_pos]
  rw [← LiftBandFine.ordinary_mat,
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos _)).index_add]

theorem weighted_row (k h : ℕ) (x : Lattice) :
    Summable (fun Y => Real.exp (D.a * euclNorm (Y - D.anc k h x)) * ‖D.row k h x Y‖) ∧
    (∑' Y, Real.exp (D.a * euclNorm (Y - D.anc k h x)) * ‖D.row k h x Y‖) ≤ D.B := by
  let W (Y : Lattice) := weight D.a (euclNorm (Y - D.anc k h x)) * |D.row k h x Y|
  have hW (Y : Lattice) : 0 ≤ W Y :=
    mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _)
  have hs := summable_of_sum_le hW (D.rows k h x)
  have hle (Y : Lattice) :
      Real.exp (D.a * euclNorm (Y - D.anc k h x)) * ‖D.row k h x Y‖ ≤ W Y := by
    rw [Real.norm_eq_abs]
    dsimp [W, weight]
    have hr := euclNorm_nonneg (Y - D.anc k h x)
    have hp : 1 ≤ (1 + euclNorm (Y - D.anc k h x)) ^ 3 :=
      one_le_pow₀ (by linarith)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hp
  have hs' := hs.of_nonneg_of_le (fun _ => by positivity) hle
  exact ⟨hs', (hs'.tsum_le_tsum hle hs).trans (Real.tsum_le_of_sum_le hW (D.rows k h x))⟩

theorem chain_weighted (k h : ℕ) :
    KernelLe (fun x Y => euclNorm (Y - D.anc k h x)) D.a (D.row k h)
      D.B ((D.L : ℝ) ^ (2 * h) * D.B) := by
  have hw := Tools.ordinary_kernelLe_of_covariant_row_sums
    (T := Periods.plane) (T' := Periods.plane)
    (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
    (DriftHighPrediction.plane_coarse D.φ (D.L ^ h))
    (fun x Y => euclNorm (Y - D.anc k h x)) (D.row k h)
    (fun x Y z => by
      change Real.exp (D.a * euclNorm (Y + z - D.anc k h
        (x + (ordinaryGrid D.φ (D.L ^ h)).mat *ᵥ z))) *
        ‖D.row k h (x + (ordinaryGrid D.φ (D.L ^ h)).mat *ᵥ z) (Y + z)‖ = _
      rw [LiftBandFine.ordinary_mat, D.anc_shift, D.chain_shift, add_sub_add_right_eq_sub])
    (D.weighted_row k h)
  simpa only [Nat.cast_pow, ← pow_mul, mul_comm h 2] using hw

end TraceTower
end SigmaModel.ObsTrace
