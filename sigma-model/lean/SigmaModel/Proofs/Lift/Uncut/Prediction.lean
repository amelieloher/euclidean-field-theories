module

public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Statements.Obs.Assembly
public import SigmaModel.Proofs.Loc.FreeMoment.Kernels
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source

/-! The compensated prediction in L4003–L4005 has a uniform absolute
row budget, including grids of fixed small side. (LiftUncutSmooth.) -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg ObsFold LiftUncut
open scoped Matrix

private theorem truncate_abs {g : StepGrid} {C : Lattice → Lattice → ℝ}
    (s : ℝ) (x : Lattice) {B : ℝ} (h : Summable fun y => ‖g.pred C x y‖)
    (hB : (∑' y, ‖g.pred C x y‖) ≤ B) :
    Summable (fun y => ‖liftTruncatedPred g C s x y‖) ∧
      (∑' y, ‖liftTruncatedPred g C s x y‖) ≤ 1 + 2*B := by
  classical
  let k (y : Lattice) := if g.centreDist x y ≤ s ^ 6 then g.pred C x y else 0
  have hk_le (y : Lattice) : ‖k y‖ ≤ ‖g.pred C x y‖ := by
    dsimp [k]; split <;> simp
  have hk := h.of_nonneg_of_le (fun _ => norm_nonneg _) hk_le
  have hks := (hk.tsum_le_tsum hk_le h).trans hB
  let c (y : Lattice) := if y = g.index x then 1 - ∑' z, k z else 0
  have hc : Summable fun y => ‖c y‖ :=
    summable_of_ne_finset_zero (s := {g.index x}) fun y hy =>
      by simp [c, Finset.mem_singleton.not.mp hy]
  obtain ⟨hs, _⟩ := trunc_row s x h
  refine ⟨hs, ?_⟩
  change (∑' y, ‖k y + c y‖) ≤ _
  have hnorm := norm_tsum_le_tsum_norm hk
  have hcs : (∑' y, ‖c y‖) = ‖1 - ∑' z, k z‖ := by
    rw [tsum_eq_single (g.index x)]
    · simp [c]
    · intro y hy
      simp [c, hy]
  calc
    _ ≤ ∑' y, (‖k y‖ + ‖c y‖) := hs.tsum_le_tsum (fun _ => norm_add_le _ _) (hk.add hc)
    _ ≤ _ := by
      rw [hk.tsum_add hc, hcs]
      have hh := norm_sub_le (1 : ℝ) (∑' z, k z)
      rw [norm_one] at hh
      linarith

/-- Uniform entry and row bounds for the actual truncated prediction. -/
theorem prediction_row_bound (A : ℕ → ℝ) (F : FormClass) (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n [NeZero L] (D : LiftStepData n L),
      D.grid.IsRegular A → D.grid.side = L → IsForm F D.form →
      D.grid.IsCovariance D.form D.covariance →
      ∀ x : Fine D, ∑ Y : Coarse D, ‖pred D x Y‖ ≤ B := by
  obtain ⟨c, K, hc, hK, hcov⟩ := Covariance.proof A F L
  let B := 1 + 2 * (K * max (A 0) 0)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n _ D hg hL hform hcov' x
  obtain ⟨_, C, _, huniq, hbounds, _⟩ := hcov D.grid hg hL D.form hform
  have he := huniq D.covariance hcov'
  have hC : KernelLe (fun _ _ => 0) 0 C K K := by
    have h := kernelLe_mono (fun _ _ => Real.sqrt_nonneg _) hc.le le_rfl le_rfl hbounds
    simpa only [KernelLe, KernelBound, zero_mul, Real.exp_zero, one_mul] using h
  let R := max (A 0) 0
  have hG : KernelLe (fun _ _ => 0) 0 D.grid.avg R R := by
    have hz (k : Lattice) (hk : k ∉ D.grid.block) : D.grid.weight k = 0 := by
      have hi : D.grid.index k ≠ 0 := fun h => hk ((mem_block hg.lawful k).mpr h)
      simp [StepGrid.weight, StepGrid.rawWeight, hi]
    have hs : Summable (fun x => ‖D.grid.weight x‖) :=
      summable_of_ne_finset_zero (s := D.grid.block) fun k hk => by rw [hz k hk, norm_zero]
    have hsum : (∑' x, ‖D.grid.weight x‖) ≤ R := by
      rw [tsum_eq_sum (s := D.grid.block) (fun k hk => by rw [hz k hk, norm_zero])]
      exact (by simpa [latticeDiff, Real.norm_eq_abs] using hg.diff_le [] D.grid.block :
        ∑ x ∈ D.grid.block, ‖D.grid.weight x‖ ≤ A 0).trans (le_max_left _ _)
    constructor
    · intro Y
      let e := Equiv.subRight (D.grid.mat *ᵥ Y)
      simpa only [zero_mul, Real.exp_zero, one_mul, StepGrid.avg, Function.comp_def, e,
        Equiv.subRight_apply] using
        And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hsum)
    · intro x
      have ho (Y : Lattice) (hY : Y ≠ D.grid.index x) : ‖D.grid.avg Y x‖ = 0 := by
        rw [avg_eq_zero_of_index_ne hg.lawful hY.symm, norm_zero]
      simp only [zero_mul, Real.exp_zero, one_mul]
      refine ⟨summable_of_ne_finset_zero (s := {D.grid.index x}) (by simpa using ho), ?_⟩
      rw [tsum_eq_single (D.grid.index x) ho]
      exact (hs.le_tsum _ (fun y _ => norm_nonneg (D.grid.weight y))).trans hsum
  have hp := (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 C (kerT D.grid.avg) K K R R
    le_rfl hK.le hK.le (le_max_right _ _) (le_max_right _ _)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by simp) hC ⟨hG.2, hG.1⟩).2
  change KernelLe _ _ (kerMul C (kerT D.grid.avg)) _ _ at hp
  rw [← pred_eq hg.lawful, ← he] at hp
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  have hh : Summable (fun y => ‖D.grid.pred D.covariance (T.lift x) y‖) ∧
      (∑' y, ‖D.grid.pred D.covariance (T.lift x) y‖) ≤ K * R := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using hp.1 (T.lift x)
  obtain ⟨hs, h⟩ := truncate_abs (Real.log D.strength) (T.lift x) hh.1 hh.2
  exact LocFreeMoment.fold_row_bound _ T.lift U.proj x hs h

end SigmaModel.LiftUncutSmoothProof
