module

public import SigmaModel.Proofs.Drift.MapFolding.TimeKernelJets
public import SigmaModel.Proofs.Drift.MapFolding.TimeSchur
import SigmaModel.Proofs.Obs.Energy.Geometry
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
# The time derivatives of the finite covariance, prediction and Schur entry

L2317–L2325 and L2430. Convert the fine weighted kernel norm to a
fixed rate in coarse lattice units and average over the block digits.
-/

public section

open Finset Filter SigmaModel.Bg
open scoped Matrix Matrix.Norms.Operator Topology

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

private theorem matrix_entry_time_jet {X : Type} [Fintype X] [DecidableEq X]
    (C : ℝ → Matrix X X ℝ) (u : ℝ) (j : ℕ)
    (hC : ContDiffAt ℝ j C u) (x y : X) :
    iteratedDeriv j (fun t => C t x y) u = iteratedDeriv j C u x y := by
  let e := (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap
  change iteratedFDeriv ℝ j (e ∘ C) u (fun _ => 1) =
    e (iteratedFDeriv ℝ j C u (fun _ => 1))
  exact DFunLike.congr_fun (e.iteratedFDeriv_comp_left hC le_rfl) (fun _ => 1)

theorem coarse_covariance_time_jets {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C : ℝ → Matrix X X ℝ) (u : ℝ) (n : ℕ)
    {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hs : ContDiffAt ℝ n C u)
    (hb : ∀ j ≤ n, MatrixKernelBound P.dist a (iteratedDeriv j C u) K K) :
    let M := max 1 (K * Real.exp (4 * a * g.side))
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
    let R (t : ℝ) := C t * (driftAverageMatrix g P Q)ᵀ
    let S (t : ℝ) : Matrix Y Y ℝ := 1 - driftAverageMatrix g P Q * R t
    (∀ x y, ContDiffAt ℝ n (fun t => C t x y) u) ∧
    (∀ x y, ContDiffAt ℝ n (fun t => R t x y) u) ∧
    (∀ x y, ContDiffAt ℝ n (fun t => S t x y) u) ∧
    (∀ j ≤ n, ∀ x y k l,
      |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-(a * g.side) * Q.dist x y)) ∧
    (∀ j ≤ n, ∀ x y k,
      |iteratedDeriv j (fun t => R t (site (x,k)) y) u| ≤
        M * Real.exp (-(a * g.side) * Q.dist x y)) ∧
    ∀ j ≤ n, ∀ x y,
      |iteratedDeriv j (fun t => S t x y) u| ≤
        (1 + M) * Real.exp (-(a * g.side) * Q.dist x y) := by
  intro M site R S
  have hc (x y : X) : ContDiffAt ℝ n (fun t => C t x y) u :=
    (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.contDiff.contDiffAt.comp u hs
  have hr := prediction_line_smooth hg.lawful P Q hPQ C u n hc
  have hC' (j : ℕ) (hj : j ≤ n) (x y : X) :
      |iteratedDeriv j (fun t => C t x y) u| ≤ K * Real.exp (-a * P.dist x y) := by
    rw [matrix_entry_time_jet C u j (hs.of_le (by exact_mod_cast hj))]
    have hh := ((hb j hj).1 x).1.le_tsum y (fun z _ => by positivity)
    calc
      _ ≤ K / Real.exp (a * P.dist x y) := by
        apply (le_div_iff₀ (Real.exp_pos (a * P.dist x y))).mpr
        rw [mul_comm, ← Real.norm_eq_abs]
        exact hh.trans ((hb j hj).1 x).2
      _ = _ := by rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  have hblock (j : ℕ) (hj : j ≤ n) (x y : Y) (k l : g.block) :
      |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-(a * g.side) * Q.dist x y) := by
    have hk := ObsEnergy.block_diameter hg.lawful
      ((ObsFold.mem_block hg.lawful _).mp k.property)
    have hl := ObsEnergy.block_diameter hg.lawful
      ((ObsFold.mem_block hg.lawful _).mp l.property)
    have hd : euclNorm (l.val - k.val) ≤ 4 * g.side := by
      rw [sub_eq_add_neg]
      have h := ObsTorus.euclNorm_add_le l.val (-k.val)
      rw [ObsTorus.euclNorm_neg] at h
      linarith
    refine (hC' j hj _ _).trans ((mul_le_mul_of_nonneg_left
      (fine_bound_to_coarse hg.lawful P Q hPQ x y k l ha) hK).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK).trans (le_max_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_left hd ha]
  have hR' (j : ℕ) (hj : j ≤ n) (x y : Y) (k : g.block) :
      |iteratedDeriv j (fun t => R t (site (x,k)) y) u| ≤
        M * Real.exp (-(a * g.side) * Q.dist x y) := by
    have h := prediction_jet_bound hg P Q hPQ C u (a * g.side) 1 j zero_le_one
      (fun x y => (hc x y).of_le (by exact_mod_cast hj)) (fun _ _ => M)
      (fun _ _ => zero_le_one.trans (le_max_left _ _))
      (fun x y k l => by simpa only [one_pow, mul_one] using hblock j hj x y k l) x y k
    simpa only [← sum_mul, ObsEnergy.grid_weight_sum hg, one_mul, one_pow, mul_one] using h
  obtain ⟨hS, hS'⟩ := schur_time_jet_bound hg P Q hPQ R u n
    (zero_le_one.trans (le_max_left _ _ : 1 ≤ M)) hr hR'
  exact ⟨hc, hr, hS, hblock, hR', hS'⟩

end SigmaModel.DriftMapFold
