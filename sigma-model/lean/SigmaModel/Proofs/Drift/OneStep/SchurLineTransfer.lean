module

public import SigmaModel.Proofs.Drift.OneStep.SchurLineBounds
public import SigmaModel.Proofs.Drift.OneStep.SchurJetLimit
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Plane limit of finite scalar line estimates

L2310–2348. Exact scalar folds and bounded line derivatives
give the first and second derivatives of the plane kernel.
-/

public section

open Filter Set
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard

theorem scalar_rate_mono {F : FormClass} {h h' ε ε' : ℝ} (hr : h' ≤ h)
    (hε : ε ≤ ε') {k : Lattice → ℝ} (hk : IsDriftScalar F h ε k) :
    IsDriftScalar F h' ε' k := by
  obtain ⟨hs, hz, he, k₀, hF, hs₀, hb⟩ := hk
  have hmono {k : Lattice → ℝ} (hs : Summable (fun x => |k x| * Real.exp (h * latticeSize x))) :
      Summable (fun x => |k x| * Real.exp (h' * latticeSize x)) :=
    hs.of_nonneg_of_le (fun _ => by positivity) fun x => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (abs_nonneg _)
  refine ⟨hmono hs, hz, he, k₀, hF, hmono hs₀, ?_⟩
  refine (iSup₂_le fun p hp => (le_iSup₂_of_le p (fun i =>
    (hp i).trans_le hr) le_rfl).trans hb).trans (ENNReal.ofReal_le_ofReal hε)

theorem exact_square_schur_fold {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {Ag : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag) {k : Lattice → ℝ}
    (hk : Summable (fun x => |k x|)) {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance k C) (s : ℕ) :
    squareSchur φ L s k =
      foldKernel (squarePeriods s).lift (squarePeriods s).proj
        (convKer ((ordinaryGrid φ L).nextForm C)) := by
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let V := squarePeriods s
  obtain ⟨hInv, _, hF⟩ := DriftMapFold.fold_summable_step hg hk hC P V
    (ObsFold.square_coarse φ L (s + 3))
  change _ = foldKernel V.lift V.proj (convKer ((ordinaryGrid φ L).nextForm C))
  rw [← hF, hInv]
  rfl

theorem line_jet_limit_scaled {r c M E : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (S : ℝ → Lattice → ℝ)
    (S₀ : (s : ℕ) → ℝ → Site (s+3) (s+3) → Site (s+3) (s+3) → ℝ)
    (hFold : ∀ t ∈ Ioo (-r) (1+r), Summable (fun x => |S t x|) ∧ ∀ s,
      S₀ s t = foldKernel (squarePeriods s).lift (squarePeriods s).proj (convKer (S t)))
    (hLine : ∀ s t, t ∈ Ioo (-r) (1+r) →
      (∀ x y, ContDiffAt ℝ 3 (fun v => S₀ s v x y) t) ∧
      ∀ j : ℕ, 0 < j → j ≤ 3 → ∀ x y,
        |iteratedDeriv j (fun v => S₀ s v x y) t| ≤
          M * Real.exp (-c * (squarePeriods s).dist x y) * E ^ j) :
    ∀ t ∈ Ioo (-r) (1+r), ∀ x,
        let f (v : ℝ) := S v x
        DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
        ∀ j : ℕ, j ≤ 2 →
          Tendsto (fun s => iteratedDeriv j (fun v => S₀ s v 0 ((squarePeriods s).proj x)) t)
            atTop (𝓝 (iteratedDeriv j f t)) ∧
          (0 < j → |iteratedDeriv j f t| ≤ M * Real.exp (-c * euclNorm x) * E ^ j) := by
  let B := M * (max 1 E) ^ 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBound (s : ℕ) (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) (j : ℕ) (hj : 0 < j)
      (hj' : j ≤ 3) (x y : Site (s+3) (s+3)) :
      |iteratedDeriv j (fun v => S₀ s v x y) t| ≤
        B * Real.exp (-c * (squarePeriods s).dist x y) := by
    refine ((hLine s t ht).2 j hj hj' x y).trans ?_
    dsimp only [B]
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (Real.exp_nonneg _)
    exact (pow_le_pow_left₀ hE (le_max_right 1 E) j).trans
      (pow_le_pow_right₀ (le_max_left 1 E) hj')
  have hJets := scalar_line_entry_jets hc hB S S₀ hFold
    (fun s t ht x y => (hLine s t ht).1 x y) hBound
  intro t ht x
  obtain ⟨h₁, h₂, hj⟩ := hJets t ht 0 x
  simp only [sub_zero, map_zero] at h₁ h₂ hj
  refine ⟨h₁, h₂, fun j hj' => ⟨(hj j hj').1, fun hj₀ => ?_⟩⟩
  refine le_of_tendsto (hj j hj').1.abs ?_
  filter_upwards [square_dist_eventually_eq (0 : Lattice) x] with s hs
  have hb := (hLine s t ht).2 j hj₀ (hj'.trans (by decide)) 0 ((squarePeriods s).proj x)
  simp only [map_zero, sub_zero] at hs
  rw [hs] at hb
  exact hb

end SigmaModel.DriftMapOneStepBounds
