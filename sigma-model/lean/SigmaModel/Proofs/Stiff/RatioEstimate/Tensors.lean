module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Tools.TorusDist.Distance
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.JetDefects.Coordinates
import SigmaModel.Proofs.Drift.MapFolding.PeriodInput
import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import SigmaModel.Proofs.Drift.PlaneMap.FoldTensor
import SigmaModel.Proofs.Drift.OneStep.FoldNorms
import SigmaModel.Proofs.Drift.OneStep.TensorNorm
import SigmaModel.Proofs.Stiff.RatioEstimate.Pole

/-!
# Finite tensor inputs of `ReferenceRatioEstimate`

P2:L2993--L3011. The quartic and sextic tensors of the folded trajectory and of the incoming
energy are bounded, multilinear and translation invariant on the finite torus, which is what the
finite-map regularity estimate asks. Distances of the square torus are compared.
-/

public section

open scoped ENNReal
open SigmaModel.Stiff SigmaModel.Compact

namespace SigmaModel.ReferenceRatioEstimate

/-- Euclidean quotient distance is at most graph distance. -/
theorem square_dist_le_siteDist {s : ℕ} [NeZero s] (x y : Site s s) :
    (Periods.square s s).dist x y ≤ (siteDist x y : ℝ) := by
  have hp : (Periods.square s s).proj ![(y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs] =
      y - x := by
    apply Prod.ext <;> exact ZMod.coe_valMinAbs _
  have hn : stepNorm ![(y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs] = siteDist x y := by
    unfold siteDist stepNorm
    change (y.1 - x.1).valMinAbs.natAbs + (y.2 - x.2).valMinAbs.natAbs =
      (x.1 - y.1).valMinAbs.natAbs + (x.2 - y.2).valMinAbs.natAbs
    rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
  refine (Tools.dist_le_graphDist _ x y).trans (Nat.cast_le.2 ?_)
  exact hn ▸ ObsLoads.graphDist_le _ hp

/-- Graph distance is at most twice Euclidean quotient distance. -/
theorem siteDist_le_two_square_dist {s : ℕ} [NeZero s] (x y : Site s s) :
    (siteDist x y : ℝ) ≤ 2 * (Periods.square s s).dist x y := by
  obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest (Periods.square s s) x y
  have h0 : ((z 0 : ℤ) : ZMod s) = y.1 - x.1 := congrArg Prod.fst hz
  have h1 : ((z 1 : ℤ) : ZMod s) = y.2 - x.2 := congrArg Prod.snd hz
  have hcoord (w : ZMod s) (k : ℤ) (hk : (k : ZMod s) = w) :
      w.valMinAbs.natAbs ≤ k.natAbs := by
    subst hk
    exact ZMod.natAbs_min_of_le_div_two s _ k (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)
  have hs : siteDist x y ≤ stepNorm z := by
    have e0 := hcoord (y.1 - x.1) (z 0) h0
    have e1 := hcoord (y.2 - x.2) (z 1) h1
    unfold siteDist stepNorm
    rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
    exact add_le_add e0 e1
  rw [← he]
  exact (Nat.cast_le.2 hs).trans (DriftHighPrediction.stepNorm_le_two_eucl z)

/-- The largest distance between two labels is the distance between them. -/
theorem iSup_pair_le {X : Type} {dist : X → X → ℝ} (hself : ∀ x, dist x x = 0)
    (hsymm : ∀ x y, dist x y = dist y x) (h0 : ∀ x y, 0 ≤ dist x y) (I : Fin 2 → X) :
    (⨆ a, ⨆ b, dist (I a) (I b)) ≤ dist (I 0) (I 1) := by
  refine ciSup_le fun a => ciSup_le fun b => ?_
  fin_cases a <;> fin_cases b
  · simpa only [hself] using h0 _ _
  · exact le_rfl
  · exact (hsymm _ _).le
  · simpa only [hself] using h0 _ _

theorem le_iSup_pair {X : Type} (dist : X → X → ℝ) {m : ℕ} (I : Fin m → X) (a b : Fin m) :
    dist (I a) (I b) ≤ ⨆ a, ⨆ b, dist (I a) (I b) :=
  (le_ciSup (Set.finite_range fun b => dist (I a) (I b)).bddAbove b).trans
    (le_ciSup (f := fun a => ⨆ b, dist (I a) (I b)) (Set.finite_range _).bddAbove a)

/-- One entry of a tensor with a bounded weighted norm. -/
theorem entry_le_of_norm {d m : ℕ} {X : Type} {dist : X → X → ℝ} {h B : ℝ} (hB : 0 ≤ B)
    {T : DriftTensor d X m} (hT : driftTensorNorm dist h T ≤ ENNReal.ofReal B)
    (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    |T I w| ≤ B * Real.exp (-(h * ⨆ a, ⨆ b, dist (I a) (I b))) := by
  have h1 : Real.exp (h * ⨆ a, ⨆ b, dist (I a) (I b)) * |T I w| ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    refine le_trans ?_ hT
    exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-- A scalar Hessian with exponentially decaying entries has a bounded degree-two norm. -/
theorem scalar_entry_norm_le {d : ℕ} {X : Type} {dist : X → X → ℝ} (hself : ∀ x, dist x x = 0)
    (hsymm : ∀ x y, dist x y = dist y x) (h0 : ∀ x y, 0 ≤ dist x y) {ρ c M : ℝ}
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (hM : 0 ≤ M) {T : DriftTensors d X}
    (hK : ∀ x y, |T.K x y| ≤ M * Real.exp (-c * dist x y)) :
    driftTensorNorm dist ρ (T.entry 2) ≤ ENNReal.ofReal M := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  have hi : |inner ℝ (w 0) (w 1)| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  change _ * |T.K (I 0) (I 1) * inner ℝ (w 0) (w 1)| ≤ M
  rw [abs_mul]
  have h1 := iSup_pair_le hself hsymm h0 I
  calc _ ≤ Real.exp (ρ * dist (I 0) (I 1)) * (M * Real.exp (-c * dist (I 0) (I 1))) := by
        refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hρ)) ?_
          (by positivity) (Real.exp_pos _).le
        exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (hK _ _)
    _ = M * Real.exp (-(c - ρ) * dist (I 0) (I 1)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ M := by
        refine mul_le_of_le_one_right hM (Real.exp_le_one_iff.2 ?_)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (h0 _ _)

/-- The hypotheses of the finite-map estimate on the quartic and sextic tensors. -/
@[expose] def TensorInput {d R : ℕ} [NeZero R] (ρ B : ℝ) (U : DriftTensors d (Site R R)) : Prop :=
  ∀ m, m = 4 ∨ m = 6 →
    driftTensorNorm (Periods.square R R).dist ρ (U.entry m) ≤ ENNReal.ofReal B ∧
    (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, U.entry m I w = A w) ∧
    ∀ x I w, U.entry m (fun j => x + I j) w = U.entry m I w

/-- The folded trajectory tensors, bounded uniformly in the torus. -/
theorem fold_input {H B : ℝ} (hH : 0 < H) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (T : DriftSeries d Lattice), IsDriftJetLocal H T →
      driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
      ∀ (R : ℕ) [NeZero R] (u : ℝ), |u| ≤ 1 → ∀ ρ ≤ H / 2,
        TensorInput ρ C ((T.eval u).fold (Periods.square R R)) := by
  let S (n : ℕ) : ℝ := ∑' z : Lattice, Real.exp (-(H / (2 * (n + 1))) * euclNorm z)
  have hS (n : ℕ) : 0 ≤ S n := tsum_nonneg fun _ => (Real.exp_pos _).le
  let C := 2 * B * S 3 ^ 3 + B * S 5 ^ 5 + 1
  have hF : 0 ≤ 2 * B * S 3 ^ 3 := by have := hS 3; positivity
  have hG : 0 ≤ B * S 5 ^ 5 := by have := hS 5; positivity
  refine ⟨C, by positivity, fun d T hT hN R _ u hu ρ hρ m hm => ?_⟩
  obtain ⟨hTF, hTG, hnF, hnG⟩ := DriftMapFold.eval_local_tensor_bounds_signed T hB hu hT hN
  let P := Periods.square R R
  have key (n : ℕ) (V : DriftTensor d Lattice (n + 1)) (hV : IsDriftTensor H V) (BV : ℝ)
      (hBV : 0 ≤ BV)
      (hn : driftTensorNorm (fun x y => euclNorm (y - x)) H V ≤ ENNReal.ofReal BV)
      (hle : BV * S n ^ n ≤ C) :
      driftTensorNorm P.dist ρ (driftFoldTensor P V) ≤ ENNReal.ofReal C ∧
      (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Amb d) ℝ,
        ∀ w, driftFoldTensor P V I w = A w) ∧
      ∀ x I w, driftFoldTensor P V (fun j => x + I j) w = driftFoldTensor P V I w := by
    refine ⟨?_, DriftMapFold.periodized_tensor_multilinear P hH V hV, fun x I w =>
      DriftPlaneMap.fold_tensor_translate P hV.2.2 x I w⟩
    refine (DriftMapOneStepBounds.tensorNorm_rate_mono P.dist (Tools.dist_nonneg P)
      n.succ_pos hρ _).trans ?_
    exact (DriftMapOneStepBounds.foldNorm_le P hH hBV hn).trans (ENNReal.ofReal_le_ofReal hle)
  rcases hm with rfl | rfl
  · exact key 3 _ hTF (2 * B) (by positivity) hnF (by simp only [C]; linarith)
  · exact key 5 _ hTG B hB hnG (by simp only [C]; linarith)

/-- A tensor at graph-distance norm at most `e` has Euclidean-distance norm at most `e` at any
rate not larger. -/
theorem norm_dist_le_siteDist {d m R : ℕ} [NeZero R] (hm : 0 < m) {ρ h : ℝ} (hρ : 0 ≤ ρ)
    (hρh : ρ ≤ h) (T : DriftTensor d (Site R R) m) :
    driftTensorNorm (Periods.square R R).dist ρ T ≤
      driftTensorNorm (fun x y => (siteDist x y : ℝ)) h T := by
  refine (DriftMapOneStepBounds.tensorNorm_rate_mono _ (Tools.dist_nonneg _) hm hρh T).trans ?_
  refine iSup_mono fun I => iSup_mono fun w => iSup_mono fun _ => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine mul_le_mul_of_nonneg_left (ciSup_le fun a => ciSup_le fun b => ?_) (hρ.trans hρh)
  exact (square_dist_le_siteDist _ _).trans
    (le_iSup_pair (fun x y => (siteDist x y : ℝ)) I a b)

/-- Tensors within one of admissible tensors are admissible with the bound raised by one. -/
theorem near_input {d R : ℕ} [NeZero R] {ρ h₁ C e₄ e₆ : ℝ} (hρ : 0 ≤ ρ) (hρh : ρ ≤ h₁)
    (hC : 0 ≤ C) {U V : DriftTensors d (Site R R)} (hV : TensorInput ρ C V)
    (hm : ∀ m, m = 4 ∨ m = 6 →
      (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, U.entry m I w = A w) ∧
      ∀ x I w, U.entry m (fun j => x + I j) w = U.entry m I w)
    (he₄ : e₄ ≤ 1) (he₆ : e₆ ≤ 1)
    (hn : ∀ m : ℕ, m = 4 ∨ m = 6 →
      driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (U.entry m - V.entry m) ≤
        ENNReal.ofReal (if m = 4 then e₄ else e₆)) :
    TensorInput ρ (C + 1) U := by
  intro m hm'
  refine ⟨?_, hm m hm'⟩
  have h0 : 0 < m := by omega
  have hd : driftTensorNorm (Periods.square R R).dist ρ (U.entry m - V.entry m) ≤
      ENNReal.ofReal 1 :=
    (norm_dist_le_siteDist h0 hρ hρh _).trans ((hn m hm').trans
      (ENNReal.ofReal_le_ofReal (by split_ifs <;> assumption)))
  have h1 := DriftMapOneStepBounds.tensorNorm_add_le (Periods.square R R).dist ρ (V.entry m)
    (U.entry m - V.entry m)
  rw [add_sub_cancel] at h1
  rw [ENNReal.ofReal_add hC zero_le_one]
  exact h1.trans (add_le_add (hV m hm').1 hd)

/-- The incoming pole tensors are multilinear and translation invariant. -/
theorem pole_tensor_properties {d R : ℕ} [NeZero R] {τ : ℝ} (hτ : 0 < τ)
    {U : Config (Site R R) (d + 1) → ℝ} (hU : ∀ a, ∀ q ∈ chart τ, U (fun x => q (x + a)) = U q)
    (K : Matrix (Site R R) (Site R R) ℝ) :
    ∀ m, m = 4 ∨ m = 6 →
      (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, (⟨K, poleJet U, poleJet U⟩ : DriftTensors d (Site R R)).entry m I w = A w) ∧
      ∀ x I w, (⟨K, poleJet U, poleJet U⟩ : DriftTensors d (Site R R)).entry m
        (fun j => x + I j) w =
          (⟨K, poleJet U, poleJet U⟩ : DriftTensors d (Site R R)).entry m I w := by
  intro m hm
  rcases hm with rfl | rfl <;>
    exact ⟨fun I => DriftJetDefects.derivative_multilinear _ I,
      fun x I w => poleJet_translate hτ hU x I w⟩

end SigmaModel.ReferenceRatioEstimate
