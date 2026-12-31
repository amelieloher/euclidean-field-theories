module

public import SigmaModel.Proofs.Loc.Near.FrozenMasks
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.Linarith

/-! The folded edge root in `LocDerivativeNear` (L2890 and L3008). -/

public section

namespace SigmaModel.LocNear

open ContinuousLinearMap

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

@[expose] noncomputable def chordMap (e : EdgeOf G) : (G → Amb n) →L[ℝ] Amb n :=
  (proj (T.tip e) : (G → Amb n) →L[ℝ] Amb n) - proj e.1

theorem norm_chordMap (e : EdgeOf G) : ‖chordMap (n := n) T e‖ ≤ 2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro p
  exact (norm_sub_le _ _).trans (by
    change ‖p (T.tip e)‖ + ‖p e.1‖ ≤ 2 * ‖p‖
    have h₁ := norm_le_pi_norm p (T.tip e)
    have h₂ := norm_le_pi_norm p e.1
    linarith)

private theorem plane_add (x y : Site 0 0) :
    toLattice (x + y) = toLattice x + toLattice y := by
  funext j
  fin_cases j <;> rfl

omit [Fintype G] in
private theorem plane_lift (x : G) : toLattice (toPlane (T.lift x)) = T.lift x := by
  funext j
  fin_cases j <;> rfl

noncomputable def rootMap (S : StepGeometry) (i : ℕ) (e : EdgeOf G) :
    (G → Amb n) →L[ℝ] Amb n :=
  ∑' y : Site 0 0, ∑ ν : Fin 2, S.edge i y e.2 ν •
    chordMap T (e.1 + T.proj (toLattice y), ν)

private theorem row_summable {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry}
    (hS : S.IsValid φ L C) (i : ℕ) (μ : Fin 2) :
    Summable (fun y : Site 0 0 => ∑ ν, |S.edge i y μ ν|) ∧
      (∑' y : Site 0 0, ∑ ν, |S.edge i y μ ν|) ≤ C := by
  have hrow (A : Finset (Site 0 0)) : (∑ y ∈ A, ∑ ν, |S.edge i y μ ν|) ≤ C := by
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ν _ => ?_).trans (hS.bound i μ A)
    apply le_mul_of_one_le_right (abs_nonneg _)
    exact Real.one_le_exp (by have := hS.pos.2.2; positivity)
  have hs := summable_of_sum_le (fun y => Finset.sum_nonneg fun ν _ => abs_nonneg _) hrow
  exact ⟨hs, hs.tsum_le_of_sum_le hrow⟩

private theorem summable_rootMap {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry}
    (hS : S.IsValid φ L C) (i : ℕ) (e : EdgeOf G) :
    Summable (fun y : Site 0 0 => ‖∑ ν, S.edge i y e.2 ν •
      chordMap (n := n) T (e.1 + T.proj (toLattice y), ν)‖) := by
  refine ((row_summable hS i e.2).1.mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro y
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_chordMap _ _) (abs_nonneg _)

theorem rootMap_apply {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry}
    (hS : S.IsValid φ L C) (i : ℕ) (e : EdgeOf G) (q : Config G n) :
    rootMap T S i e (Bg.ambientConfig q) =
      S.apply i (bondDiff (T.extend q)) (T.liftBond e) := by
  have h := (summable_rootMap (n := n) T hS i e).of_norm
  unfold rootMap StepGeometry.apply
  change (apply ℝ (Amb n) (Bg.ambientConfig q)) (∑' y, _) = _
  rw [(apply ℝ (Amb n) (Bg.ambientConfig q)).map_tsum h]
  refine tsum_congr fun y => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp [chordMap, plane_chord, Periods.liftBond, plane_add, plane_lift, T.proj_lift,
    Bg.ambientConfig, Periods.diff]

theorem rootMap_norm {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry}
    (hS : S.IsValid φ L C) (i : ℕ) (e : EdgeOf G) : ‖rootMap (n := n) T S i e‖ ≤ 2 * C := by
  have hs := summable_rootMap (n := n) T hS i e
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc
    _ ≤ ∑' y : Site 0 0, (∑ ν, |S.edge i y e.2 ν|) * 2 := by
      refine hs.tsum_le_tsum (fun y => (norm_sum_le _ _).trans ?_)
        ((row_summable hS i e.2).1.mul_right 2)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_chordMap _ _) (abs_nonneg _)
    _ ≤ _ := by
      rw [tsum_mul_right, mul_comm 2 C]
      exact mul_le_mul_of_nonneg_right (row_summable hS i e.2).2 (by norm_num)

omit [Fintype G] in
private theorem shift_endpoint_dist (o : G) (y : Site 0 0) (ν : Fin 2) :
    T.graphDist o (o + T.proj (toLattice y)) ≤ siteDist y 0 ∧
    T.graphDist o (T.tip (o + T.proj (toLattice y), ν)) ≤ siteDist y 0 + 1 := by
  have hstep : stepNorm (toLattice y) = siteDist y 0 := by
    obtain ⟨y₀, y₁⟩ := y
    simp [siteDist, stepNorm, toLattice, coordInt]
  have h₁ : T.graphDist o (o + T.proj (toLattice y)) ≤ siteDist y 0 := by
    rw [← hstep]
    exact ObsLoads.graphDist_le T (by simp)
  refine ⟨h₁, (ObsLoads.graphDist_triangle T _ (o + T.proj (toLattice y)) _).trans ?_⟩
  have h₂ : T.graphDist (o + T.proj (toLattice y))
      (T.tip (o + T.proj (toLattice y), ν)) ≤ 1 := by
    rw [← ObsLoads.stepNorm_unit ν]
    exact ObsLoads.graphDist_le T (by simp [Periods.tip, Periods.step])
  exact Nat.add_le_add h₁ h₂

theorem rootMap_tail {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry}
    (hS : S.IsValid φ L C) (i : ℕ) (e : EdgeOf G) (v : G → Amb n) (d : ℝ)
    (h : ∀ x, v x ≠ 0 → d ≤ (T.graphDist e.1 x : ℝ)) :
    ‖rootMap T S i e v‖ ≤ 2 * C * Real.exp (-(2 / S.rStar) * (d - 1)) * ‖v‖ := by
  let z := fun (y : Site 0 0) (ν : Fin 2) =>
    |S.edge i y e.2 ν| * Real.exp (2 / S.rStar * siteDist y 0)
  let D := 2 * Real.exp (-(2 / S.rStar) * (d - 1)) * ‖v‖
  have hd : 0 ≤ D := by positivity
  have hz : Summable fun y => ∑ ν, z y ν :=
    summable_of_sum_le (fun y => Finset.sum_nonneg fun ν _ => by positivity) (hS.bound i e.2)
  let F := fun y : Site 0 0 => ∑ ν, S.edge i y e.2 ν • chordMap T
    (e.1 + T.proj (toLattice y), ν) v
  have hF (y : Site 0 0) : ‖F y‖ ≤ (∑ ν, z y ν) * D := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ν _ => ?_
    by_cases hy : d - 1 ≤ (siteDist y 0 : ℝ)
    · rw [norm_smul, Real.norm_eq_abs]
      have hdist : 0 ≤ (2 / S.rStar) * ((siteDist y 0 : ℝ) - (d - 1)) :=
        mul_nonneg (div_nonneg (by norm_num) hS.pos.2.2.le) (sub_nonneg.mpr hy)
      calc
        _ ≤ |S.edge i y e.2 ν| * (2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((chordMap T _).le_opNorm v |>.trans
            (mul_le_mul_of_nonneg_right (norm_chordMap T _) (norm_nonneg _))) (abs_nonneg _)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp hdist)
            (show 0 ≤ |S.edge i y e.2 ν| * (2 * ‖v‖) by positivity)
          dsimp only [z, D]
          rw [mul_sub, Real.exp_sub] at hh
          rw [neg_mul, Real.exp_neg]
          convert hh using 1 <;> ring
    · obtain ⟨h₁, h₂⟩ := shift_endpoint_dist T e.1 y ν
      have hv₁ : v (e.1 + T.proj (toLattice y)) = 0 := by
        by_contra hn
        linarith [h _ hn, (show (T.graphDist e.1 (e.1 + T.proj (toLattice y)) : ℝ) ≤
          siteDist y 0 by exact_mod_cast h₁)]
      have hv₂ : v (T.tip (e.1 + T.proj (toLattice y), ν)) = 0 := by
        by_contra hn
        linarith [h _ hn, (show (T.graphDist e.1 (T.tip (e.1 + T.proj (toLattice y), ν)) : ℝ) ≤
          siteDist y 0 + 1 by exact_mod_cast h₂)]
      rw [show chordMap T (e.1 + T.proj (toLattice y), ν) v = 0 by
        simp [chordMap, hv₁, hv₂], smul_zero, norm_zero]
      exact mul_nonneg (by positivity) hd
  have hnorm := (hz.mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) hF
  have he : rootMap T S i e v = ∑' y, F y := by
    unfold rootMap
    change (apply ℝ (Amb n) v) (∑' y, _) = _
    rw [(apply ℝ (Amb n) v).map_tsum (summable_rootMap T hS i e).of_norm]
    simp [F]
  rw [he]
  calc
    _ ≤ ∑' y, ‖F y‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' y, (∑ ν, z y ν) * D := hnorm.tsum_le_tsum hF (hz.mul_right D)
    _ = (∑' y, ∑ ν, z y ν) * D := tsum_mul_right
    _ ≤ C * D := mul_le_mul_of_nonneg_right (hz.tsum_le_of_sum_le (hS.bound i e.2)) hd
    _ = _ := by dsimp [D]; ring

end SigmaModel.LocNear
