module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Rotation and site relabelling of the finite chart in `DriftPlaneMap` (L2248–2258). -/

public section

namespace SigmaModel.DriftPlaneMap

private noncomputable def chartRotation {d : ℕ} (R : Amb d ≃ₗᵢ[ℝ] Amb d) :
    Amb (d + 1) →ₗᵢ[ℝ] Amb (d + 1) where
  toFun u := WithLp.toLp 2 (Fin.cons (u 0) fun i => R (WithLp.toLp 2 (fun j => u j.succ)) i)
  map_add' u v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (R ((WithLp.toLp 2 fun k => u k.succ) +
        (WithLp.toLp 2 fun k => v k.succ))) j = _
      rw [map_add]
      rfl
  map_smul' c u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (R (c • (WithLp.toLp 2 fun k => u k.succ))) j = _
      rw [map_smul]
      rfl
  norm_map' u := by
    have h (x : Amb d) :
        ‖(WithLp.toLp 2 (Fin.cons (u 0) fun i => x i) : Amb (d + 1))‖ ^ 2 =
          (u 0) ^ 2 + ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_succ]
      rfl
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(WithLp.toLp 2 (Fin.cons (u 0) fun i =>
      R (WithLp.toLp 2 (fun j => u j.succ)) i) : Amb (d + 1))‖ ^ 2 = ‖u‖ ^ 2
    rw [h, R.norm_map, ← h]
    congr 2
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem discrepancy_relabel_rotate {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (eX : Equiv.Perm X) (eY : Equiv.Perm Y) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (hQ : ∀ y x, Q (eY y) (eX x) = Q y x) (u : X → Amb d) (v : Y → Amb d) :
    driftChartDiscrepancy Q (fun x => R (u (eX x))) (fun y => R (v (eY y))) =
      driftChartDiscrepancy Q u v := by
  have hchart (a : Amb d) : driftChart (R a) = chartRotation R (driftChart a) := by
    ext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change Real.sqrt (1 - ‖R a‖ ^ 2) = Real.sqrt (1 - ‖a‖ ^ 2)
    rw [R.norm_map]
  have hmean (y : Y) :
      (∑ x, Q y x • driftChart (R (u (eX x)))) =
        chartRotation R (∑ x, Q (eY y) x • driftChart (u x)) := by
    rw [map_sum]
    apply Fintype.sum_equiv eX
    intro x
    rw [hQ, map_smul, hchart]
  unfold driftChartDiscrepancy
  congr 1
  apply Fintype.sum_equiv eY
  intro y
  dsimp only
  rw [hmean, hchart, (chartRotation R).norm_map, ← map_smul, ← map_sub,
    (chartRotation R).norm_map]

theorem action_terms_relabel_rotate {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (eX : Equiv.Perm X) (eY : Equiv.Perm Y) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (hQ : ∀ y x, Q (eY y) (eX x) = Q y x)
    (hF : ∀ I w, T.F I (fun a => R (w a)) = T.F (fun a => eX (I a)) w)
    (hG : ∀ I w, T.G I (fun a => R (w a)) = T.G (fun a => eX (I a)) w)
    (u : X → Amb d) (v : Y → Amb d) :
    driftActionTerms Q T (fun x => R (u (eX x))) (fun y => R (v (eY y))) =
      driftActionTerms Q T u v := by
  have hdiag {m : ℕ} (J : DriftTensor d X m)
      (hJ : ∀ I w, J I (fun a => R (w a)) = J (fun a => eX (I a)) w) :
      J.diag (fun x => R (u (eX x))) = J.diag u := by
    unfold DriftTensor.diag
    apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin m => eX)
    intro I
    exact hJ I (fun a => u (eX (I a)))
  have hchart (m : ℕ) :
      driftChartTerm m Q (fun x => R (u (eX x))) (fun y => R (v (eY y))) =
        driftChartTerm m Q u v := by
    have he : (fun r : ℝ => driftChartDiscrepancy Q
        (r • (fun x => R (u (eX x)))) (r • (fun y => R (v (eY y))))) =
          fun r : ℝ => driftChartDiscrepancy Q (r • u) (r • v) := by
      funext r
      have hu : (r • (fun x => R (u (eX x)))) = fun x => R ((r • u) (eX x)) :=
        funext fun x => (R.map_smul r (u (eX x))).symm
      have hv : (r • (fun y => R (v (eY y)))) = fun y => R ((r • v) (eY y)) :=
        funext fun y => (R.map_smul r (v (eY y))).symm
      rw [hu, hv]
      exact discrepancy_relabel_rotate Q eX eY R hQ (r • u) (r • v)
    unfold driftChartTerm
    rw [he]
  have hpow (n : ℕ) : (∑ x, ‖R (u (eX x))‖ ^ n) = ∑ x, ‖u x‖ ^ n := by
    apply Fintype.sum_equiv eX
    intro x
    rw [R.norm_map]
  simp only [driftActionTerms, hdiag T.F hF, hdiag T.G hG, hchart, hpow]

end SigmaModel.DriftPlaneMap


