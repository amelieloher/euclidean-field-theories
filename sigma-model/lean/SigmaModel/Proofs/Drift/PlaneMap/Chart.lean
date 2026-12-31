module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SigmaModel.Proofs.Obs.Jets.JetCalculus

/-! For `DriftPlaneMap`, the observation discrepancy has smooth jets at alignment (L2252–2256). -/

public section

namespace SigmaModel.DriftPlaneMap

private theorem chart_smooth {d : ℕ} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (driftChart (d := d)) 0 := by
  refine contDiffAt_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiffAt ℝ n (fun u : Amb d => Real.sqrt (1 - ‖u‖ ^ 2)) 0
    have hid : ContDiffAt ℝ n (fun u : Amb d => u) 0 := contDiffAt_id
    have h : ContDiffAt ℝ n (fun u : Amb d => 1 - inner ℝ u u) 0 :=
      contDiffAt_const.sub (hid.inner ℝ hid)
    have h₀ : 1 - inner ℝ (0 : Amb d) 0 ≠ 0 := by simp
    simpa only [Function.comp_def, real_inner_self_eq_norm_sq] using
      (Real.contDiffAt_sqrt h₀).comp 0 h
  · exact (EuclideanSpace.proj j : Amb d →L[ℝ] ℝ).contDiff.contDiffAt

theorem discrepancy_smooth {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {n : WithTop ℕ∞} (Q : Matrix Y X ℝ) (hQ : ∀ y, (∑ x, Q y x) ≠ 0) :
    ContDiffAt ℝ n (fun z : (X → Amb d) × (Y → Amb d) =>
      driftChartDiscrepancy Q z.1 z.2) 0 := by
  let Z := (X → Amb d) × (Y → Amb d)
  let A (y : Y) (z : Z) := ∑ x, Q y x • driftChart (z.1 x)
  have hx (x : X) : ContDiffAt ℝ n (fun z : Z => driftChart (z.1 x)) 0 := by
    let l : Z →L[ℝ] Amb d := (ContinuousLinearMap.proj x).comp
      (ContinuousLinearMap.fst ℝ (X → Amb d) (Y → Amb d))
    have hl : ContDiffAt ℝ n (driftChart (d := d)) (l 0) := by
      rw [map_zero]
      exact chart_smooth
    exact hl.comp (0 : Z) l.contDiff.contDiffAt
  have hy (y : Y) : ContDiffAt ℝ n (fun z : Z => driftChart (z.2 y)) 0 := by
    let l : Z →L[ℝ] Amb d := (ContinuousLinearMap.proj y).comp
      (ContinuousLinearMap.snd ℝ (X → Amb d) (Y → Amb d))
    have hl : ContDiffAt ℝ n (driftChart (d := d)) (l 0) := by
      rw [map_zero]
      exact chart_smooth
    exact hl.comp (0 : Z) l.contDiff.contDiffAt
  have ha (y : Y) : ContDiffAt ℝ n (A y) 0 := by
    exact ContDiffAt.sum fun x _ => (hx x).const_smul (Q y x)
  have hnz (y : Y) : A y 0 ≠ 0 := by
    intro h
    have hzero := congrArg (EuclideanSpace.proj (0 : Fin (d + 1))) h
    simp only [A, map_sum, map_zero, map_smul, smul_eq_mul] at hzero
    apply hQ y
    simpa [driftChart] using hzero
  have hn (y : Y) : ContDiffAt ℝ n (fun z : Z => ‖A y z‖) 0 := by
    have hnorm : ContDiffAt ℝ n (fun z : Z => ‖A y z‖ ^ 2) 0 := by
      simpa only [real_inner_self_eq_norm_sq] using (ha y).inner ℝ (ha y)
    have h₀ : ‖A y 0‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hnz y))
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.contDiffAt_sqrt h₀).comp 0 hnorm
  unfold driftChartDiscrepancy
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro y _
  let f (z : Z) := driftChart (z.2 y) - ‖A y z‖⁻¹ • A y z
  have hf : ContDiffAt ℝ n f 0 :=
    (hy y).sub (((hn y).inv (norm_ne_zero_iff.mpr (hnz y))).smul (ha y))
  simpa only [real_inner_self_eq_norm_sq] using hf.inner ℝ hf

theorem chart_term_diagonal {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (hQ : ∀ y, (∑ x, Q y x) ≠ 0) (m : ℕ)
    (u : X → Amb d) (v : Y → Amb d) :
    driftChartTerm m Q u v =
      iteratedFDeriv ℝ m (fun z : (X → Amb d) × (Y → Amb d) =>
        driftChartDiscrepancy Q z.1 z.2) 0 (fun _ => (u, v)) / (m.factorial : ℝ) := by
  let l := (ContinuousLinearMap.id ℝ ℝ).smulRight (u, v)
  have hl : l 0 = 0 := map_zero l
  let f (z : (X → Amb d) × (Y → Amb d)) := driftChartDiscrepancy Q z.1 z.2
  have hf : ContDiffAt ℝ m f (l 0) := by rw [hl]; exact discrepancy_smooth Q hQ
  unfold driftChartTerm
  change iteratedFDeriv ℝ m (f ∘ l) 0 (fun _ => 1) / _ = _
  rw [ObsJets.iterated_linear_precomp l hf, hl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [l, f]

end SigmaModel.DriftPlaneMap

