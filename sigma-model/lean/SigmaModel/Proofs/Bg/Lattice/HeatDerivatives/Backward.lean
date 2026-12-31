module

public import SigmaModel.Proofs.Bg.Lattice.HeatDerivatives.Time

/-!
# `PlaneHeatBackward`

The profile at L501–L502 has separate stops at `t` and zero. Away from both stops
its derivative is the backward Laplacian in L7902 and L8186.
-/

public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology

namespace SigmaModel.Bg
namespace HeatDerivatives

private noncomputable def stopped (a : ℝ) (f : Amb 2 → ℝ) (u : ℝ) : Amb 2 → ℝ :=
  if u ≤ a then planeHeat (a - u) f else 0

private theorem stopped_heat_derivative {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f) {B : ℝ}
    (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) {a u : ℝ} (hu : u ≠ a) :
    ContDiff ℝ 2 (stopped a f u) ∧ ∀ x,
      HasDerivAt (fun v => stopped a f v x) (-laplacianWithin (stopped a f u) univ x) u := by
  rcases hu.lt_or_gt with h | h
  · have ht : 0 < a - u := sub_pos.mpr h
    have hEq : stopped a f u = planeHeat (a - u) f := by simp [stopped, h.le]
    rw [hEq]
    refine ⟨(planeHeat_contDiff_and_iteratedFDeriv hf hB ht.le).1.of_le (by decide), ?_⟩
    intro x
    have hd := (hasDerivWithinAt_planeHeat hf hB ht.le x).hasDerivAt (Ici_mem_nhds ht)
    have hc := hd.comp u ((hasDerivAt_id u).const_sub a)
    have hc' : HasDerivAt (fun v => planeHeat (a - v) f x)
        (-laplacianWithin (planeHeat (a - u) f) univ x) u := by
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    refine hc'.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with v hv
    simp [stopped, le_of_lt hv]
  · have hEq : stopped a f u = 0 := by simp [stopped, not_le.mpr h]
    rw [hEq, laplacianWithin_univ]
    have hLap : Laplacian.laplacian (0 : Amb 2 → ℝ) = 0 := laplacian_const
    rw [hLap]
    refine ⟨contDiff_const, fun x => ?_⟩
    simpa only [Pi.zero_apply, neg_zero] using
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds h] with v hv
        simp [stopped, not_le.mpr hv])

private theorem limitKernel_eq_stopped (h f : Amb 2 → ℝ) (t u : ℝ) :
    (fun y => limitKernel h t f (u, y)) =
      stopped t f u - (∫ y, f y) • stopped 0 h u := by
  funext y
  by_cases ht : u ≤ t <;> by_cases hu : u ≤ 0 <;>
    simp [limitKernel, stopped, ht, hu, smul_eq_mul]

end HeatDerivatives

open HeatDerivatives in
theorem PlaneHeatBackward.proof : PlaneHeatBackward.Stmt := by
  intro f h hf hh B _ hB t u _ hut hu0 x
  have hF := stopped_heat_derivative hf (unweighted_derivative_bound
    (fun j hj y => (hB j hj y).1)) hut
  have hH := stopped_heat_derivative hh (unweighted_derivative_bound
    (fun j hj y => (hB j hj y).2)) hu0
  let m := ∫ y, f y
  have hd := (hF.2 x).sub ((hH.2 x).const_mul m)
  convert hd using 1
  · funext v
    exact congrFun (limitKernel_eq_stopped h f t v) x
  · simp only [limitKernel_eq_stopped, laplacianWithin_univ]
    have hH' : ContDiffAt ℝ 2 (stopped 0 h u) x := hH.1.contDiffAt
    have hH'' : ContDiffAt ℝ 2 (m • stopped 0 h u) x := hH'.const_smul m
    change -Laplacian.laplacian (stopped t f u - m • stopped 0 h u) x = _
    rw [hF.1.contDiffAt.laplacian_sub hH'', laplacian_smul m hH']
    simp only [smul_eq_mul]
    ring

end SigmaModel.Bg
