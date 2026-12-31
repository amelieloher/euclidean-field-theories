module

public import SigmaModel.Proofs.Drift.MapMatching.ChartQuadratic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SigmaModel.Proofs.Drift.FiniteJoint.Ray
import SigmaModel.Proofs.Drift.FiniteJoint.Chart

/-!
# Quadratic coefficient of the chart energy, L2182–L2192

The ray tests give the Hessians of the local kinetic and compensated
polynomial families.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapMatching

open DriftFinite DriftFiniteJoint

theorem scaledChord_zero {d : ℕ} (u v : Amb d) :
    scaledChord u v 0 = inner ℝ u v - ‖u‖^2/2 - ‖v‖^2/2 := by
  norm_num [scaledChord, height, clipped]

theorem kinetic_vertex_ray_two {d : ℕ} (u : Fin 2 → Amb d) :
    iteratedDeriv 2 (fun t : ℝ => kineticVertex (t • u)) 0 =
      scaledChord (u 0) (u 1) 0 := by
  have he : (fun t : ℝ => kineticVertex (t • u)) =ᶠ[𝓝 0]
      fun t => 1/2 + (t^2 * scaledChord (u 0) (u 1) (t^2))/2 := by
    filter_upwards [vertexGram_radial (u 0) (u 1)] with t ht
    simp only [kineticVertex, Pi.smul_apply]
    rw [ht]
    ring
  rw [he.iteratedDeriv_eq 2]
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (scaledChord (u 0) (u 1)) :=
    scaledChord_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun s : ℝ => ((u 0,u 1),s)) by fun_prop)
  have h := radial_jet _ hs 0
  norm_num [driftFiniteCoeff] at h
  have hdiff : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => t^2 * scaledChord (u 0) (u 1) (t^2)/2) 0 :=
    ((contDiffAt_id.pow 2).mul (hs.contDiffAt.of_le (by simp) |>.comp 0
      (contDiffAt_id.pow 2))).div_const _
  rw [iteratedDeriv_fun_add contDiffAt_const hdiff, iteratedDeriv_const, ite_eq_right (by decide),
    zero_add, iteratedDeriv_div_const]
  exact h

theorem poly_vertex_ray_high {d k : ℕ} (hk : 2 ≤ k) (u : PolySlots k → Amb d) :
    iteratedDeriv 2 (fun t : ℝ => polyVertex (t • u)) 0 = 0 := by
  let f (s : ℝ) := ∏ i : Fin k, tangentQuadraticPath (u none)
    (u (some (i,false))) (u (some (i,true))) s
  have he : (fun t : ℝ => polyVertex (t • u)) =ᶠ[𝓝 0] (fun t => t^(2*k) * f (t^2)) := by
    filter_upwards [(Filter.eventually_all.mpr fun i : Fin k =>
      vertexTang_radial (u none) (u (some (i,false))) (u (some (i,true))))] with t ht
    simp only [polyVertex, Pi.smul_apply, ht, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, f]
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    contDiff_prod fun _ _ => tangentQuadraticPath_smooth _ _ _
  have hpow : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => t^(2*k)) 0 := contDiffAt_id.pow _
  have hcomp : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => f (t^2)) 0 :=
    (hf.contDiffAt.of_le (by simp)).comp 0 (contDiffAt_id.pow 2)
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_fun_mul hpow hcomp]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < 2*k := by simp at hi; omega
  rw [iteratedDeriv_pow]
  have hp : 2*k-i ≠ 0 := by omega
  simp [zero_pow hp]

theorem poly_vertex_ray_one {d : ℕ} (u : PolySlots 1 → Amb d) :
    iteratedDeriv 2 (fun t : ℝ => polyVertex (t • u)) 0 =
      2 * inner ℝ (u (some (0,false))-u none) (u (some (0,true))-u none) := by
  simpa only [polyVertex, Fin.prod_univ_one, Pi.smul_apply] using
    tangent_vertex_ray_two (u none) (u (some (0,false))) (u (some (0,true)))

/-- Derivatives of the four unit tangent squares in the compensation. -/
theorem compensating_vertex_ray_two {d : ℕ} (u : PolySlots 2 → Amb d) :
    iteratedDeriv 2 (fun t : ℝ => compensatingVertex (t • u)) 0 =
      (∑ i : Fin 2, ‖u (some (i,false))-u none‖^2 +
        ∑ i : Fin 2, ‖u (some (i,true))-u none‖^2)/2 := by
  let f (b : Bool) (i : Fin 2) (t : ℝ) :=
    vertexTang (t • u none) (t • u (some (i,b))) (t • u (some (i,b)))
  have hf (b : Bool) (i : Fin 2) : ContDiffAt ℝ (2 : ℕ) (f b i) 0 := by
    let L : ℝ →L[ℝ] (PolySlots 2 → Amb d) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight u
    let G (z : PolySlots 2 → Amb d) :=
      vertexTang (z none) (z (some (i,b))) (z (some (i,b)))
    have hG : ContDiff ℝ (2 : ℕ) G := vertexTang_smooth none (some (i,b)) (some (i,b))
    have h := hG.comp L.contDiff
    change ContDiffAt ℝ (2 : ℕ) (G ∘ L) 0
    exact h.contDiffAt
  have hd (b : Bool) (i : Fin 2) :
      iteratedDeriv 2 (f b i) 0 = 2 * ‖u (some (i,b))-u none‖^2 := by
    exact (tangent_vertex_ray_two _ _ _).trans (by rw [real_inner_self_eq_norm_sq])
  unfold compensatingVertex
  change iteratedDeriv 2 (fun t => ((∑ i, f false i t)+(∑ i, f true i t))/4) 0 = _
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_add
    (ContDiffAt.sum fun i _ => hf false i) (ContDiffAt.sum fun i _ => hf true i),
    iteratedDeriv_fun_sum (fun i _ => hf false i),
    iteratedDeriv_fun_sum (fun i _ => hf true i)]
  simp only [hd, ← Finset.mul_sum]
  ring

end SigmaModel.DriftMapMatching
