module

public import SigmaModel.Proofs.Drift.MapRegularity.DerivativeCauchy
public import SigmaModel.Proofs.Drift.MapRegularity.FiberLimit
public import SigmaModel.Proofs.Drift.MapRegularity.LineBound
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# Passing line bounds to the plane, L2343–2348.

A fourth derivative bound justifies the limit of all derivatives
through order three. The fixed outer diameter eventually agrees
with the plane diameter, preserving the same exponential weight.
Adapted from sigma-model, `SigmaModel/Proofs/Drift/MapRegularity/PlaneLineTransfer.lean`.

-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

theorem plane_time_entry_transfer {m : ℕ} [NeZero m]
    (N : ℕ → ℕ) [∀ s, NeZero (N s)] (hN : Tendsto N atTop atTop)
    (I : Fin m → Lattice) {r a M δ : ℝ} (_hr : 0 < r) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hs : ∀ q u, u ∈ Ioo (-r) r → ContDiffAt ℝ 4 (F q) u)
    (hb : ∀ q j, j ≤ 4 → ∀ u ∈ Ioo (-r) r,
      let P := Periods.square (N q) (N q)
      Real.exp (a * ⨆ i : Fin m, ⨆ l : Fin m, P.dist (P.proj (I i)) (P.proj (I l))) *
        |iteratedDeriv j (F q) u| ≤ M * δ^j)
    (hl : ∀ u ∈ Ioo (-r) r, Tendsto (fun q => F q u) atTop (𝓝 (G u))) :
    ContDiffOn ℝ 3 G (Ioo (-r) r) ∧
      ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
        Real.exp (a * ⨆ i : Fin m, ⨆ l : Fin m, euclNorm (I l - I i)) *
          |iteratedDeriv j G u| ≤ M * δ^j := by
  classical
  let S := Ioo (-r) r
  have hder (q j : ℕ) (hj : j ≤ 3) (u : ℝ) (hu : u ∈ S) :
      HasDerivAt (iteratedDeriv j (F q)) (iteratedDeriv (j+1) (F q) u) u := by
    rw [iteratedDeriv_succ]
    have hd := (hs q u hu).differentiableAt_iteratedFDeriv (m := j)
      (by exact_mod_cast (show j < 4 by omega))
    have H : DifferentiableAt ℝ (iteratedDeriv j (F q)) u := by
      have he : iteratedDeriv j (F q) =
          fun v => iteratedFDeriv ℝ j (F q) v (fun _ => 1) :=
        funext fun v => iteratedDeriv_eq_iteratedFDeriv
      rw [he]
      exact hd.continuousMultilinear_apply_const (fun _ => 1)
    exact H.hasDerivAt
  have hbound (q j : ℕ) (hj : j ≤ 3) (u : ℝ) (hu : u ∈ S) :
      |iteratedDeriv (j+1) (F q) u| ≤ M * δ^(j+1) := by
    let P := Periods.square (N q) (N q)
    obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
    have hD : 0 ≤ ⨆ i : Fin m, ⨆ l : Fin m, P.dist (P.proj (I i)) (P.proj (I l)) :=
      ((hmetric _ P).nonneg (P.proj (I 0)) (P.proj (I 0))).trans
        ((Finite.le_ciSup (fun l : Fin m => P.dist (P.proj (I 0)) (P.proj (I l))) 0).trans
          (Finite.le_ciSup (fun i : Fin m => ⨆ l : Fin m,
            P.dist (P.proj (I i)) (P.proj (I l))) 0))
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha hD))).trans (hb q (j+1) (by omega) u hu)
  obtain ⟨hCD,hjet⟩ := jets_of_value_limits isOpen_Ioo (convex_Ioo _ _) F G 3
    (fun j => M*δ^(j+1)) (fun j => mul_nonneg hM (pow_nonneg hδ _)) hder hbound hl
  refine ⟨hCD, fun j hj u hu => ?_⟩
  have hu' : u ∈ S := hu
  have he : ∀ᶠ q in atTop, ∀ i l : Fin m, (Periods.square (N q) (N q)).dist
      ((Periods.square (N q) (N q)).proj (I i)) ((Periods.square (N q) (N q)).proj (I l)) =
      euclNorm (I l-I i) := eventually_all.mpr fun i =>
        eventually_all.mpr fun l => eventually_dist_square N hN (I i) (I l)
  have h := ((hjet j hj u hu').abs.const_mul
    (Real.exp (a * ⨆ i : Fin m, ⨆ l : Fin m, euclNorm (I l-I i))))
  apply le_of_tendsto h
  filter_upwards [he] with q hq
  have H := hb q j (by omega) u hu'
  simpa only [hq] using H

end SigmaModel.DriftMapFold


