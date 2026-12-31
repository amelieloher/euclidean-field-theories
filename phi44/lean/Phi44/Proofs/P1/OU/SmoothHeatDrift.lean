module

public import Phi44.Proofs.P1.OU.SlowHeatGenerator
public import Phi44.Proofs.P1.OU.SlowHeatRepresentatives
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Cancellation of the generator against backward heat transport

The scaled drift of the smooth response sum is the sum of the two L²
errors from Step 2. One estimates the generator and one replaces the
normalized responses in the derivative by spin waves.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed time, the drift after rescaling time has an L² bound given
by the generator error and the response error for the derivative test. -/
public theorem ou_smooth_heat_drift_le
    (μ : Measure (TorusField L)) (H : TorusField L → ℝ) (R : ℝ)
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) (d : TorusSite L → ℝ)
    (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (U V : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j))
    (hFern : ∀ j ∈ J, F j =ᵐ[μ] U j)
    (hGen : ∀ j ∈ J, generator H (F j) =ᵐ[μ] V j)
    (hU : ∀ j ∈ J, MemLp (U j) 2 μ) (hV : ∀ j ∈ J, MemLp (V j) 2 μ)
    (hWave : ∀ j ∈ J, MemLp (wave j) 2 μ)
    (k : ℕ) (s : ℝ) :
    let a := fun i => ouHeatPiece t K (d i) (fun j => c j i) k s
    let f := ouTorusHeatObservable J K t d c F k
    let A := fun z => ∑ j ∈ J, a j * (((R ^ 2 : ℝ) : ℂ) * V j z + (d j : ℂ) * wave j z)
    let B := fun z => (∑ j ∈ J, ((d j : ℂ) * a j) * U j z) -
      ∑ j ∈ J, ((d j : ℂ) * a j) * wave j z
    let D := fun z => deriv (fun u => f (u, z)) s +
      ((R ^ 2 : ℝ) : ℂ) * generator H (fun y => f (s, y)) z
    MemLp D 2 μ ∧ lpNorm D 2 μ ≤ lpNorm A 2 μ + lpNorm B 2 μ := by
  intro a f A B D
  have aeU : ∀ᵐ z ∂μ, ∀ j ∈ J, F j z = U j z := (eventually_all_finset J).mpr hFern
  have aeV : ∀ᵐ z ∂μ, ∀ j ∈ J, generator H (F j) z = V j z :=
    (eventually_all_finset J).mpr hGen
  have he : D =ᵐ[μ] A + B := by
    filter_upwards [aeU, aeV] with z hUz hVz
    unfold D
    rw [ou_torus_heat_observable_time_deriv, ou_torus_heat_generator_sum J K t d c F hF]
    change (∑ j ∈ J, (d j : ℂ) * a j * F j z) + ((R ^ 2 : ℝ) : ℂ) *
      (∑ j ∈ J, a j * generator H (F j) z) = A z + B z
    rw [Finset.mul_sum]
    simp only [A, B, mul_add, Finset.sum_add_distrib]
    have hUeq : (∑ j ∈ J, (d j : ℂ) * a j * F j z) =
        ∑ j ∈ J, (d j : ℂ) * a j * U j z :=
      Finset.sum_congr rfl fun j hj => by rw [hUz j hj]
    have hVeq : (∑ j ∈ J, ((R ^ 2 : ℝ) : ℂ) * (a j * generator H (F j) z)) =
        ∑ j ∈ J, ((R ^ 2 : ℝ) : ℂ) * (a j * V j z) :=
      Finset.sum_congr rfl fun j hj => by rw [hVz j hj]
    rw [hUeq, hVeq]
    have h₁ : ∑ j ∈ J, ((R ^ 2 : ℝ) : ℂ) * (a j * V j z) =
        ∑ j ∈ J, a j * (((R ^ 2 : ℝ) : ℂ) * V j z) :=
      Finset.sum_congr rfl fun j _ => by ring
    have h₂ : ∑ j ∈ J, a j * ((d j : ℂ) * wave j z) =
        ∑ j ∈ J, (d j : ℂ) * a j * wave j z :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h₁, h₂]
    abel
  have hA : MemLp A 2 μ := memLp_finsetSum _ fun j hj =>
    (((hV j hj).const_mul _).add ((hWave j hj).const_mul _)).const_mul _
  have hB : MemLp B 2 μ := (memLp_finsetSum _ fun j hj => (hU j hj).const_mul _).sub
    (memLp_finsetSum _ fun j hj => (hWave j hj).const_mul _)
  refine ⟨(hA.add hB).ae_eq he.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
  exact lpNorm_add_le hA (by norm_num)

end Phi44.Proofs
