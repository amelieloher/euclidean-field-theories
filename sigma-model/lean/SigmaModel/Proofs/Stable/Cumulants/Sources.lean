module

public import SigmaModel.Statements.Stable.Comparison
public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments

/-!
# Spin sources for the directional and coordinate cumulant bounds

The signed coordinate source and transport of cumulant labels at L6514–L6517
and L6542–L6553.
-/

public section

open Finset MeasureTheory
open scoped BigOperators

namespace SigmaModel.RotorCumulantSources

noncomputable section

def phase {d : ℕ} (i : Fin (d + 1)) : ℂ := if i = 0 then Complex.I else 1

theorem norm_phase {d : ℕ} (i : Fin (d + 1)) : ‖phase i‖ = 1 := by
  by_cases h : i = 0 <;> simp [phase, h]

theorem phase_mul_self {d : ℕ} (i : Fin (d + 1)) :
    phase i * phase i = ((if i = 0 then -1 else 1 : ℝ) : ℂ) := by
  by_cases h : i = 0 <;> simp [phase, h, Complex.I_mul_I]

theorem continuous_coordinate {V : Type*} {n : ℕ} (x : V) (i : Fin n) :
    Continuous (fun q : Config V n => ((q x : Amb n) i : ℂ)) := by
  fun_prop

theorem norm_coordinate_le_one {V : Type*} {n : ℕ} (x : V) (i : Fin n)
    (q : Config V n) : ‖((q x : Amb n) i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (q x : Amb n) i).trans_eq
    (mem_sphere_zero_iff_norm.mp (q x).property)

theorem directionalSource_eq_sum {V : Type*} {d : ℕ} (A : Finset V)
    (v : V × Fin (d + 1) → ℝ) (q : Config V (d + 1)) :
    rotorDirectionalSource A v q =
      ∑ x ∈ A, ∑ i : Fin (d + 1), phase i * (v (x, i) : ℂ) * ((q x : Amb (d + 1)) i : ℂ) := by
  unfold rotorDirectionalSource
  refine sum_congr rfl fun x _ => ?_
  simp [Fin.sum_univ_succ, phase]

theorem continuous_directionalSource {V : Type*} {d : ℕ} (A : Finset V)
    (v : V × Fin (d + 1) → ℝ) : Continuous (rotorDirectionalSource A v) := by
  unfold rotorDirectionalSource
  fun_prop

theorem jointCumulant_reindex {Ω J K : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (μ : Measure Ω) (F : K → Ω → ℂ) (e : J ≃ K) :
    Bg.jointCumulant μ (fun j => F (e j)) = Bg.jointCumulant μ F := by
  have he : (univ : Finset J).map e.toEmbedding = univ := Finset.map_univ_equiv e
  let M (b : Finset K) := ∫ x, ∏ i ∈ b, F i x ∂μ
  have h := Bg.Cumulants.subsetCumulant_map e.toEmbedding M (univ : Finset J)
  rw [he] at h
  simpa only [Bg.Cumulants.subsetCumulant, Bg.jointCumulant, M, prod_map,
    Equiv.toEmbedding_apply] using h.symm

end

end SigmaModel.RotorCumulantSources
