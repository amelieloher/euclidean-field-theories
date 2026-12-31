module

public import Phi44.Proofs.S8a.Z4Totals.ClearedMass
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A common complex contour near the stiffness interval

Compactness of the real momentum box supplies a pole-free strip with a
positive width in both reference parameters at every allowed pair.
-/

open Filter MeasureTheory
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Totals

private theorem reduce_complex (q : Fin 4 → ℂ) :
    ∃ p ∈ momentumBox, ∃ v : Site,
      q = fun j => shiftedMomentum p (fun i => (q i).im) j + (v j : ℂ) * (2 * Real.pi) := by
  have hh : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  let p (j : Fin 4) := toIcoMod hh (-Real.pi) (q j).re
  let v (j : Fin 4) := toIcoDiv hh (-Real.pi) (q j).re
  refine ⟨p, fun j _ => ?_, v, funext fun j => ?_⟩
  · have hq := toIcoMod_mem_Ico hh (-Real.pi) (q j).re
    exact ⟨hq.1, hq.2.le.trans_eq (by ring)⟩
  · apply Complex.ext
    · simp [shiftedMomentum, Complex.mul_re]
      simpa only [p, v, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hh (-Real.pi) (q j).re).symm
    · simp [shiftedMomentum, Complex.mul_im]


public theorem clearedDenominator_near {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ρ > (0 : ℝ), ρ < ν / 2 ∧
      ∀ u v : ℝ, |u - ν| ≤ 2 * ρ → |v - t| ≤ 2 * ρ → ∀ q : Fin 4 → ℂ,
        (∀ j, |(q j).im| ≤ 2 * ρ) → clearedDenominator b m u v q ≠ 0 := by
  let f (p : (ℝ × ℝ) × (Fin 4 → ℂ)) := clearedDenominator b m p.1.1 p.1.2 p.2
  let e (q : Fin 4 → ℝ) : (ℝ × ℝ) × (Fin 4 → ℂ) := ((ν, t), fun j => q j)
  let Z := e '' momentumBox
  let U := {p | f p ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (clearedDenominator_smooth b m).continuous continuous_const
  have he : Continuous e := continuous_const.prodMk
    (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  have hZ : IsCompact Z := (isCompact_univ_pi fun _ => isCompact_Icc).image he
  have hZU : Z ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact clearedDenominator_ne b ho m hν ht hp
  obtain ⟨δ, hδ, hnear⟩ := hZ.exists_thickening_subset_open hU hZU
  let ρ := min δ ν / 4
  have hνpos : (0 : ℝ) < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : 2 * ρ < δ := by dsimp [ρ]; linarith only [min_le_left δ ν, hδ]
  refine ⟨ρ, hρ, by dsimp [ρ]; linarith only [min_le_right δ ν, hνpos], ?_⟩
  intro u v hu hv q hq
  obtain ⟨p, hp, z, hz⟩ := reduce_complex q
  rw [hz, clearedDenominator_int_periodic]
  change ((u, v), shiftedMomentum p (fun i => (q i).im)) ∈ U
  apply hnear
  refine Metric.mem_thickening_iff.mpr ⟨e p, ⟨p, hp, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hρδ
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨⟨by simpa only [e, Prod.fst_sub, Real.norm_eq_abs] using hu,
    by simpa only [e, Prod.snd_sub, Prod.fst_sub, Real.norm_eq_abs] using hv⟩, ?_⟩
  rw [Prod.snd_sub, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simpa only [e, Pi.sub_apply, shiftedMomentum, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] using hq j

end Phi44.Proofs.Z4Totals
