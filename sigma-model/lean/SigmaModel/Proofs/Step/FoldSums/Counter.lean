module

public import SigmaModel.Proofs.Step.FoldSums.Grouping
public import SigmaModel.Defs.Step.Restore

/-! Absolute counterterms and mask changes from their components (L2116–L2137). -/

public section

namespace SigmaModel.FoldSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev CounterKey := Finset Lattice × Finset (EdgeOf Lattice)

theorem slopeRest_summable (R : Restoration 𝕜 n) (Y : Lattice)
    (ht : R.RawTestsSummable)
    (he : ∀ μ, Summable fun p : CounterKey => ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖) :
    ∀ μ, Summable fun p : CounterKey => ‖R.slopeRest μ Y p.1 p.2‖ := by
  intro μ
  apply (((ht Y).2 μ).add ((he μ).mul_left ‖R.shift‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro p
  simpa only [Restoration.slopeRest, norm_mul] using
    norm_sub_le (R.testSlope μ Y (R.raw Y p.1 p.2))
      (R.shift * R.testSlope μ Y (R.energyRaw Y p.1 p.2))

/-- The full counterterm, at any spin configuration, is absolutely summable by key. -/
theorem counter_summable (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (ht : R.RawTestsSummable)
    (hsl : ∀ μ, Summable fun p : CounterKey => ‖R.slopeRest μ Y p.1 p.2‖)
    (he : Summable fun p : CounterKey => ‖R.energyRaw Y p.1 p.2 V‖)
    (hp : Summable fun p : CounterKey => ‖R.polyRaw R.strength Y p.1 p.2 V‖) :
    Summable fun p : CounterKey => ‖R.counter Y p.1 p.2 V‖ := by
  have hs : Summable fun p : CounterKey =>
      ‖∑ μ, R.slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : 𝕜)‖ := by
    apply summable_norm_finset_family
    intro μ _
    simpa only [norm_mul] using (hsl μ).mul_right ‖(axisSquare μ Y V : 𝕜)‖
  have hE : Summable fun p : CounterKey => ‖R.shift * R.energyRaw Y p.1 p.2 V‖ := by
    simpa only [norm_mul] using he.mul_left ‖R.shift‖
  exact summable_norm_add_family
    (summable_norm_add_family (summable_norm_add_family (ht Y).1 hs) hE) hp

private theorem affine_mask_summable (R : Restoration 𝕜 n) (Y : Lattice)
    (V : Config Lattice n) (ht : R.RawTestsSummable)
    (hsl : ∀ μ, Summable fun p : CounterKey => ‖R.slopeRest μ Y p.1 p.2‖) :
    Summable fun p : CounterKey =>
      ‖R.testValue (R.raw Y p.1 p.2) * (1 - Periods.plane.short R.u p.2 V) +
        ∑ μ, R.slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : 𝕜) *
          (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u p.2 V)‖ := by
  classical
  have hc (E : Finset (EdgeOf Lattice)) : ‖(1 - Periods.plane.short R.u E V : 𝕜)‖ ≤ 1 := by
    unfold Periods.short
    split_ifs <;> simp
  have hd (E : Finset (EdgeOf Lattice)) :
      ‖(Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V : 𝕜)‖ ≤ 1 := by
    unfold Periods.short
    split_ifs <;> simp
  apply summable_norm_add_family
  · apply (ht Y).1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc p.2)
  · apply summable_norm_finset_family
    intro μ _
    apply ((hsl μ).mul_right ‖(axisSquare μ Y V : 𝕜)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro p
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hd p.2)

/-- The value and slope mask changes can be grouped by support before adding the energy
mask changes. -/
theorem restChange_summable (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (ht : R.RawTestsSummable)
    (hsl : ∀ μ, Summable fun p : CounterKey => ‖R.slopeRest μ Y p.1 p.2‖)
    (he : Summable fun P => ‖R.energyChange Y P V‖) :
    Summable fun P => ‖R.restChange Y P V‖ := by
  let f (p : CounterKey) :=
    R.testValue (R.raw Y p.1 p.2) * (1 - Periods.plane.short R.u p.2 V) +
      ∑ μ, R.slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : 𝕜) *
        (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u p.2 V)
  have hf : Summable fun p => ‖f p‖ := affine_mask_summable R Y V ht hsl
  have hg : Summable fun P => ‖R.shift * R.energyChange Y P V‖ := by
    simpa only [norm_mul] using he.mul_left ‖R.shift‖
  exact summable_norm_add_family (summable_norm_tsum_right f hf) hg

end SigmaModel.FoldSums
