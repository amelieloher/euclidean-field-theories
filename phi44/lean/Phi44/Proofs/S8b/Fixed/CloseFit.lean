module

public import Phi44.Proofs.S8b.Fixed.FitScalars
import Phi44.Proofs.S8b.Fixed.Comparison

/-! Comparing the two fitted roots and their coordinates once the
averages and kernels have been compared (paper line 2444). -/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Fixed

/-- Compose the root bound with the modulus of the projected inputs.
The argument of the resulting modulus uses only the bare and scheduled
mass displacement. -/
public theorem close_fit_comparison {B : ℝ} (hB : 0 ≤ B) {scale : ℝ} (hs : 0 ≤ scale) :
    ∃ ω : ℝ → ℝ, (∀ h ≥ 0, 0 ≤ ω h) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0) ∧
    ∀ {h v v' : ℝ} {a a' : ℝ → FitScalars} {D : ℝ → ℝ},
      0 ≤ h → v ∈ Ioo (1 / 2 : ℝ) 2 → v' ∈ Ioo (1 / 2 : ℝ) 2 →
      (a v).stiffness = v → (a' v').stiffness = v' →
      (a v).psi = 0 → (a' v').psi = 0 →
      (∀ w ∈ Icc (1 / 2 : ℝ) 2, HasDerivWithinAt (fun u => (a u).psi) (D w) (Icc (1 / 2) 2) w ∧
        1 / 2 ≤ D w) →
      1 / 2 ≤ (a v).psiStiff → 1 / 2 ≤ (a' v').psiStiff →
      (∀ w w', w ∈ Ioo (1 / 2 : ℝ) 2 → w' ∈ Ioo (1 / 2 : ℝ) 2 →
        ∀ H, h + |w' - w| ≤ H → FitScalarsBound (comparisonScale H) B (a w) (a' w')) →
      |v - v'| + |(a v).coupling - (a' v').coupling| +
        |scale * (a v).scaledZ - scale * (a' v').scaledZ| ≤ ω h := by
  obtain ⟨Cp, Cg, Cz, hvalues⟩ := fit_values_comparison B
  obtain ⟨hCp, hCg, hCz, hvalues⟩ := hvalues hB
  let d (h : ℝ) := h + 2 * Cp * comparisonScale h
  let ω (h : ℝ) := 2 * Cp * comparisonScale h + (Cg + scale * Cz) * comparisonScale (d h)
  have hd (h : ℝ) (hh : 0 ≤ h) : 0 ≤ d h :=
    add_nonneg hh (mul_nonneg (by positivity) (comparisonScale_nonneg hh))
  have hlim : Tendsto d (𝓝[≥] 0) (𝓝 0) := by
    have hid : Tendsto (fun u : ℝ => u) (𝓝[≥] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [d, mul_zero, add_zero] using hid.add (comparisonScale_tendsto_zero.const_mul (2 * Cp))
  have hwithin : Tendsto d (𝓝[≥] 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.mem_of_superset self_mem_nhdsWithin fun h hh => hd h hh⟩
  have hω : Tendsto ω (𝓝[≥] 0) (𝓝 0) := by
    have hh := comparisonScale_tendsto_zero.comp hwithin
    simpa only [ω, Function.comp_apply, mul_zero, add_zero] using
      (comparisonScale_tendsto_zero.const_mul (2 * Cp)).add (hh.const_mul (Cg + scale * Cz))
  refine ⟨ω, fun h hh => add_nonneg (mul_nonneg (by positivity) (comparisonScale_nonneg hh))
    (mul_nonneg (by positivity) (comparisonScale_nonneg (hd h hh))), hω, ?_⟩
  intro h v v' a a' D hh hv hv' hst hst' hz hz' hD hdv hdv' hcompare
  have hψ := (hvalues (comparisonScale_nonneg hh)
    (hcompare v' v' hv' hv' h (by rw [sub_self, abs_zero, add_zero]))).1.diff
  have hroot := fitted_zero_distance_le (Ψ := fun u => (a u).psi) (Ψ' := fun u => (a' u).psi)
    (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hv') hz hz'
    (fun w hw => (hD w hw).1) (fun w hw => (hD w hw).2)
  rw [abs_sub_comm ((a v').psi)] at hroot
  have hroot' := hroot.trans (mul_le_mul_of_nonneg_left hψ (by norm_num : (0 : ℝ) ≤ 2))
  have hcomp : h + |v' - v| ≤ d h := by
    dsimp only [d]
    rw [abs_sub_comm v' v, mul_assoc]
    exact add_le_add le_rfl hroot'
  have hdata := hvalues (comparisonScale_nonneg (hd h hh)) (hcompare v v' hv hv' (d h) hcomp)
  have hst₀ : 1 / 2 ≤ (a v).stiffness := hst.symm ▸ hv.1.le
  have hst₁ : 1 / 2 ≤ (a' v').stiffness := hst'.symm ▸ hv'.1.le
  have hg := (hdata.2.1 hst₀ hst₁).diff
  have hz := (hdata.2.2 hdv hdv').diff
  rw [abs_sub_comm ((a v).coupling), ← mul_sub, abs_mul, abs_of_nonneg hs,
    abs_sub_comm ((a v).scaledZ)]
  exact (add_le_add (add_le_add hroot' hg) (mul_le_mul_of_nonneg_left hz hs)).trans_eq (by
    unfold ω
    ring)

end Phi44.Proofs.Fixed
