module

public import KPZ.Proofs.Sec05.Contacts.HeatLower
public import KPZ.Proofs.Sec05.Contacts.SourceWeight

/-!
# Propagation after division by the disk profiles

The source weight is supported strictly inside the comparison region.
At a target point the profile ratio supplies a constant factor that can
be retained through the free heat comparison.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A fixed compact source weight can be multiplied by data continuous only
on the larger product of closed disks. -/
private theorem contact_weighted_slice_continuous {ψ U : (J → Plane) → ℝ}
    (hψ : Continuous ψ) (hs : ∀ y, ψ y ≠ 0 → ∀ j, ‖y j‖ ≤ 1 / 2)
    (hU : ContinuousOn U (contactPiClosed (3 / 4))) :
    Continuous (fun y => ψ y * U y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ contactPiOpen (3 / 4)
  · exact hψ.continuousAt.mul
      ((hU.mono contactPiOpen_subset_closed).continuousAt ((contactPiOpen_isOpen _).mem_nhds hy))
  · have hh : y ∉ contactPiClosed (1 / 2) := fun h =>
      hy (contactPiOpen_mem.mpr fun j =>
        (contactPiClosed_mem.mp h j).trans_lt (by norm_num))
    have hz : (fun z => ψ z * U z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(contactPiClosed_compact (J := J) (1 / 2)).isClosed.isOpen_compl.mem_nhds hh]
        with z hz
      have he : ψ z = 0 := Classical.byContradiction fun hn =>
        hz (contactPiClosed_mem.mpr (hs z hn))
      rw [he, zero_mul]
    exact continuousAt_const.congr_of_eventuallyEq hz

/-- Transferring a weighted initial mass along a free heat supersolution. -/
public theorem contact_propagate :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : J → ℝ, (∀ j, α j ∈ Icc (1 / 4 : ℝ) 1) →
      ∀ H : (J → Plane) → ℝ, ∀ U : ℝ × (J → Plane) → ℝ,
      (∀ y ∈ contactPiClosed (3 / 4), 0 < H y) →
      ContinuousOn U (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) →
      (∀ q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), 0 ≤ U q) →
      let V := fun q : ℝ × (J → Plane) => H q.2 * U q
      ContinuousOn V (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) →
      (∀ t ∈ Ioo 0 (3 / 4), ContDiffOn ℝ 2 (fun y => V (t, y)) (contactPiOpen (3 / 4))) →
      (∀ t ∈ Ioo 0 (3 / 4), ∀ y ∈ contactPiOpen (3 / 4), ∃ D : ℝ,
        HasDerivAt (fun s => V (s, y)) D t ∧ contactPiDiffusion α (fun z => V (t, z)) y ≤ D) →
      ∀ ψ : (J → Plane) → ℝ, Continuous ψ →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) →
      (∀ y, ψ y ≠ 0 → ∀ j, ‖y j‖ ≤ 1 / 2) →
      ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), ∀ x ∈ contactPiClosed (1 / 2),
      ∀ R : ℝ, 0 < R →
      (∀ y, ψ y ≠ 0 → H x ≤ R * H y) →
      c / R * (∫ y in contactPiClosed (9 / 16), ψ y * U (0, y)) ≤ U (t, x) := by
  obtain ⟨c, hc, hheat⟩ := contact_free_heat_lower (J := J)
  refine ⟨c, hc, ?_⟩
  intro α hα H U hH hUc hUn V hVc hVs hVt ψ hψ hψb hψs t ht x hx R hR hratio
  let g (y : J → Plane) := (H x / R) * (ψ y * U (0, y))
  have hx' : x ∈ contactPiClosed (3 / 4) :=
    contactPiClosed_mem.mpr fun j => (contactPiClosed_mem.mp hx j).trans (by norm_num)
  have hHx := hH x hx'
  have hg : Continuous g := continuous_const.mul (contact_weighted_slice_continuous hψ hψs
    (hUc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy => ⟨⟨le_rfl, by norm_num⟩, hy⟩))
  have hgzero (y : J → Plane) (hy : y ∉ contactPiClosed (9 / 16)) : g y = 0 := by
    have hz : ψ y = 0 := Classical.byContradiction fun hn =>
      hy (contactPiClosed_mem.mpr fun j => (hψs y hn j).trans (by norm_num))
    simp only [g, hz, zero_mul, mul_zero]
  have hgpos (y : J → Plane) : 0 ≤ g y := by
    by_cases hz : ψ y = 0
    · simp [g, hz]
    · have hy' : y ∈ contactPiClosed (3 / 4) :=
        contactPiClosed_mem.mpr fun j => (hψs y hz j).trans (by norm_num)
      exact mul_nonneg (div_nonneg hHx.le hR.le)
        (mul_nonneg (hψb y).1 (hUn (0, y) ⟨⟨le_rfl, by norm_num⟩, hy'⟩))
  have hgV (y : J → Plane) (hy : y ∈ contactPiClosed (3 / 4)) : g y ≤ V (0, y) := by
    have hUy := hUn (0, y) ⟨⟨le_rfl, by norm_num⟩, hy⟩
    by_cases hz : ψ y = 0
    · simpa only [g, hz, mul_zero, zero_mul, V] using mul_nonneg (hH _ hy).le hUy
    · have hHd : H x / R ≤ H y := (div_le_iff₀ hR).mpr ((hratio y hz).trans_eq (mul_comm _ _))
      exact (mul_le_mul_of_nonneg_right hHd (mul_nonneg (hψb y).1 hUy)).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hUy (hψb y).2) (hH _ hy).le)
  have hv := hheat α hα V hVc (fun q hq => mul_nonneg (hH _ hq.2).le (hUn q hq))
    hVs hVt g hg hgzero hgpos hgV t ht x hx
  simp only [g, integral_const_mul, V] at hv
  apply (mul_le_mul_iff_right₀ hHx).mp
  convert hv using 1
  ring

end KPZ.Contacts
