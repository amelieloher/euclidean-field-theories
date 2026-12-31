module

public import KPZ.Statements.Foundations.WeakCoordinate
import KPZ.Proofs.Sec05.Kernel.Coupling

/-! The logarithmic change of cutoff in Section 6.2. -/

namespace KPZ.Foundations

public theorem referenceCouplingChangeUnits : ReferenceCouplingChangeUnits.Stmt := by
  intro η
  obtain ⟨v₁, hv₁, hid⟩ := Kernel.exists_coupling_identity η
  refine ⟨v₁, hv₁, ?_⟩
  intro d v hw a ha u b hb
  have hv := (Kernel.strength_le hw).trans hw.coupling_le
  have hu : 0 < u := hw.coupling_pos
  have ha₀ := hw.d_pos.trans_le ha
  have he := div_pos hw.d_pos ha₀
  have he₁ := (div_le_one₀ ha₀).2 ha
  have hlog : (2 * Real.pi)⁻¹ * Real.log (1 / (d / a)) =
      (2 * Real.pi)⁻¹ * Real.log (1 / d) + b := by
    rw [one_div_div, Real.log_div ha₀.ne' hw.d_pos.ne', one_div, Real.log_inv]
    dsimp [b]
    ring
  have hden : 0 < 1 - u * b := sub_pos.mpr hb
  have hrec : 0 < u⁻¹ - b := by
    rw [← one_div, sub_pos]
    exact (lt_div_iff₀ hu).2 (by simpa only [mul_comm b u] using hb)
  have hd := hid hw.v_pos hv hw.d_pos hw.d_le_one hw.below_pole
  change 1 / u = _ at hd
  have hp : (2 * Real.pi)⁻¹ * Real.log (1 / (d / a)) < 1 / cutoffCoupling η v := by
    rw [hlog]
    rw [← one_div] at hrec
    linarith only [hd, hrec]
  have hie := hid hw.v_pos hv he he₁ hp
  have hEq : (referenceCoupling η (d / a) v)⁻¹ = u⁻¹ - b := by
    rw [hlog] at hie
    rw [← one_div, ← one_div]
    linarith only [hd, hie]
  have hval : referenceCoupling η (d / a) v = u / (1 - u * b) := by
    apply inv_injective
    rw [hEq, inv_div]
    field_simp [hu.ne']
  exact ⟨⟨he, he₁, hw.v_pos, hp, hval ▸ div_pos hu hden, hval.le⟩, hEq, hval⟩

end KPZ.Foundations
