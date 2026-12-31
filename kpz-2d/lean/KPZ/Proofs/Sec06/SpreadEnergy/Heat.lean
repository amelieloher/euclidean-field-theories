module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sec06.Contraction.Mixing
import KPZ.Proofs.Sec06.Contraction.Heat
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform convergence of the periodised heat kernel in Section 6.1. -/

open Filter
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Spread

/-- The periodised heat kernel `p_s^l` converges uniformly to the constant density `l⁻²`
as `s → ∞`. -/
public theorem heat_uniform_error {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ s in atTop, ∀ z : Plane,
        |periodize l (heatKernel s) z - (l.toReal ^ 2)⁻¹| ≤ b s := by
  obtain ⟨q, D, _, hq, hq₁, _, _, hmix⟩ := KPZ.Contraction.unit_heat_mixing
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  let V := l.toReal ^ 2
  have hV : 0 < V := by dsimp only [V]; positivity
  let k (s : ℝ) : ℕ := ⌊s / V - 1⌋₊
  have hk : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (by
        simpa only [sub_eq_add_neg, id_eq] using
          tendsto_atTop_add_const_right atTop (-1) (tendsto_id.atTop_div_const hV))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).comp hk
  refine ⟨fun s => V⁻¹ * D * q ^ k s, ?_, ?_⟩
  · simpa only [Function.comp_apply, mul_zero] using ht.const_mul (V⁻¹ * D)
  filter_upwards [eventually_ge_atTop V] with s hs z
  have hsV : 1 ≤ s / V := (le_div_iff₀ hV).2 (by simpa only [one_mul] using hs)
  let u := s / V - k s
  have hu : u ∈ Set.Icc (1 : ℝ) 2 := by
    have hlo := Nat.floor_le (sub_nonneg.mpr hsV)
    have hhi := Nat.lt_floor_add_one (s / V - 1)
    change 1 ≤ u ∧ u ≤ 2
    dsimp only [u, k]
    constructor <;> linarith only [hlo, hhi]
  have hscale := KPZ.Contraction.periodized_heat_rescale l hL (hV.trans_le hs)
    (l.toReal⁻¹ • z)
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul,
    ENNReal.ofReal_toReal hlt.ne, ENNReal.div_self hl.ne' hlt.ne] at hscale
  change _ = V⁻¹ * periodize 1 (heatKernel (s / V)) (l.toReal⁻¹ • z) at hscale
  rw [hscale, ← mul_sub_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV.le), mul_assoc]
  have he : u + (k s : ℝ) = s / V := sub_add_cancel _ _
  exact mul_le_mul_of_nonneg_left (he ▸ (hmix u hu (k s) (l.toReal⁻¹ • z)).2)
    (inv_nonneg.mpr hV.le)

end KPZ.HelfferSjostrand.Spread
