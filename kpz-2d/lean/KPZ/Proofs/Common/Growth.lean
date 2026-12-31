module

public import KPZ.Statements.Sec11.PrelimitKernel
public import KPZ.Statements.Sec09a.Lower
public import KPZ.Statements.Sec09b.Drop
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform growth estimates and events whose complements have polynomial tails. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ

public theorem uniformGrowthBounds_of_statements (hlow : SizeGrows.Stmt)
    (hupp : GrowthUpperBound.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ δ cStar G : ℝ, HasUniformGrowthBounds η Cw δ cStar G := by
  obtain ⟨δ, c, _C, hδ, _, hc, _, hlo⟩ := hlow η Cw hCw
  obtain ⟨cs, Cu, hcs, hi⟩ := hupp η Cw hCw
  refine ⟨min δ (1 / 4), max cs (1 / 4), max 1 (max Cu c⁻¹),
    lt_min hδ (by norm_num), (min_le_right _ _).trans (le_max_right _ _),
    max_lt hcs (by norm_num), le_max_left _ _, ?_⟩
  intro Ω _ P _ ξ hξ d v hwin S T hS hST
  have hR : 1 ≤ T / S := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  constructor
  · refine le_trans (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _))
        (by positivity) hc.le) (hlo Ω P ξ hξ d v hwin S T hS hST).1
    rw [inv_le_comm₀ (by positivity) hc]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hi Ω P ξ hξ d v hwin S T hS hST).trans
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_le hR (le_max_left _ _)) (by positivity) (by positivity))

public theorem ae_exists_of_polynomial_compl {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Set.Ioi (0 : ℝ) → Set Ω) {C c : ℝ} (hc : 0 < c)
    (hE : ∀ S, P (E S)ᶜ ≤ ENNReal.ofReal (C * (S : ℝ) ^ (-c))) :
    ∀ᵐ ω ∂P, ∃ S, ω ∈ E S := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have ht : Tendsto (fun S : ℝ => ENNReal.ofReal (C * S ^ (-c))) atTop (𝓝 0) := by
    have hg := (tendsto_rpow_neg_atTop hc).const_mul C
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  refine (measure_mono (t := (E ⟨S, hS⟩)ᶜ) ?_).trans (hE ⟨S, hS⟩)
  intro ω hω hmem
  exact hω ⟨⟨S, hS⟩, hmem⟩

end KPZ
