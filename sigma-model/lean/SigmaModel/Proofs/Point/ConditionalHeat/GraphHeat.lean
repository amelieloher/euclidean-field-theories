module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Cfc
public import SigmaModel.Proofs.Bg.Oper.Wave.Group
public import SigmaModel.Proofs.Bg.Oper.WaveCalculus.HeatWave
public import SigmaModel.Defs.FormCalc.Operators

/-!
# Graph heat and its Gaussian wave average (L7486–L7491)
The literal graph heat is the spectral heat of a closed gradient.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology InnerProductSpace

namespace SigmaModel.ConditionalHeat

open Bg Spectrum FormCalc

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Submodule ℂ (WithLp 2 (E × F))} [G.HasOrthogonalProjection]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

omit [CompleteSpace F] in
private theorem unit_resolvent (hP : IsFormCalculus G P) :
    graphResolvent G = P (resolventSymbol 1) := by
  ext1 f
  obtain ⟨p, ⟨hp, hfst⟩, _⟩ := hP.resolvent 1 one_pos f
  have heq : G.starProjection (inlL2 E F f) = p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp.1
    intro q hq
    have hw : ⟪p.fst, q.fst⟫_ℂ + ⟪p.snd, q.snd⟫_ℂ = ⟪f, q.fst⟫_ℂ := by
      simpa using hp.2 q hq
    rw [WithLp.prod_inner_apply]
    change ⟪(inlL2 E F f - p).fst, q.fst⟫_ℂ +
      ⟪(inlL2 E F f - p).snd, q.snd⟫_ℂ = 0
    simp only [WithLp.sub_fst, WithLp.sub_snd, inlL2, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.inl_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub,
      inner_sub_left, inner_neg_left, ← hw]
    abel
  change (G.starProjection (inlL2 E F f)).fst = _
  rw [heq, hfst]

private theorem continuous_heatSymbol {t : ℝ} (ht : 0 < t) :
    ContinuousOn (SigmaModel.heatSymbol t) (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx
  · apply ContinuousWithinAt.mono _ (fun _ h => h.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
    change ContinuousWithinAt (SigmaModel.heatSymbol t) (Set.Ici 0) 0
    rw [← Set.Ioi_insert, continuousWithinAt_insert_self]
    have h_inv : Tendsto (fun s : ℝ => s⁻¹ - 1) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
    have h_exp := Real.tendsto_exp_atBot.comp (h_inv.const_mul_atTop_of_neg (neg_neg_of_pos ht))
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    change Tendsto (SigmaModel.heatSymbol t) (𝓝[>] 0) (𝓝 (SigmaModel.heatSymbol t 0))
    rw [show SigmaModel.heatSymbol t 0 = 0 by simp [SigmaModel.heatSymbol]]
    exact h_exp.congr' (hev.mono fun _ hs => (ite_eq_left hs).symm)
  · apply ContinuousAt.continuousWithinAt
    have h_eq : SigmaModel.heatSymbol t =ᶠ[𝓝 x] fun s => Real.exp (-t * (s⁻¹ - 1)) :=
      (lt_mem_nhds hx).mono fun _ hs => ite_eq_left hs
    have hx0 := hx.ne'
    exact (by fun_prop : ContinuousAt (fun s : ℝ => Real.exp (-t * (s⁻¹ - 1))) x).congr
      h_eq.symm

/-- The spectral heat of any closed graph agrees with the literal resolvent heat. -/
theorem graphHeat_eq (hP : IsFormCalculus G P) {t : ℝ} (ht : 0 < t) :
    graphHeat G t = Spectrum.heat P t := by
  rw [graphHeat, ite_eq_left ht, unit_resolvent hP]
  rw [← SpectrumCfc.proof E F G P hP _ (continuous_heatSymbol ht)]
  congr 1
  funext r
  have hr : (0 : ℝ) < 1 + (r : ℝ) := by positivity
  simp [SigmaModel.heatSymbol, Spectrum.heatSymbol, inv_pos.mpr hr, max_eq_left ht.le]

end SigmaModel.ConditionalHeat
