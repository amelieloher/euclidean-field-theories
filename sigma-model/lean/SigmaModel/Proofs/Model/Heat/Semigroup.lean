module

public import SigmaModel.Statements.Model.Semigroup
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Cfc
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives
public import SigmaModel.Proofs.Bg.Oper.Heat.KernelProjection

/-!
# ModelHeatCalculus, ModelHeatSemigroup, and ModelHeatGenerator

The closed gradient form and its heat operator (L213–L226, L243–L249), and the
diagonal heat monotonicity (L7856–L7869).
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel

open Bg.Spectrum (IsFormCalculus IsGenerator resolventSymbol)

universe u

variable {ι : Type u} [MeasurableSpace ι] {n : ℕ}
  {μ : Measure (Config ι n)}

private theorem unit_resolvent_eq
    {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ} (hP : IsFormCalculus (gradGraph μ) P) :
    graphResolvent (gradGraph μ) = P (resolventSymbol 1) := by
  ext1 f
  obtain ⟨p, ⟨hp, hfst⟩, _⟩ := hP.resolvent 1 one_pos f
  have heq : (gradGraph μ).starProjection (inlL2 (FunL2 μ) (FormL2 μ) f) = p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp.1
    intro q hq
    have hw : ⟪p.fst, q.fst⟫_ℂ + ⟪p.snd, q.snd⟫_ℂ = ⟪f, q.fst⟫_ℂ := by
      simpa using hp.2 q hq
    rw [WithLp.prod_inner_apply]
    change ⟪(inlL2 (FunL2 μ) (FormL2 μ) f - p).fst, q.fst⟫_ℂ +
      ⟪(inlL2 (FunL2 μ) (FormL2 μ) f - p).snd, q.snd⟫_ℂ = 0
    simp only [WithLp.sub_fst, WithLp.sub_snd, inlL2, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.inl_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub,
      inner_sub_left, inner_neg_left, ← hw]
    abel
  change ((gradGraph μ).starProjection (inlL2 (FunL2 μ) (FormL2 μ) f)).fst = _
  rw [heq, hfst]

private theorem continuous_heatSymbol {t : ℝ} (ht : 0 < t) :
    ContinuousOn (heatSymbol t) (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx
  · apply ContinuousWithinAt.mono _ (fun _ h => h.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
    change ContinuousWithinAt (heatSymbol t) (Set.Ici 0) 0
    rw [← Set.Ioi_insert, continuousWithinAt_insert_self]
    have h_inv : Tendsto (fun s : ℝ => s⁻¹ - 1) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
    have h_exp := Real.tendsto_exp_atBot.comp (h_inv.const_mul_atTop_of_neg (neg_neg_of_pos ht))
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    change Tendsto (heatSymbol t) (𝓝[>] 0) (𝓝 (heatSymbol t 0))
    rw [show heatSymbol t 0 = 0 by simp [heatSymbol]]
    exact h_exp.congr' (hev.mono fun s hs => (show heatSymbol t s = _ from ite_eq_left hs).symm)
  · apply ContinuousAt.continuousWithinAt
    have h_eq : heatSymbol t =ᶠ[𝓝 x] fun s => Real.exp (-t * (s⁻¹ - 1)) :=
      (lt_mem_nhds hx).mono fun _ hs => ite_eq_left hs
    have hx0 := hx.ne'
    exact (by fun_prop : ContinuousAt (fun s : ℝ => Real.exp (-t * (s⁻¹ - 1))) x).congr h_eq.symm

private theorem heat_eq_calculus
    {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ} (hP : IsFormCalculus (gradGraph μ) P)
    (t : ℝ) : heat μ t = Bg.Spectrum.heat P t := by
  by_cases ht : 0 < t
  · rw [heat, graphHeat, ite_eq_left ht, unit_resolvent_eq hP]
    rw [← Bg.SpectrumCfc.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP
      (heatSymbol t) (continuous_heatSymbol ht)]
    congr 1
    funext r
    have hr : (0 : ℝ) < 1 + (r : ℝ) := by positivity
    simp [heatSymbol, Bg.Spectrum.heatSymbol, inv_pos.mpr hr, max_eq_left ht.le]
  · have hsymbol : Bg.Spectrum.heatSymbol t = fun _ => 1 := by
      funext r
      simp [Bg.Spectrum.heatSymbol, max_eq_right (le_of_not_gt ht)]
    rw [heat, graphHeat, ite_eq_right ht, Bg.Spectrum.heat, hsymbol, hP.calculus.one]

theorem ModelHeatCalculus.proof : ModelHeatCalculus.Stmt := by
  intro ι _ n μ hG
  obtain ⟨P, hP⟩ := Bg.SpectrumCalculus.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) hG
  exact ⟨P, hP, unit_resolvent_eq hP, heat_eq_calculus hP⟩

private theorem constant_mem_graph (f : FunL2 μ) (hf : f =ᵐ[μ] fun _ => (1 : ℂ)) :
    WithLp.toLp 2 (f, (0 : FormL2 μ)) ∈ gradGraph μ := by
  classical
  let F : LocalFun ι n := ⟨∅, fun _ => 1, contDiff_const⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨F, hf, (Lp.coeFn_zero _ _ _).trans ?_⟩
  exact Filter.Eventually.of_forall fun z => by
    ext i
    simp [F, LocalFun.grad, LocalFun.ambGrad]

private theorem heat_eq_self_of_mem_kernel
    {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ} (hP : IsFormCalculus (gradGraph μ) P)
    {f : FunL2 μ} (hf : WithLp.toLp 2 (f, (0 : FormL2 μ)) ∈ gradGraph μ) (t : ℝ) :
    Bg.Spectrum.heat P t f = f := by
  classical
  let m : ℝ≥0 → ℂ := fun r => if r = 0 then 1 else 0
  have hm : Bg.Spectrum.IsSymbol m := by
    refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const, 1, ?_⟩
    intro r
    by_cases hr : r = 0 <;> simp [m, hr]
  obtain ⟨hv, horth⟩ := Bg.SpectrumKernelProjection.proof
    (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP f
  change WithLp.toLp 2 (P m f, (0 : FormL2 μ)) ∈ gradGraph μ at hv
  have hw : WithLp.toLp 2 (f - P m f, (0 : FormL2 μ)) ∈ gradGraph μ := by
    have heq : WithLp.toLp 2 (f, (0 : FormL2 μ)) - WithLp.toLp 2 (P m f, 0) =
        WithLp.toLp 2 (f - P m f, 0) := by
      apply WithLp.ofLp_injective
      exact Prod.ext rfl (sub_zero (0 : FormL2 μ))
    rw [← heq]
    exact (gradGraph μ).sub_mem hf hv
  have hfixed : P m f = f := by
    symm
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _ hw))
  have hmul : (fun r => Bg.Spectrum.heatSymbol t r * m r) = m := by
    funext r
    by_cases hr : r = 0 <;> simp [m, hr, Bg.Spectrum.heatSymbol]
  rw [← hfixed, Bg.Spectrum.heat, ← mul_apply_eq_comp,
    ← hP.calculus.mul _ _ (Bg.HeatCalculus.heatSymbol_isSymbol t) hm, hmul]

theorem ModelHeatSemigroup.proof : ModelHeatSemigroup.Stmt := by
  intro ι _ n μ _ hG
  obtain ⟨P, hP, _, heq⟩ := ModelHeatCalculus.proof μ hG
  obtain ⟨hcont, hadd, hpos, hmono⟩ :=
    Bg.SpectrumHeatSemigroup.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP
  simp only [← heq] at hcont hadd hpos hmono
  refine ⟨hcont, by simp [heat, graphHeat], hadd, ?_, hmono, ?_⟩
  · intro t
    exact ⟨(hpos t).1, (hpos t).1.isSelfAdjoint, (hpos t).2⟩
  · intro t f hf
    rw [heq]
    exact heat_eq_self_of_mem_kernel hP (constant_mem_graph f hf) t

private theorem resolvent_commutes_heat
    {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ} (hP : IsFormCalculus (gradGraph μ) P)
    (t : ℝ) (f : FunL2 μ) :
    P (resolventSymbol 1) (Bg.Spectrum.heat P t f) =
      Bg.Spectrum.heat P t (P (resolventSymbol 1) f) := by
  have hR := Bg.HeatCalculus.resolvent_isSymbol (s := 1) zero_le_one
  have hH := Bg.HeatCalculus.heatSymbol_isSymbol t
  simp only [Bg.Spectrum.heat, ← mul_apply_eq_comp]
  rw [← hP.calculus.mul _ _ hR hH, ← hP.calculus.mul _ _ hH hR]
  simp only [mul_comm]

private theorem generator_of_heat_derivative
    {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ} (hP : IsFormCalculus (gradGraph μ) P)
    {f h : FunL2 μ}
    (hd : HasDerivWithinAt (fun t : ℝ => Bg.Spectrum.heat P t f) (-h) (Set.Ici 0) 0) :
    IsGenerator (gradGraph μ) f h := by
  let R := P (resolventSymbol 1)
  have range_gen (a : FunL2 μ) : IsGenerator (gradGraph μ) (R a) (a - R a) :=
    Bg.HeatCalculus.resolvent_generator hP a
  have hdR := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have hd' : HasDerivWithinAt (fun t : ℝ => Bg.Spectrum.heat P t (R f))
      (-(R h)) (Set.Ici 0) 0 := by
    simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def, map_neg, R,
      resolvent_commutes_heat hP] using hdR
  have hg := Bg.SpectrumInitialDerivative.proof (FunL2 μ) (FormL2 μ)
    (gradGraph μ) P hP (R f) (f - R f) (range_gen f)
  have hdiff : -(R h) = -(f - R f) := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd' hg
  have heq : R (f + h) = f := by
    rw [map_add, neg_injective hdiff, add_sub_cancel]
  simpa only [heq, add_sub_cancel_left] using range_gen (f + h)

theorem ModelHeatGenerator.proof : ModelHeatGenerator.Stmt := by
  intro ι _ n μ hG f h
  obtain ⟨P, hP, _, heq⟩ := ModelHeatCalculus.proof μ hG
  simp only [heq]
  exact ⟨generator_of_heat_derivative hP,
    Bg.SpectrumInitialDerivative.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP f h⟩

end SigmaModel
