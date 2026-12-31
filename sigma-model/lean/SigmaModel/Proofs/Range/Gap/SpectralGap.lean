module

public import SigmaModel.Proofs.Bg.Oper.Heat.KernelProjection
public import SigmaModel.Proofs.Range.Gap.BoundedGenerator

/-!
# Spectral exclusion from the Poincaré inequality (P2:L6351, L6576)

Truncations strictly below the gap satisfy the generator equation with
bounded energy. The bounded Borel calculus then takes their strong limit.
-/

public section

open Filter Set MeasureTheory
open scoped NNReal InnerProductSpace Topology

namespace SigmaModel.Bg.HeatCalculus

open Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private noncomputable def low (a : ℝ) (r : ℝ≥0) : ℂ := if (r : ℝ) < a then 1 else 0

private theorem low_bound (a : ℝ) (r : ℝ≥0) : ‖low a r‖ ≤ 1 := by
  by_cases hr : (r : ℝ) < a <;> simp [low, hr]

private theorem low_symbol (a : ℝ) : IsSymbol (low a) :=
  ⟨Measurable.ite (measurableSet_lt measurable_coe_nnreal_real measurable_const)
    measurable_const measurable_const, 1, low_bound a⟩

private theorem low_self_adjoint (hP : IsCalculus P) (a : ℝ) :
    (P (low a)).adjoint = P (low a) := by
  rw [← hP.star _ (low_symbol a)]
  congr 1
  funext r
  by_cases hr : (r : ℝ) < a <;> simp [low, hr]

private theorem low_idempotent (hP : IsCalculus P) (a : ℝ) (f : E) :
    P (low a) (P (low a) f) = P (low a) f := by
  rw [← mul_apply_eq_comp, ← hP.mul _ _ (low_symbol a) (low_symbol a)]
  congr 2
  funext r
  by_cases hr : (r : ℝ) < a <;> simp [low, hr]

private theorem low_fixed_kernel [CompleteSpace F] (hP : IsFormCalculus G P)
    {w : E} (hw : WithLp.toLp 2 (w, (0 : F)) ∈ G) {a : ℝ} (ha : 0 < a) :
    P (low a) w = w := by
  let m : ℝ≥0 → ℂ := fun r => if r = 0 then 1 else 0
  have hm : IsSymbol m := by
    refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const
      measurable_const, 1, ?_⟩
    intro r
    by_cases hr : r = 0 <;> simp [m, hr]
  obtain ⟨hv, horth⟩ := SpectrumKernelProjection.proof E F G P hP w
  change WithLp.toLp 2 (P m w, (0 : F)) ∈ G at hv
  have hsub : WithLp.toLp 2 (w - P m w, (0 : F)) ∈ G := by
    have he : WithLp.toLp 2 (w, (0 : F)) - WithLp.toLp 2 (P m w, 0) =
        WithLp.toLp 2 (w - P m w, 0) := by
      apply WithLp.ofLp_injective
      exact Prod.ext rfl (sub_zero (0 : F))
    rw [← he]
    exact G.sub_mem hw hv
  have hfixed : P m w = w := by
    symm
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _ hsub))
  have hmul : (fun r => low a r * m r) = m := by
    funext r
    by_cases hr : r = 0
    · simp [m, hr, low, ha]
    · simp [m, hr]
  calc
    P (low a) w = P (low a) (P m w) := by rw [hfixed]
    _ = w := by rw [← mul_apply_eq_comp, ← hP.calculus.mul _ _ (low_symbol a) hm,
      hmul, hfixed]

private theorem low_energy (hP : IsFormCalculus G P) {a : ℝ} (ha : 0 ≤ a) (f : E) :
    ∃ d : F, WithLp.toLp 2 (P (low a) f, d) ∈ G ∧
      ‖d‖ ^ 2 ≤ a * ‖P (low a) f‖ ^ 2 := by
  let m := low a
  let k : ℝ≥0 → ℂ := fun r => (r : ℂ) * m r
  have hk_bound (r : ℝ≥0) : ‖k r‖ ≤ a := by
    by_cases hr : (r : ℝ) < a
    · simpa [k, m, low, hr, Real.norm_eq_abs, abs_of_nonneg r.2] using hr.le
    · simp [k, m, low, hr, ha]
  have hk : IsSymbol k := by
    refine ⟨?_, a, hk_bound⟩
    have hr : Measurable (fun r : ℝ≥0 => (r : ℂ)) := by
      exact Complex.continuous_ofReal.measurable.comp measurable_coe_nnreal_real
    exact hr.mul (low_symbol a).1
  let y := P m f
  have hy : P m y = y := low_idempotent hP.calculus a f
  obtain ⟨d, hd, hadj⟩ := generator_of_bounded_symbol hP (low_symbol a) hk y
  change WithLp.toLp 2 (P m y, d) ∈ G at hd
  rw [hy] at hd
  refine ⟨d, hd, ?_⟩
  have he := hadj _ hd
  change ⟪P k y, y⟫_ℂ = ⟪d, d⟫_ℂ at he
  have hn : ‖d‖ ^ 2 ≤ ‖P k y‖ * ‖y‖ := by
    calc
      ‖d‖ ^ 2 = (⟪P k y, y⟫_ℂ).re := by
        rw [he]
        exact norm_sq_eq_re_inner (𝕜 := ℂ) d
      _ ≤ ‖⟪P k y, y⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  have hky : ‖P k y‖ ≤ a * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hP.calculus.norm_le k hk a ha hk_bound) (norm_nonneg _))
  exact hn.trans (by rw [pow_two, ← mul_assoc]; gcongr)

private theorem low_vanish [CompleteSpace F] (hP : IsFormCalculus G P)
    {w : E} (hw : WithLp.toLp 2 (w, (0 : F)) ∈ G) {g : ℝ}
    (hgap : ∀ p ∈ G, ⟪w, p.fst⟫_ℂ = 0 → g * ‖p.fst‖ ^ 2 ≤ ‖p.snd‖ ^ 2)
    {f : E} (hf : ⟪w, f⟫_ℂ = 0) {a : ℝ} (ha : 0 < a) (hag : a < g) :
    P (low a) f = 0 := by
  obtain ⟨d, hd, henergy⟩ := low_energy hP ha.le f
  have hmean : ⟪w, P (low a) f⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, low_self_adjoint hP.calculus,
      low_fixed_kernel hP hw ha, hf]
  have hbound := (hgap _ hd hmean).trans henergy
  change g * ‖P (low a) f‖ ^ 2 ≤ a * ‖P (low a) f‖ ^ 2 at hbound
  by_contra hne
  have hpos : 0 < ‖P (low a) f‖ ^ 2 := by positivity
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hag hpos)) hbound

/-- A form Poincaré bound on the orthogonal complement of a kernel vector
excludes the spectrum below the gap for every vector in that complement. -/
theorem spectral_support_of_poincare [CompleteSpace F] (hP : IsFormCalculus G P)
    {w : E} (hw : WithLp.toLp 2 (w, (0 : F)) ∈ G) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ G, ⟪w, p.fst⟫_ℂ = 0 → g * ‖p.fst‖ ^ 2 ≤ ‖p.snd‖ ^ 2)
    {f : E} (hf : ⟪w, f⟫_ℂ = 0) :
    P (fun r => if (r : ℝ) < g then 1 else 0) f = 0 := by
  change P (low g) f = 0
  have hlim : Tendsto (fun a : ℝ => P (low a) f) (𝓝[<] g) (𝓝 (P (low g) f)) := by
    apply strong_tendsto hP.calculus (low_symbol g) (C := 1)
    · exact Eventually.of_forall fun a => ⟨low_symbol a, low_bound a⟩
    · intro r
      refine tendsto_const_nhds.congr' ?_
      by_cases hr : (r : ℝ) < g
      · filter_upwards [Ioo_mem_nhdsLT hr] with a ha
        simp [low, hr, ha.1]
      · filter_upwards [self_mem_nhdsWithin (s := Iio g)] with a ha
        have h : ¬ (r : ℝ) < a := not_lt.mpr (ha.le.trans (le_of_not_gt hr))
        simp [low, hr, h]
  have hzero : Tendsto (fun a : ℝ => P (low a) f) (𝓝[<] g) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hg] with a ha
    exact (low_vanish hP hw hgap hf ha.1 ha.2).symm
  exact tendsto_nhds_unique hlim hzero

end SigmaModel.Bg.HeatCalculus
