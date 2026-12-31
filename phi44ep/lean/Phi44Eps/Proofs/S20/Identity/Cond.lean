module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional means of integrals over the levels

Paper `paper/phi44eps.tex`, line 8719: the mean of `ψ = -⅓ ∫ σ_t u_t³ dt` given `h_0` is the integral of the means. The general fact is `condExp_intervalIntegral`: if `y_t(W)` is the mean of `X_t` given `W` for every `t`, then `∫ y_t(W) dt` is the mean of
`∫ X_t dt`. The first two lemmas are the tower property in the form that is used here.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerIdentity

variable {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem condExp_tower (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (h : P[X | m₂] =ᵐ[P] Y) : P[X | m₁] =ᵐ[P] P[Y | m₁] :=
  (condExp_condExp_of_le h₁ h₂).symm.trans (condExp_congr_ae h)

/-- If the mean given a σ-algebra is measurable for a smaller one, then it is the mean given the smaller one. -/
theorem condExp_down (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (h : P[X | m₂] =ᵐ[P] Y) (hY : StronglyMeasurable[m₁] Y) : P[X | m₁] =ᵐ[P] Y := by
  refine (condExp_tower h₁ h₂ h).trans ?_
  rw [condExp_of_stronglyMeasurable (h₁.trans h₂) hY (integrable_condExp.congr h)]

/-- The mean of an integral over the levels is the integral of the means. -/
theorem condExp_intervalIntegral {E : Type*} [MeasurableSpace E] {W : Ω → E} (hW : Measurable W) {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ} (hX : Measurable (Function.uncurry X))
    {y : ℝ → E → ℝ} (hy : Measurable (Function.uncurry y)) {Z : Ω → ℝ} (hZ : Integrable Z P) (hb : ∀ t ∈ Ioc a b, ∀ ω, |X t ω| ≤ Z ω)
    (he : ∀ t ∈ Ioc a b, P[X t | MeasurableSpace.comap W inferInstance] =ᵐ[P] fun ω => y t (W ω)) :
    Integrable (fun ω => ∫ t in a..b, X t ω) P ∧ P[fun ω => ∫ t in a..b, X t ω | MeasurableSpace.comap W inferInstance] =ᵐ[P] fun ω => ∫ t in a..b, y t (W ω) := by
  simp only [intervalIntegral.integral_of_le hab]
  set μ : Measure ℝ := volume.restrict (Ioc a b) with hμ
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hXi : Integrable (Function.uncurry X) (μ.prod P) := by
    refine (hZ.comp_snd μ).mono' hX.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with p hp
    exact hb p.1 hp p.2
  have hXt (t : ℝ) (ht : t ∈ Ioc a b) : Integrable (X t) P := hZ.mono' (hX.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun ω => hb t ht ω)
  have hYm : Measurable (Function.uncurry fun t ω => y t (W ω)) := hy.comp (measurable_fst.prodMk (hW.comp measurable_snd))
  have hYi : Integrable (Function.uncurry fun t ω => y t (W ω)) (μ.prod P) := by
    rw [integrable_prod_iff hYm.aestronglyMeasurable]
    refine ⟨?_, (integrable_const (∫ ω, Z ω ∂P)).mono' hYm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    · filter_upwards [hmem] with t ht
      exact integrable_condExp.congr (he t ht)
    · filter_upwards [hmem] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
      have h1 : ∫ ω, ‖y t (W ω)‖ ∂P = ∫ ω, |(P[X t | MeasurableSpace.comap W inferInstance]) ω| ∂P :=
        integral_congr_ae ((he t ht).mono fun ω hω => by beta_reduce; rw [hω, Real.norm_eq_abs])
      refine (h1.trans_le (integral_abs_condExp_le _)).trans (integral_mono (hXt t ht).abs hZ fun ω => hb t ht ω)
  have hres (s : Set Ω) {f : ℝ × Ω → ℝ} (hf : Integrable f (μ.prod P)) : Integrable f (μ.prod (P.restrict s)) := by
    have h1 := hf.integrableOn (s := univ ×ˢ s)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  have hY : StronglyMeasurable fun w => ∫ t, y t w ∂μ := (hy.comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hYI : Integrable (fun ω => ∫ t, y t (W ω) ∂μ) P := hYi.integral_prod_right
  refine ⟨hXi.integral_prod_right, (ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hXi.integral_prod_right (fun s _ _ => hYI.integrableOn) (fun s hs _ => ?_)
    (hY.comp_measurable (comap_measurable W)).aestronglyMeasurable).symm⟩
  rw [← integral_integral_swap (hres s hYi)]
  refine Eq.trans ?_ (integral_integral_swap (hres s hXi))
  refine integral_congr_ae (hmem.mono fun t ht => ?_)
  change ∫ ω in s, y t (W ω) ∂P = ∫ ω in s, X t ω ∂P
  rw [← setIntegral_condExp hW.comap_le (hXt t ht) hs]
  exact (setIntegral_congr_ae (hW.comap_le s hs) ((he t ht).mono fun ω hω _ => hω)).symm

end Phi44Eps.Proofs.LowerIdentity
