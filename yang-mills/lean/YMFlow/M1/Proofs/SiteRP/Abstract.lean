module

public import YMFlow.M1.Proofs.SiteRP.Mp
public import YMFlow.M1.Proofs.SiteRP.Glue
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reflection positivity for a product measure, abstractly (helper of SiteRP)

`E` finite, `τ` an involution of `E`, `sg` an orientation, `A ⊆ E` with `E = A ∪ τ⁻¹A`, and `τ` the identity
(positively oriented) on `A ∩ τ⁻¹A`. For `f` depending on `A` and `r ≥ 0` depending on `A ∩ τ⁻¹A`,
`∫ f(U) f(U^Θ) r(U) ≥ 0` for the product of a probability measure invariant under inversion.
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open MeasureTheory

variable {E G : Type} [Fintype E] [Group G] [MeasurableSpace G] [MeasurableInv G]

section
variable (τ : E → E) (hτ : ∀ e, τ (τ e) = e) (A : Set E) (hA : ∀ e, e ∈ A ∨ τ e ∈ A)

/-- The bijection `τ` from the links of `A` not reflected into `A` onto the links outside `A`. -/
def swapEquiv : {e // e ∈ A ∧ τ e ∉ A} ≃ {e // e ∉ A} where
  toFun e := ⟨τ e.1, e.2.2⟩
  invFun e := ⟨τ e.1, (hA e.1).resolve_left e.2, by rw [hτ]; exact e.2⟩
  left_inv e := Subtype.ext (hτ _)
  right_inv e := Subtype.ext (hτ _)

end

theorem abs_rp (ν : Measure G) [IsProbabilityMeasure ν] (hν : ν.map (·⁻¹) = ν)
    (τ : E → E) (hτ : ∀ e, τ (τ e) = e) (sg : E → Bool) (A : Set E)
    (hA : ∀ e, e ∈ A ∨ τ e ∈ A) (hW : ∀ e, e ∈ A → τ e ∈ A → τ e = e ∧ sg e = true)
    (f r : (E → G) → ℝ) (hf : Measurable f) (hfb : ∃ M, ∀ U, |f U| ≤ M)
    (hfA : ∀ U U', (∀ e ∈ A, U e = U' e) → f U = f U')
    (hr : Measurable r) (hrb : ∃ M, ∀ U, |r U| ≤ M)
    (hrW : ∀ U U', (∀ e, e ∈ A → τ e ∈ A → U e = U' e) → r U = r U') (hr0 : ∀ U, 0 ≤ r U) :
    0 ≤ ∫ U, f U * f (pullAbs τ sg U) * r U ∂(Measure.pi fun _ : E => ν) := by
  classical
  set pU : E → Prop := fun e => e ∈ A ∧ τ e ∉ A with hpU
  set pV : E → Prop := fun e => e ∉ A with hpV
  set pW : E → Prop := fun e => e ∈ A ∧ τ e ∈ A with hpW
  have hWc : ∀ e, ¬ pU e → ¬ pV e → pW e := by
    intro e h1 h2
    have : e ∈ A := not_not.mp h2
    exact ⟨this, by_contra fun h => h1 ⟨this, h⟩⟩
  have hUV : ∀ e, pU e → ¬ pV e := fun e h h' => h' h.1
  have hUW : ∀ e, pU e → ¬ pW e := fun e h h' => h.2 h'.2
  have hVW : ∀ e, pV e → ¬ pW e := fun e h h' => h h'.1
  have hmp := glue_map pU pV pW hWc hUV hUW hVW ν
  have hΨ := measurable_glue pU pV pW hWc (G := G)
  set Ψ := fun x : ({e // pW e} → G) × (({e // pU e} → G) × ({e // pV e} → G)) =>
    glue pU pV pW hWc x.2.1 x.2.2 x.1 with hΨdef
  have hT : Measurable (pullAbs τ sg : (E → G) → E → G) :=
    (measurePreserving_pullAbs ν hν τ hτ sg).measurable
  set Φ : (E → G) → ℝ := fun U => f U * f (pullAbs τ sg U) * r U with hΦ
  have hΦm : Measurable Φ := (hf.mul (hf.comp hT)).mul hr
  obtain ⟨Mf, hMf⟩ := hfb
  obtain ⟨Mr, hMr⟩ := hrb
  rw [← hmp, integral_map hΨ.aemeasurable hΦm.aestronglyMeasurable]
  let v0 : {e // pV e} → G := fun _ => 1
  let u0 : {e // pU e} → G := fun _ => 1
  let σ := swapEquiv τ hτ A hA
  let φ : ({e // pV e} → G) → ({e // pU e} → G) := fun v e => sgn (sg e.1) (v (σ e))
  have hφ : MeasurePreserving φ (Measure.pi fun _ : {e // pV e} => ν)
      (Measure.pi fun _ : {e // pU e} => ν) :=
    measurePreserving_reindex ν hν σ (fun e => sg e.1)
  set f1 : ({e // pU e} → G) → ({e // pW e} → G) → ℝ :=
    fun u w => f (glue pU pV pW hWc u v0 w) with hf1
  set r1 : ({e // pW e} → G) → ℝ := fun w => r (glue pU pV pW hWc u0 v0 w) with hr1
  have key : ∀ x, Φ (Ψ x) = r1 x.1 * (f1 x.2.1 x.1 * f1 (φ x.2.2) x.1) := by
    rintro ⟨w, u, v⟩
    have h1 : f (Ψ (w, u, v)) = f1 u w := by
      refine hfA _ _ fun e he => ?_
      have hv : ¬ pV e := fun h => h he
      by_cases hu : pU e
      · simp only [hΨdef, glue_U _ _ _ hWc _ _ _ e hu]
      · simp only [hΨdef, glue_W _ _ _ hWc _ _ _ e hu hv]
    have h2 : f (pullAbs τ sg (Ψ (w, u, v))) = f1 (φ v) w := by
      refine hfA _ _ fun e he => ?_
      by_cases hu : pU e
      · have hv : pV (τ e) := hu.2
        have hu' : ¬ pU (τ e) := fun h => hu.2 h.1
        simp only [hΨdef, glue_U _ _ _ hWc _ _ _ e hu]
        rw [pullAbs_apply, glue_V _ _ _ hWc _ _ _ (τ e) hu' hv]
        rfl
      · have hv : ¬ pV e := fun h => h he
        have hwe : pW e := hWc e hu hv
        obtain ⟨h3, h4⟩ := hW e he hwe.2
        simp only [hΨdef, glue_W _ _ _ hWc _ _ _ e hu hv]
        rw [pullAbs_apply, h3, h4]
        simp only [sgn, if_true]
        exact glue_W _ _ _ hWc _ _ _ e hu hv
    have h3 : r (Ψ (w, u, v)) = r1 w := by
      refine hrW _ _ fun e he he' => ?_
      have hu : ¬ pU e := fun h => h.2 he'
      have hv : ¬ pV e := fun h => h he
      simp only [hΨdef, glue_W _ _ _ hWc _ _ _ e hu hv]
    simp only [hΦ, h1, h2, h3]
    ring
  have hint : Integrable (fun x => Φ (Ψ x))
      ((Measure.pi fun _ : {e // pW e} => ν).prod
        ((Measure.pi fun _ : {e // pU e} => ν).prod (Measure.pi fun _ : {e // pV e} => ν))) := by
    refine Integrable.of_bound (hΦm.comp hΨ).aestronglyMeasurable (Mf * Mf * Mr)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, hΦ]
    simp only [abs_mul]
    have hf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf fun _ => 1)
    exact mul_le_mul (mul_le_mul (hMf _) (hMf _) (abs_nonneg _) hf0) (hMr _) (abs_nonneg _)
      (mul_nonneg hf0 hf0)
  rw [integral_prod _ hint]
  refine integral_nonneg fun w => ?_
  have hm2 : Measurable fun u : {e // pU e} → G => Ψ (w, u, v0) :=
    hΨ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hmeas : Measurable fun u => f1 u w := hf.comp hm2
  have h := fun y : ({e // pU e} → G) × ({e // pV e} → G) => key (w, y)
  simp only at h
  rw [show (fun y : ({e // pU e} → G) × ({e // pV e} → G) => Φ (Ψ (w, y))) =
    fun y => r1 w * (f1 y.1 w * f1 (φ y.2) w) from funext h]
  rw [integral_const_mul, integral_prod_mul (fun u => f1 u w) (fun v => f1 (φ v) w)]
  have hg : ∫ v, f1 (φ v) w ∂(Measure.pi fun _ : {e // pV e} => ν) =
      ∫ u, f1 u w ∂(Measure.pi fun _ : {e // pU e} => ν) := by
    rw [← integral_map hφ.aemeasurable hmeas.aestronglyMeasurable, hφ.map_eq]
  rw [hg]
  exact mul_nonneg (hr0 _) (mul_self_nonneg _)

end YMFlow.M1.SiteRP
