module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Reflection positivity for bounded measurable tests

`ReflectionPlaneExtension` uses density in the sum of the two finite marginals to
extend the reflection form of L285–L291. This makes the plane limit at L6599
available for bounded measurable local tests.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.Bg

open ReflectionPositivity

section Pullback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f : X → Y}
  (hf : Measurable f) (hν : μ.map f ≤ ν)

private noncomputable def pullback (u : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (((Lp.memLp u).mono_measure hν).comp_of_map hf.aemeasurable).toLp (u ∘ f)

private theorem pullback_ae (u : Lp ℂ 2 ν) : pullback hf hν u =ᵐ[μ] u ∘ f :=
  MemLp.coeFn_toLp _


private theorem pullback_continuous : Continuous (pullback hf hν) := by
  apply (LipschitzWith.of_edist_le ?_).continuous
  intro u v
  rw [Lp.edist_def, Lp.edist_def]
  calc
    _ = eLpNorm (((u : Y → ℂ) - (v : Y → ℂ)) ∘ f) 2 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [pullback_ae hf hν u, pullback_ae hf hν v] with x hu hv
      simp only [Pi.sub_apply, Function.comp_apply] at *
      rw [hu, hv]
    _ = eLpNorm ((u : Y → ℂ) - (v : Y → ℂ)) 2 (μ.map f) :=
      (eLpNorm_map_measure
        (((Lp.memLp u).sub (Lp.memLp v)).mono_measure hν).aestronglyMeasurable
        hf.aemeasurable).symm
    _ ≤ _ := eLpNorm_mono_measure _ hν


private theorem pullback_agrees {u : Lp ℂ 2 ν} {g : Y → ℂ} (hu : u =ᵐ[ν] g) :
    pullback hf hν u =ᵐ[μ] g ∘ f :=
  (pullback_ae hf hν u).trans (ae_of_ae_map hf.aemeasurable (ae_mono hν hu))


private theorem pullback_pairing {a b : X → Y} (ha : Measurable a) (hb : Measurable b)
    (hleft : μ.map a ≤ ν) (hright : μ.map b ≤ ν)
    {u : Lp ℂ 2 ν} {g : Y → ℂ} (hu : u =ᵐ[ν] g) :
    ⟪pullback ha hleft u, pullback hb hright u⟫_ℂ =
      ∫ q, star (g (a q)) * g (b q) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pullback_agrees ha hleft hu, pullback_agrees hb hright hu] with q h₁ h₂
  simp only [h₁, h₂, RCLike.inner_apply', RCLike.star_def, Function.comp_apply]

end Pullback

theorem ReflectionPlaneExtension.proof : ReflectionPlaneExtension.Stmt := by
  intro n μ _ k A hcontinuous F C hF hbound
  let a (q : Config (Site 0 0) n) : Config A n := fun x => q (planeReflect k x)
  let b (q : Config (Site 0 0) n) : Config A n := fun x => q x
  have ha : Measurable a := Measurable.of_eval fun _ => measurable_pi_apply _
  have hb : Measurable b := Measurable.of_eval fun _ => measurable_pi_apply _
  let ν := μ.map a + μ.map b
  let : IsFiniteMeasure (μ.map a) := μ.isFiniteMeasure_map a
  let : IsFiniteMeasure (μ.map b) := μ.isFiniteMeasure_map b
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.map a + μ.map b))
  have hleft : μ.map a ≤ ν := Measure.le_add_right le_rfl
  have hright : μ.map b ≤ ν := Measure.le_add_left le_rfl
  let form (u : Lp ℂ 2 ν) := ⟪pullback ha hleft u, pullback hb hright u⟫_ℂ
  have hform : Continuous form :=
    (pullback_continuous ha hleft).inner (pullback_continuous hb hright)
  have hclosed : IsClosed {u : Lp ℂ 2 ν | 0 ≤ (form u).re ∧ (form u).im = 0} :=
    (isClosed_le continuous_const (Complex.continuous_re.comp hform)).inter
      (isClosed_eq (Complex.continuous_im.comp hform) continuous_const)
  have hpos (u : Lp ℂ 2 ν) : 0 ≤ (form u).re ∧ (form u).im = 0 := by
    refine (ContinuousMap.toLp_denseRange ℂ ν ℂ (p := 2) (by simp)).induction ?_ hclosed u
    rintro _ ⟨g, rfl⟩
    have heq : form (ContinuousMap.toLp 2 ν ℂ g) = planeForm μ k A g :=
      pullback_pairing ha hb hleft hright (ContinuousMap.coeFn_toLp ν g)
    change 0 ≤ (form (ContinuousMap.toLp 2 ν ℂ g)).re ∧
      (form (ContinuousMap.toLp 2 ν ℂ g)).im = 0
    rw [heq]
    exact hcontinuous g
  have hmem : MemLp F 2 ν :=
    MemLp.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)
  have heq : form (hmem.toLp F) = planeForm μ k A F :=
    pullback_pairing ha hb hleft hright hmem.coeFn_toLp
  simpa only [heq] using hpos (hmem.toLp F)

end SigmaModel.Bg
