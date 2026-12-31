module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Comparing heights with the same noise on the active interval

For the three pieces of the join in the proof of Lemma 9.6, equality on tests
supported on a piece gives equality of its two-ended heights at all endpoints
on a single event of full measure.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ ζ : NoiseSpace l → Ω → ℝ}
  {η : Mollifier} {d v a b : ℝ}

/-- The profiles in the active slab vanish off any larger region. -/
public theorem profile_supported {J : Set ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hJ : MeasurableSet J) (hb : volume J < ⊤) (X : Path) {S : Set (ℝ × Plane)}
    (hS : J ×ˢ (univ : Set Plane) ⊆ S) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → pathProfile η d v l J X p = 0 := by
  have hp := (Foundations.pathProfile η d v l hd hv hl J hJ hb).1 X
  filter_upwards [hp.coeFn_toLp] with p hp' hnot
  have hn : p.1 ∉ J := fun h => hnot (hS ⟨h, mem_univ _⟩)
  have heq : pathProfile η d v l J X p = pathProfileFun η d v l J X p := by
    simpa only [pathProfile, dite_eq_left hp] using hp'
  rw [heq]
  simp [pathProfileFun, hn]

private theorem ae_mass_eq {J : Set ℝ} (hJ : MeasurableSet J) (hb : Bornology.IsBounded J)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (hζ : IsWhiteNoise l ζ P)
    (h : ∀ X, ξ (pathProfile η d v l J X) =ᵐ[P] ζ (pathProfile η d v l J X))
    (x y : Plane) :
    ∀ᵐ ω ∂P,
      (∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge a b x y) =
      (∫⁻ X, ENNReal.ofReal (weight η d v ζ J X ω) ∂bridge a b x y) := by
  let W (χ : NoiseSpace l → Ω → ℝ) (p : Ω × Path) :=
    ENNReal.ofReal (weight η d v χ J p.2 p.1)
  have hw (χ : NoiseSpace l → Ω → ℝ) (hχ : IsWhiteNoise l χ P) : Measurable (W χ) := by
    have hm : Measurable (fun p : Path × Ω => weight η d v χ J p.1 p.2) :=
      Foundations.Measurability.measurable_weight (ξ := χ) η hd hv hl
        hχ.measurable_uncurry hJ hb
    change Measurable (ENNReal.ofReal ∘ ((fun p : Path × Ω => weight η d v χ J p.1 p.2) ∘
      (Prod.swap : Ω × Path → Path × Ω)))
    exact ENNReal.measurable_ofReal.comp (hm.comp measurable_swap)
  have he : ∀ᵐ ω ∂P, ∀ᵐ X ∂bridge a b x y, W ξ (ω, X) = W ζ (ω, X) := by
    apply (Measure.ae_ae_comm (p := fun ω X => W ξ (ω, X) = W ζ (ω, X))
      (measurableSet_eq_fun (hw ξ hξ) (hw ζ hζ))).2
    exact Eventually.of_forall fun X => (h X).mono fun ω hω => by
      simp only [W, weight, hω]
  exact he.mono fun _ => lintegral_congr_ae

private theorem ae_height_eq_fixed (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hab : a + 2 ≤ b)
    (hξ : IsWhiteNoise l ξ P) (hζ : IsWhiteNoise l ζ P)
    {S : Set (ℝ × Plane)} (hS : Icc (a + 1) (b - 1) ×ˢ (univ : Set Plane) ⊆ S)
    (h : ∀ f : NoiseSpace l, (∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → f p = 0) →
      ξ f =ᵐ[P] ζ f)
    (x y : Plane) :
    ∀ᵐ ω ∂P, twoEndedHeight η d v ξ a b x y ω =
      twoEndedHeight η d v ζ a b x y ω := by
  have hCξ := ( Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ a b hab).1
  have hCζ := ( Foundations.twoEndedConvex η d v l hd hv hdl Ω P ζ hζ a b hab).1
  let J := Icc (a + 1) (b - 1) ∩ Icc a b
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have hb : Bornology.IsBounded J := (Metric.isBounded_Icc _ _).subset inter_subset_left
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hJS : J ×ˢ (univ : Set Plane) ⊆ S := fun p hp => hS ⟨hp.1.1, hp.2⟩
  have hprof (X : Path) : ξ (pathProfile η d v l J X) =ᵐ[P] ζ (pathProfile η d v l J X) :=
    h _ (profile_supported (η := η) hd hv hl hJ hb.measure_lt_top X hJS)
  have hm := ae_mass_eq (a := a) (b := b) hJ hb hd hv hl hξ hζ hprof x y
  filter_upwards [hm, hCξ, hCζ] with ω hm hωξ hωζ
  have he (χ : NoiseSpace l → Ω → ℝ) :
      twoEndedMass η d v χ a b x y ω =
         ∫⁻ X, ENNReal.ofReal (weight η d v χ J X ω) ∂bridge a b x y := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  rw [← he ξ, ← he ζ, hωξ x y, hωζ x y] at hm
  apply Real.exp_injective
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using congrArg ENNReal.toReal hm

omit [IsProbabilityMeasure P] in
private theorem ae_eq_continuous_plane
    {F G : Ω → (Plane × Plane) → ℝ}
    (hF : ∀ ω, Continuous (F ω)) (hG : ∀ ω, Continuous (G ω))
    (h : ∀ z, ∀ᵐ ω ∂P, F ω z = G ω z) :
    ∀ᵐ ω ∂P, ∀ z, F ω z = G ω z := by
  obtain ⟨D, hDc, -, hD⟩ := exists_countable_dense_subset (univ : Set (Plane × Plane))
  let : Countable D := hDc.to_subtype
  have he : ∀ᵐ ω ∂P, ∀ z : D, F ω z = G ω z := ae_all_iff.2 fun z => h z
  filter_upwards [he] with ω hω z
  exact closure_minimal (fun w hw => hω ⟨w, hw⟩)
    (isClosed_eq (hF ω) (hG ω)) (hD (mem_univ z))

/-- Two heights agree for all endpoints if the noises agree almost surely on every test
supported in the active times. -/
public theorem ae_height_eq_of_supported (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hab : a + 2 ≤ b)
    (hξ : IsWhiteNoise l ξ P) (hζ : IsWhiteNoise l ζ P)
    {S : Set (ℝ × Plane)} (hS : Icc (a + 1) (b - 1) ×ˢ (univ : Set Plane) ⊆ S)
    (h : ∀ f : NoiseSpace l, (∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → f p = 0) →
      ξ f =ᵐ[P] ζ f) :
    ∀ᵐ ω ∂P, ∀ x y, twoEndedHeight η d v ξ a b x y ω =
      twoEndedHeight η d v ζ a b x y ω := by
  have hCξ := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ a b hab
  have hCζ := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ζ hζ a b hab
  let F (ω : Ω) (z : Plane × Plane) := twoEndedHeight η d v ξ a b z.1 z.2 ω
  let G (ω : Ω) (z : Plane × Plane) := twoEndedHeight η d v ζ a b z.1 z.2 ω
  have hF : ∀ ω, Continuous (F ω) := hCξ.2.2.2
  have hG : ∀ ω, Continuous (G ω) := hCζ.2.2.2
  have hf (z : Plane × Plane) : ∀ᵐ ω ∂P, F ω z = G ω z :=
    ae_height_eq_fixed (η := η) hd hv hdl hab hξ hζ hS h z.1 z.2
  exact (ae_eq_continuous_plane hF hG hf).mono fun _ he x y => he (x, y)

end KPZ.PrescribedEnds
