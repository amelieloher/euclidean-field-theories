module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.PathMoments
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeIntegral

/-!
# Linearity and time integration of path tests

The product of path weights is genuinely integrable whenever the pointwise
linearity or Fubini formula is used.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

omit [MeasurableSpace Ω] in
public theorem test_sub {Λ : Measure (Fin n → Path)} {t : ℝ} {ω : Ω}
    {G H : (Fin n → Path) → ℝ} {B : ℝ}
    (hi : Integrable (fun X => tupleWeight η d v ξ t X ω) Λ)
    (hG : Measurable G) (hH : Measurable H) (hGb : ∀ X, ‖G X‖ ≤ B) (hHb : ∀ X, ‖H X‖ ≤ B) :
    testAt η d v ξ t Λ (fun X => G X - H X) ω =
      testAt η d v ξ t Λ G ω - testAt η d v ξ t Λ H ω := by
  simp only [testAt, sub_mul]
  exact integral_sub (test_integrand_integrable hi hG hGb) (test_integrand_integrable hi hH hHb)

omit [MeasurableSpace Ω] in
public theorem test_time_integral {Λ : Measure (Fin n → Path)} [IsFiniteMeasure Λ]
    {u s t : ℝ} (hst : s ≤ t) {ω : Ω}
    (hi : Integrable (fun X => tupleWeight η d v ξ u X ω) Λ)
    {G : ℝ → (Fin n → Path) → ℝ} (hG : Measurable (Function.uncurry G)) {C : ℝ}
    (hC : ∀ r ∈ Ioc s t, ∀ X, ‖G r X‖ ≤ C) :
    testAt η d v ξ u Λ (fun X => ∫ r in s..t, G r X) ω =
      ∫ r in s..t, testAt η d v ξ u Λ (G r) ω := by
  let R : Measure ℝ := volume.restrict (Ioc s t)
  let W (X : Fin n → Path) := tupleWeight η d v ξ u X ω
  let f (p : ℝ × (Fin n → Path)) := G p.1 p.2 * W p.2
  have hm : AEStronglyMeasurable f (R.prod Λ) :=
    hG.aestronglyMeasurable.mul (hi.aestronglyMeasurable.comp_snd)
  have hI : Integrable f (R.prod Λ) := by
    have hprod : Integrable (fun p : ℝ × (Fin n → Path) => C * W p.2) (R.prod Λ) :=
      (hi.const_mul C).comp_snd R
    refine hprod.mono' hm ?_
    have hR : ∀ᵐ r ∂R, r ∈ Ioc s t := ae_restrict_mem measurableSet_Ioc
    have hR' : ∀ᵐ p ∂R.prod Λ, p.1 ∈ Ioc s t :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
        (hR.mono fun _ hr => ae_of_all _ fun _ => hr)
    filter_upwards [hR'] with p hp
    dsimp only [f]
    rw [norm_mul]
    change ‖G p.1 p.2‖ * ‖W p.2‖ ≤ C * W p.2
    have hw : 0 ≤ W p.2 := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    rw [Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hC p.1 hp p.2) hw
  rw [intervalIntegral.integral_of_le hst]
  simp_rw [intervalIntegral.integral_of_le hst]
  change (∫ X, (∫ r, G r X ∂R) * W X ∂Λ) = ∫ r, ∫ X, f (r, X) ∂Λ ∂R
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap hI).symm

public theorem test_memLp (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {t p : ℝ}
    (ht : 0 ≤ t) (hp : 1 ≤ p) {G : (Fin n → Path) → ℝ} {C : ℝ}
    (hG : Measurable G) (hC : 0 ≤ C) (hGb : ∀ X, ‖G X‖ ≤ C) :
    MemLp (testAt η d v ξ t Λ G) (ENNReal.ofReal p) P := by
  have hf := (test_moment_family (η := η) (I := Unit) hξ hd hv hdl Λ ht
    (s := fun _ => t) (t := fun _ => t) (fun _ => ht) (fun _ => le_rfl) (fun _ => le_rfl)
    (G := fun _ => G) (fun _ => hG) (D := fun _ => C) (fun _ => hC) (fun _ => hGb)).1
  obtain ⟨K, hK⟩ := hf.2 p hp
  exact (hK ()).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

end KPZ.Foundations.InterpolationMain
