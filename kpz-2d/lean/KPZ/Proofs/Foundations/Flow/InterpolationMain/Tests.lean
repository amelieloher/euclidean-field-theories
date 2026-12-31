module

public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Adapted.WeightMoments
import KPZ.Proofs.Foundations.Flow.Adapted.IntegralMoments
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurable path-test integrals

The deterministic test parameter and the active time can vary separately.
The product of weights is integrable over the path law almost surely, which
allows linearity and bounded test multipliers for signed tests.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

/-- The product of weights on a path tuple. -/
@[expose] public noncomputable def tupleWeight (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (X : Fin n → Path) (ω : Ω) : ℝ :=
  ∏ i, weight η d v ξ (Icc 0 t) (X i) ω

public theorem measurable_tupleWeight {A : Type*} [MeasurableSpace A]
    (hw : Measurable (fun p : (ℝ × Path) × Ω =>
      weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    {t : A → ℝ} {X : A → Fin n → Path} {ω : A → Ω}
    (ht : Measurable t) (hX : Measurable X) (hω : Measurable ω) :
    Measurable (fun p => tupleWeight η d v ξ (t p) (X p) (ω p)) := by
  let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
  let f (i : Fin n) (p : A) := ((t p, X p i), ω p)
  have hf (i : Fin n) : Measurable (f i) :=
    (ht.prodMk ((measurable_pi_apply i).comp hX)).prodMk hω
  change Measurable (fun p => ∏ i, (W ∘ f i) p)
  exact Finset.measurable_prod (f := fun i => W ∘ f i) Finset.univ
    (fun i _ => hw.comp (hf i))

public theorem measurable_pathTest {A : Type*} [MeasurableSpace A]
    (hw : Measurable (fun p : (ℝ × Path) × Ω =>
      weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {t : A → ℝ} {ω : A → Ω} {G : A → (Fin n → Path) → ℝ}
    (ht : Measurable t) (hω : Measurable ω) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p => testAt η d v ξ (t p) Λ (G p) (ω p)) := by
  exact ((hG.mul (measurable_tupleWeight hw (ht.comp measurable_fst) measurable_snd
    (hω.comp measurable_fst))).stronglyMeasurable.integral_prod_right' (ν := Λ)).measurable

public theorem integrable_tupleWeight_prod
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : (Fin n → Path) × Ω => tupleWeight η d v ξ t p.1 p.2) (Λ.prod P) := by
  have hw := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  obtain ⟨C, _, hC⟩ := Adapted.uniform_product_weight_moments (η := η)
    hd hv ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) n (T := t) (p := 1) le_rfl
  exact Adapted.integrable_prod_of_uniform le_rfl ENNReal.ofReal_lt_top
    (measurable_tupleWeight hw measurable_const measurable_fst measurable_snd)
    (fun X => (hC P ξ hξ le_rfl X ht le_rfl le_rfl).1)

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
public theorem test_integrand_integrable {Λ : Measure (Fin n → Path)}
    {t : ℝ} {ω : Ω} {G : (Fin n → Path) → ℝ} {C : ℝ}
    (hi : Integrable (fun X => tupleWeight η d v ξ t X ω) Λ)
    (hG : Measurable G) (hC : ∀ X, ‖G X‖ ≤ C) :
    Integrable (fun X => G X * tupleWeight η d v ξ t X ω) Λ :=
  hi.bdd_mul hG.aestronglyMeasurable (ae_of_all _ hC)

omit [IsProbabilityMeasure P] in
/-- All path weights at time zero are simultaneously one almost surely. -/
public theorem weight_zero_ae (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) :
    ∀ᵐ ω ∂P, ∀ X, weight η d v ξ (Icc 0 0) X ω = 1 := by
  have he : Icc (0 : ℝ) 0 =ᵐ[volume] (∅ : Set ℝ) := by
    have hn : volume (Icc (0 : ℝ) 0) = 0 := by simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with r hr
    exact propext (iff_of_false hr (Set.notMem_empty _))
  have hzero : (fun ω => ξ 0 ω) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω hω
    simp only [one_smul, add_zero, one_mul] at hω
    linarith
  filter_upwards [hzero] with ω hω
  intro X
  rw [Additivity.weight_eq_of_ae η hd hv hl measurableSet_Icc MeasurableSet.empty
    measure_Icc_lt_top (by simp) he X ω, weight]
  have hp : pathProfile η d v l ∅ X = 0 := by
    have hf : pathProfileFun η d v l ∅ X = 0 := by
      funext p
      simp [pathProfileFun]
    simp [pathProfile, hf]
  simp [hp, hω]

end KPZ.Foundations.InterpolationMain
