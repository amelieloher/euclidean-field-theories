module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Tests
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Appending path laws to a test

Push forward a product measure by tuple concatenation. Integrating out the
last path with a test independent of it multiplies the test by a mass.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

/-- The measurable equivalence between a tuple with one more coordinate and a tuple–path pair. -/
@[expose] public def appendPath : ((Fin n → Path) × Path) ≃ᵐ (Fin (n + 1) → Path) where
  toFun p := Fin.snoc p.1 p.2
  invFun X := (Fin.init X, X (Fin.last n))
  left_inv p := by simp
  right_inv X := Fin.snoc_init_self X
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun p : (Fin n → Path) × Path => Fin.snoc (α := fun _ => Path) p.1 p.2 i)
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using
        (measurable_snd : Measurable (Prod.snd : ((Fin n → Path) × Path) → Path))
    | cast j =>
      have hj : Measurable (fun X : Fin n → Path => X j) := measurable_pi_apply j
      simp only [Fin.snoc_castSucc]
      exact hj.comp measurable_fst
  measurable_invFun := (Measurable.of_eval fun i => measurable_pi_apply i.castSucc).prodMk
    (measurable_pi_apply (Fin.last n))

/-- The measure obtained by appending an independent path of law `μ` to a tuple. -/
@[expose] public noncomputable def appendLaw (Λ : Measure (Fin n → Path)) (μ : Measure Path) :
    Measure (Fin (n + 1) → Path) :=
  (Λ.prod μ).map appendPath

public instance (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    (μ : Measure Path) [IsFiniteMeasure μ] : IsFiniteMeasure (appendLaw Λ μ) :=
  Measure.isFiniteMeasure_map _ _

public theorem measurable_init : Measurable (Fin.init : (Fin (n + 1) → Path) → Fin n → Path) :=
  Measurable.of_eval fun i => measurable_pi_apply i.castSucc

public theorem test_append_integral (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    (μ : Measure Path) [IsFiniteMeasure μ] {t : ℝ} {ω : Ω}
    {G : (Fin (n + 1) → Path) → ℝ} {C : ℝ}
    (hG : Measurable G) (hC : ∀ X, ‖G X‖ ≤ C)
    (hΛ : Integrable (fun X => tupleWeight η d v ξ t X ω) Λ)
    (hμ : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) μ) :
    testAt η d v ξ t (appendLaw Λ μ) G ω =
      ∫ X, ∫ Y, G (Fin.snoc X Y) *
        (tupleWeight η d v ξ t X ω * weight η d v ξ (Icc 0 t) Y ω) ∂μ ∂Λ := by
  let W (X : Fin n → Path) := tupleWeight η d v ξ t X ω
  let w (Y : Path) := weight η d v ξ (Icc 0 t) Y ω
  let g (Z : Fin (n + 1) → Path) := G Z * tupleWeight η d v ξ t Z ω
  let f (p : (Fin n → Path) × Path) := G (appendPath p) * (W p.1 * w p.2)
  have he (p : (Fin n → Path) × Path) : g (appendPath p) = f p := by
    simp [g, f, W, w, tupleWeight, appendPath, Fin.prod_univ_castSucc]
  have hi : Integrable f (Λ.prod μ) := (hΛ.mul_prod hμ).bdd_mul
    (hG.comp appendPath.measurable).aestronglyMeasurable (ae_of_all _ fun p => hC _)
  have hmap : AEStronglyMeasurable g (appendLaw Λ μ) :=
    appendPath.measurableEmbedding.aestronglyMeasurable_map_iff.2
      (hi.aestronglyMeasurable.congr (ae_of_all _ fun p => (he p).symm))
  change ∫ Z, g Z ∂appendLaw Λ μ = _
  rw [appendLaw, integral_map appendPath.measurable.aemeasurable hmap,
    integral_congr_ae (ae_of_all _ he), integral_prod f hi]
  rfl

public theorem test_append_mass (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    (μ : Measure Path) [IsFiniteMeasure μ] {t : ℝ} {ω : Ω}
    {G : (Fin n → Path) → ℝ} {C : ℝ} (hG : Measurable G) (hC : ∀ X, ‖G X‖ ≤ C)
    (hΛ : Integrable (fun X => tupleWeight η d v ξ t X ω) Λ)
    (hμ : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) μ) :
    testAt η d v ξ t (appendLaw Λ μ) (G ∘ Fin.init) ω =
      testAt η d v ξ t Λ G ω * massAt η d v ξ t μ ω := by
  rw [test_append_integral Λ μ (hG.comp measurable_init) (fun X => hC (Fin.init X)) hΛ hμ]
  simp only [Function.comp_apply, Fin.init_snoc, ← mul_assoc, integral_const_mul,
    ← integral_mul_const, testAt, massAt, tupleWeight]

/-- Covariance within a path tuple. -/
@[expose] public noncomputable def tupleCovariance (c : Plane → ℝ) (r : ℝ)
    (X : Fin n → Path) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, c (X i r - X j r)

/-- Covariance between a tuple and the appended path. -/
@[expose] public noncomputable def appendCovariance (c : Plane → ℝ) (r : ℝ)
    (X : Fin n → Path) (Y : Path) : ℝ :=
  ∑ i, c (X i r - Y r)

public theorem tupleCovariance_snoc (c : Plane → ℝ) (r : ℝ) (X : Fin n → Path) (Y : Path) :
    tupleCovariance c r (Fin.snoc X Y) =
      tupleCovariance c r X + appendCovariance c r X Y := by
  have hsplit (i : Fin n) : Finset.Ioi i.castSucc =
      insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [Fin.castSucc_lt_last]
    | cast j =>
      simp only [Finset.mem_Ioi, Fin.castSucc_lt_castSucc_iff, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨a, ha, e⟩ => Fin.castSucc_injective _ e ▸ ha⟩
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j
    simp [Fin.le_last]
  simp only [tupleCovariance, appendCovariance, Fin.sum_univ_castSucc, hlast, Finset.sum_empty,
    add_zero, hsplit]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_insert, Finset.sum_map, add_comm]
  · simp
  · simp

/-- A product of two path laws viewed as a law on pairs of paths. -/
@[expose] public noncomputable def pairLaw (μ ν : Measure Path) : Measure (Fin 2 → Path) :=
  (μ.prod ν).map MeasurableEquiv.finTwoArrow.symm

public instance (μ ν : Measure Path) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (pairLaw μ ν) := Measure.isFiniteMeasure_map _ _

public theorem test_pairLaw (μ ν : Measure Path) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} {ω : Ω} {G : Path × Path → ℝ} {C : ℝ}
    (hG : Measurable G) (hC : ∀ X, ‖G X‖ ≤ C)
    (hμ : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) μ)
    (hν : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) ν) :
    testAt η d v ξ t (pairLaw μ ν) (G ∘ MeasurableEquiv.finTwoArrow) ω =
      ∫ X, ∫ Y, G (X, Y) * (weight η d v ξ (Icc 0 t) X ω *
        weight η d v ξ (Icc 0 t) Y ω) ∂ν ∂μ := by
  let w (Y : Path) := weight η d v ξ (Icc 0 t) Y ω
  let f (p : Path × Path) := G p * (w p.1 * w p.2)
  have hi : Integrable f (μ.prod ν) :=
    (hμ.mul_prod hν).bdd_mul hG.aestronglyMeasurable (ae_of_all _ hC)
  let e : (Fin 2 → Path) ≃ᵐ Path × Path := MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e.symm (μ.prod ν) (pairLaw μ ν) :=
    ⟨e.symm.measurable, rfl⟩
  have hpe : MeasurePreserving e (pairLaw μ ν) (μ.prod ν) := hp.symm
  have he (X : Fin 2 → Path) :
      G (e X) * tupleWeight η d v ξ t X ω = f (e X) := by
    simp [e, f, w, tupleWeight, Fin.prod_univ_two]
  change ∫ X, G (e X) * tupleWeight η d v ξ t X ω ∂pairLaw μ ν = _
  simp_rw [he]
  rw [hpe.integral_comp e.measurableEmbedding f, integral_prod f hi]

end KPZ.Foundations.InterpolationMain
