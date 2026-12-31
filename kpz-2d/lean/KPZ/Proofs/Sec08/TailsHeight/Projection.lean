module

public import KPZ.Defs.Noise
public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Gaussian.NoiseCoordinates
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Finite Gaussian projections of the weights

The projected evaluations in Step 3 of the proof of Lemma 8.2 are linear functions
of independent standard normal coordinates. Use finite spans of a dense
sequence so their projections converge on every test.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace KPZ.TailsHeight

/-- Finite spans exhausting a dense linear subspace of the noise space. -/
public noncomputable def testSpan (l : ℝ≥0∞) (n : ℕ) : Submodule ℝ (NoiseSpace l) :=
  Submodule.span ℝ ((Finset.range n).image (Foundations.Law.dense l) : Set (NoiseSpace l))

public instance finiteDimensional_testSpan (l : ℝ≥0∞) (n : ℕ) :
    FiniteDimensional ℝ (testSpan l n) := by
  unfold testSpan
  infer_instance

/-- The projections onto the finite spans converge strongly to the identity. -/
public theorem testSpan_tendsto (l : ℝ≥0∞) (h : NoiseSpace l) :
    Tendsto (fun n => (testSpan l n).starProjection h) atTop (𝓝 h) := by
  refine Submodule.starProjection_tendsto_self (testSpan l) (fun n m hnm => ?_) h ?_
  · unfold testSpan
    apply Submodule.span_mono
    exact Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hnm))
  · intro x _
    have hd : range (Foundations.Law.dense l) ⊆ ↑(⨆ n, testSpan l n) := by
      rintro _ ⟨i, rfl⟩
      apply (le_iSup (testSpan l) (i + 1))
      unfold testSpan
      exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))))
    have hx := (Foundations.Law.denseRange_dense l) x
    change x ∈ (↑(⨆ n, testSpan l n).topologicalClosure : Set (NoiseSpace l))
    rw [Submodule.topologicalClosure_coe]
    exact closure_mono hd hx

private theorem ae_eval_sum {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {ι : Type*} (s : Finset ι) (e : ι → NoiseSpace l) (w : ι → ℝ) :
    ξ (∑ i ∈ s, w i • e i) =ᵐ[P] fun ω => ∑ i ∈ s, w i * ξ (e i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := hξ.ae_eval_smul_add 1 0 0
    simp only [smul_zero, add_zero, one_mul] at h
    filter_upwards [h] with ω hω
    linarith only [hω]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := hξ.ae_eval_smul_add (w i) (e i) (∑ j ∈ s, w j • e j)
    filter_upwards [h, ih] with ω hw hω
    rw [hw, hω]

/-- The white-noise evaluation of a projection is the dot product with its coordinates. -/
public theorem ae_eval_projection {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (U : Submodule ℝ (NoiseSpace l)) [U.HasOrthogonalProjection] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ U) (x : NoiseSpace l) :
    ξ (U.starProjection x) =ᵐ[P] fun ω => ∑ i, ⟪(b i : NoiseSpace l), x⟫_ℝ * ξ (b i) ω := by
  have he : U.starProjection x = ∑ i, ⟪(b i : NoiseSpace l), x⟫_ℝ • (b i : NoiseSpace l) := by
    change (↑(U.orthogonalProjectionOnto x) : NoiseSpace l) = _
    rw [b.orthogonalProjectionOnto_apply_eq_sum]
    exact map_sum U.subtype _ _
  rw [he]
  exact ae_eval_sum hξ Finset.univ _ _

/-- The finite orthonormal coordinates have the product standard Gaussian law. -/
public theorem map_orthonormal_noise {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {n : ℕ} (e : Fin n → NoiseSpace l)
    (he : Orthonormal ℝ e) :
    P.map (fun ω i => ξ (e i) ω) = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  obtain ⟨hind, hmap⟩ := (Foundations.noiseCoordinates l Ω P ξ hξ).1 e
    (fun _ _ hij => he.2 hij)
  rw [hind.map_fun_eq_pi_map (fun _ => hξ.measurable_uncurry.of_uncurry_left.aemeasurable)]
  congr 1
  funext i
  have hi : ‖e i‖₊ = 1 := NNReal.eq (he.1 i)
  simpa only [hi, one_pow] using hmap i

end KPZ.TailsHeight
