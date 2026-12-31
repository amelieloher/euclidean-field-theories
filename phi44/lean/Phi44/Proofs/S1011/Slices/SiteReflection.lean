module

public import Phi44.Proofs.S1011.Slices.SiteFactor
public import Phi44.Proofs.S1011.Slices.ReflectionLimit
import Phi44.Proofs.S1011.Slices.Factorization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reflection through lattice sites in the critical state

The finite box calculation is Fubini with the plane spins fixed. Box
convergence with local moments passes the inequality and the reflection
symmetry to the critical two-point function (paper, lines 3147–3151).
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44.Proofs.Poisson

private theorem box_eventually (x : Site) : ∀ᶠ n in atTop, x ∈ box n := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i => (x i).natAbs)] with n hn
  rw [box, Fintype.mem_piFinset]
  intro i
  have hi : (x i).natAbs ≤ n :=
    (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans hn
  rw [Finset.mem_Icc]
  have hi' : |x i| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
  exact abs_le.mp hi'

private def boxWeight {i j : Fin 4} {n : ℕ} (g mass : ℝ) (p : BoxSplit i j n) : ℝ :=
  Real.exp (-(planeEnergy i j n mass g p.1 + halfEnergy i j n mass g p.1 p.2.1 +
    halfEnergy i j n mass g p.1 p.2.2))

private def assemble {i j : Fin 4} {n : ℕ} (p : BoxSplit i j n) : Field :=
  glue (box n) (boxSplitEquiv i j n p) 0

private theorem localEnergy_measurable (g m h : ℝ) (U : Finset Site) :
    Measurable (localEnergy g m h U) := by
  unfold localEnergy latticeGrad
  refine Finset.measurable_sum _ fun x _ => ?_
  have hgrad (y : Site) (k : Fin 4) :
      Measurable fun φ : Field => (φ (y + unitVec k) - φ y) ^ 2 / 2 := by fun_prop
  have hsum : Measurable (fun φ : Field => ∑ k,
      ((φ (x + unitVec k) - φ x) ^ 2 / 2 + if x - unitVec k ∈ U then 0
        else (φ (x - unitVec k + unitVec k) - φ (x - unitVec k)) ^ 2 / 2)) := by
    refine Finset.measurable_sum _ fun k _ => (hgrad x k).add ?_
    by_cases hk : x - unitVec k ∈ U
    · simpa only [ite_eq_left hk] using (measurable_const : Measurable fun _ : Field => (0 : ℝ))
    · simpa only [ite_eq_right hk] using hgrad (x - unitVec k) k
  exact ((hsum.add (by fun_prop)).add (by fun_prop)).sub (by fun_prop)

private theorem split_test {i j : Fin 4} {n : ℕ} {g mass : ℝ}
    (hprob : IsProbabilityMeasure (boxGibbs g mass n)) {F : Field → ℝ} (hF : Measurable F)
    (hi : Integrable F (boxGibbs g mass n)) :
    let Z := ∫⁻ z, boltzmannWeight g mass 0 (box n) 0 z
    Integrable (fun p : BoxSplit i j n => boxWeight g mass p * F (assemble p)) volume ∧
      (∫ φ, F φ ∂boxGibbs g mass n) =
        Z⁻¹.toReal * ∫ p : BoxSplit i j n, boxWeight g mass p * F (assemble p) := by
  let W := boltzmannWeight g mass 0 (box n) 0
  let Z := ∫⁻ z, W z
  let E (z : box n → ℝ) := glue (box n) z 0
  let B (z : box n → ℝ) := Real.exp (-localEnergy g mass 0 (box n) (E z))
  have hE : Measurable E := measurable_glue (box n) 0
  have hBm : Measurable B :=
    Real.measurable_exp.comp ((localEnergy_measurable g mass 0 (box n)).comp hE).neg
  have hWm : Measurable W := hBm.ennreal_ofReal
  have hnorm : Z⁻¹ * Z = 1 := by
    have h := hprob.measure_univ
    change (Z⁻¹ • (volume.withDensity W).map E) Set.univ = 1 at h
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hE MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← show
        (∫⁻ z, W z) = Z from rfl] using h
  have hZ₀ : Z ≠ 0 := by intro h; simp [h] at hnorm
  have hZtop : Z ≠ ∞ := by intro h; simp [h] at hnorm
  have hfinite : ∀ᵐ z ∂volume, W z < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change Integrable F (Z⁻¹ • (volume.withDensity W).map E) at hi
  have hi' := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hZtop)
    (ENNReal.inv_ne_top.mpr hZ₀)).mp hi
  have hFi := (integrable_map_measure hF.aestronglyMeasurable hE.aemeasurable).mp hi'
  have hBi := (integrable_withDensity_iff_integrable_smul' hWm hfinite).mp hFi
  have hW (z : box n → ℝ) : (W z).toReal = B z :=
    ENNReal.toReal_ofReal (Real.exp_nonneg _)
  have he (p : BoxSplit i j n) : B (boxSplitEquiv i j n p) = boxWeight g mass p := by
    unfold B E boxWeight
    rw [localEnergy_split]
  have hprod : Integrable (fun z => B z * F (E z)) volume := by
    simpa only [hW, smul_eq_mul, Function.comp_apply] using hBi
  constructor
  · have h := (boxSplit_measurePreserving i j n).integrable_comp_of_integrable hprod
    change Integrable (fun p => B (boxSplitEquiv i j n p) * F (E (boxSplitEquiv i j n p))) volume at h
    simpa only [he, E, assemble] using h
  · change (∫ φ, F φ ∂(Z⁻¹ • (volume.withDensity W).map E)) = _
    rw [integral_smul_measure, integral_map hE.aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hWm hfinite, smul_eq_mul]
    simp_rw [hW, smul_eq_mul]
    rw [← (boxSplit_measurePreserving i j n).integral_comp (boxSplitEquiv i j n).measurableEmbedding]
    simp only [he, E, assemble]
    rfl

private theorem box_site_product_nonneg {ι : Type*} [Fintype ι] {g mass : ℝ}
    (i j : Fin 4) (n : ℕ) (hprob : IsProbabilityMeasure (boxGibbs g mass n))
    (x : ι → Site) (v : ι → ℝ) (hx : ∀ a, x a ∈ box n)
    (hside : ∀ a, 0 ≤ siteLayer i j (x a))
    (hi : Integrable (fun φ => (∑ a, v a * φ (siteReflection i j (x a))) * (∑ a, v a * φ (x a)))
      (boxGibbs g mass n)) :
    0 ≤ ∫ φ, (∑ a, v a * φ (siteReflection i j (x a))) * (∑ a, v a * φ (x a))
      ∂boxGibbs g mass n := by
  classical
  let X (a : ι) : box n := ⟨x a, hx a⟩
  let test (z : SitePlane i j n → ℝ) (y : SiteHalf i j n → ℝ) :=
    ∑ a, v a * if h : siteLayer i j (x a) = 0 then z ⟨X a, h⟩
      else y ⟨X a, lt_of_le_of_ne (hside a) (Ne.symm h)⟩
  have hpos (p : BoxSplit i j n) :
      ∑ a, v a * assemble p (x a) = test p.1 p.2.1 := by
    apply sum_congr rfl
    intro a _
    congr 1
    have he : assemble p (x a) = boxSplitEquiv i j n p (X a) := by
      simp [assemble, glue, hx a, X]
    rw [he]
    split
    · rename_i h
      exact boxSplit_plane i j n p ⟨X a, h⟩
    · rename_i h
      exact boxSplit_positive i j n p ⟨X a, lt_of_le_of_ne (hside a) (Ne.symm h)⟩
  have href (p : BoxSplit i j n) :
      ∑ a, v a * assemble p (siteReflection i j (x a)) = test p.1 p.2.2 := by
    rw [← hpos (p.1, p.2.2, p.2.1)]
    refine sum_congr rfl fun a _ => ?_
    have he := siteReflection_mem_box i j (hx a)
    simp only [assemble, glue, hx a, he, dite_true]
    rw [boxSplit_swap]
  obtain ⟨hint, heq⟩ := split_test (i := i) (j := j) hprob (by fun_prop) hi
  rw [heq]
  apply mul_nonneg ENNReal.toReal_nonneg
  let f (z : SitePlane i j n → ℝ) (y : SiteHalf i j n → ℝ) :=
    Real.exp (-(planeEnergy i j n mass g z / 2 + halfEnergy i j n mass g z y)) * test z y
  have hfactor (p : BoxSplit i j n) :
      boxWeight g mass p *
        ((∑ a, v a * assemble p (siteReflection i j (x a))) * (∑ a, v a * assemble p (x a))) =
          f p.1 p.2.1 * f p.1 p.2.2 := by
    rw [href, hpos]
    unfold f boxWeight
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm (test _ p.2.2)]
    congr 2
    ring
  simp_rw [hfactor] at hint ⊢
  exact integral_reflected_product_nonneg _ _ f hint

/-- Site reflection positivity in the limit of zero-exterior boxes. -/
public theorem site_covariance_nonneg {g : ℝ} (hf : CriticalFieldDefined g)
    (ht : IsTranslationInvariant (criticalLaw g))
    (i j : Fin 4) {ι : Type*} [Fintype ι] (x : ι → Site) (v : ι → ℝ)
    (hx : ∀ a, 0 ≤ siteLayer i j (x a)) :
    0 ≤ ∑ a, ∑ b, (v a * v b) * twoPoint g (x b - siteReflection i j (x a)) := by
  classical
  let hm := hf.isFreeState.2
  apply reflection_limit hm ht (siteReflection i j ∘ x) x v
  have hi : ∀ᶠ n in atTop, ∀ a b,
      Integrable (fun φ => φ (siteReflection i j (x a)) * φ (x b)) (boxGibbs g (criticalMass g) n) :=
    eventually_all.2 fun a => eventually_all.2 fun b => (pair_limit hm _ _).2.1
  filter_upwards [eventually_all.2 (fun a => box_eventually (x a)), hi] with n hn hin
  apply box_site_product_nonneg i j n (hf.boxGibbs_isProbability _ _) x v hn hx
  have he (φ : Field) :
      (∑ a, v a * φ (siteReflection i j (x a))) * (∑ b, v b * φ (x b)) =
        ∑ a, ∑ b, (v a * v b) * (φ (siteReflection i j (x a)) * φ (x b)) := by
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp_rw [he]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hin a b).const_mul _

private theorem box_pair_reflected_eq {g mass : ℝ} (i j : Fin 4) (n : ℕ)
    (hprob : IsProbabilityMeasure (boxGibbs g mass n)) {x y : Site}
    (hx : x ∈ box n) (hy : y ∈ box n)
    (hi : Integrable (fun φ => φ x * φ y) (boxGibbs g mass n))
    (hiR : Integrable (fun φ => φ (siteReflection i j x) * φ (siteReflection i j y))
      (boxGibbs g mass n)) :
    (∫ φ, φ x * φ y ∂boxGibbs g mass n) =
      ∫ φ, φ (siteReflection i j x) * φ (siteReflection i j y) ∂boxGibbs g mass n := by
  obtain ⟨_, he⟩ := split_test (i := i) (j := j) hprob (by fun_prop) hi
  obtain ⟨_, heR⟩ := split_test (i := i) (j := j) hprob (by fun_prop) hiR
  rw [he, heR]
  congr 1
  let e : BoxSplit i j n ≃ᵐ BoxSplit i j n :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
  have heP : MeasurePreserving e volume volume := by
    exact (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  rw [← heP.integral_comp e.measurableEmbedding]
  apply integral_congr_ae (ae_of_all _ fun p => ?_)
  have ha (a : Site) (ha : a ∈ box n) : assemble (e p) a = assemble p (siteReflection i j a) := by
    have hr := siteReflection_mem_box i j ha
    simp only [assemble, glue, ha, hr, dite_true]
    exact boxSplit_swap i j n p ⟨a, ha⟩
  have hw : boxWeight g mass (e p) = boxWeight g mass p := by
    unfold boxWeight
    change Real.exp (-(planeEnergy i j n mass g p.1 + halfEnergy i j n mass g p.1 p.2.2 +
      halfEnergy i j n mass g p.1 p.2.1)) = _
    congr 1
    ring
  simp only [ha x hx, ha y hy, hw]

/-- Reflection invariance of the site two-point function, from invariance
of the box energy under swapping the half-box spin vectors. -/
public theorem twoPoint_site_reflect {g : ℝ} (hf : CriticalFieldDefined g)
    (i j : Fin 4) (x : Site) :
    twoPoint g (siteReflection i j x) = twoPoint g x := by
  have hzero : siteReflection i j 0 = 0 := by
    funext k
    simp [siteReflection]
  have h₁ := pair_limit hf.isFreeState.2 0 x
  have h₂ := pair_limit hf.isFreeState.2 (siteReflection i j 0) (siteReflection i j x)
  have he : (fun n => ∫ φ, φ 0 * φ x ∂boxGibbs g (criticalMass g) n) =ᶠ[atTop]
      fun n => ∫ φ, φ (siteReflection i j 0) * φ (siteReflection i j x) ∂boxGibbs g (criticalMass g) n := by
    filter_upwards [box_eventually 0, box_eventually x, h₁.2.1, h₂.2.1] with n h0 hx hn hn'
    exact box_pair_reflected_eq i j n (hf.boxGibbs_isProbability _ _) h0 hx hn hn'
  have hu := tendsto_nhds_unique (h₁.2.2.congr' he) h₂.2.2
  rw [hzero] at hu
  exact hu.symm

/-- Symmetry under reversal of the separation, from translation invariance. -/
public theorem twoPoint_neg {g : ℝ} (ht : IsTranslationInvariant (criticalLaw g)) (x : Site) :
    twoPoint g (-x) = twoPoint g x := by
  rw [← zero_sub x, ← spin_product_eq_twoPoint ht, twoPoint]
  simp only [mul_comm]

end Phi44.Proofs.Poisson
