module

public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Defs.S7.Energy
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S9.Flow.GibbsParts
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gaussian integration by parts with Wick products

The first and third coordinate derivatives of a score pair with the
linear and cubic Wick products of the precision field (paper line 2950).
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Matrix

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private noncomputable def precisionRow (A : Matrix X X ℝ) (i : X) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ j, A i j • ContinuousLinearMap.proj j

omit [DecidableEq X] in
private theorem precisionRow_apply (A : Matrix X X ℝ) (i : X) (z : X → ℝ) :
    precisionRow A i z = (A *ᵥ z) i := by
  simp only [precisionRow, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]

private theorem precisionRow_single (A : Matrix X X ℝ) (i j : X) :
    precisionRow A i (Pi.single j 1) = A i j := by
  simp only [precisionRow_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private noncomputable def quad (A : Matrix X X ℝ) (z : X → ℝ) :=
  1 / 2 * ∑ i, z i * precisionRow A i z

omit [DecidableEq X] in
private theorem quad_hasFDerivAt (A : Matrix X X ℝ) (z : X → ℝ) :
    HasFDerivAt (quad A) ((1 / 2 : ℝ) • ∑ i, (z i • precisionRow A i +
      precisionRow A i z • ContinuousLinearMap.proj i)) z := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (ContinuousLinearMap.proj i).hasFDerivAt.mul (precisionRow A i).hasFDerivAt).const_mul _

private theorem quad_partial (A : Matrix X X ℝ) (hA : A.IsSymm) (i : X) :
    sitePartial i (quad A) = precisionRow A i := by
  funext z
  rw [sitePartial, (quad_hasFDerivAt A z).fderiv]
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, precisionRow_single,
    ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs (j : X) : A j i = A i j := congrFun (congrFun hA i) j
  simp only [hs, precisionRow_apply, Matrix.mulVec, dotProduct, mul_comm (z _)]
  ring

private theorem sitePartial_mul {F G : (X → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : X) (z : X → ℝ) :
    sitePartial i (fun y => F y * G y) z =
      sitePartial i F z * G z + F z * sitePartial i G z := by
  rw [sitePartial, (HasFDerivAt.fun_mul (hF z).hasFDerivAt (hG z).hasFDerivAt).fderiv]
  simp only [sitePartial, add_apply, smul_apply, smul_eq_mul]
  ring

omit [DecidableEq X] in
private theorem quad_eq (A : Matrix X X ℝ) :
    quad A = fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z)) - (0 : X → ℝ) ⬝ᵥ z := by
  funext z
  simp only [quad, precisionRow_apply, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]

private theorem gaussian_transfer {A : Matrix X X ℝ} (hA : A.PosDef)
    {F G : (X → ℝ) → ℝ} (i : X)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFi : MemLp F 2 (gibbsLaw (quad A))) (hDi : MemLp (sitePartial i F) 2 (gibbsLaw (quad A)))
    (hGi : MemLp G 2 (gibbsLaw (quad A))) (hDGi : MemLp (sitePartial i G) 2 (gibbsLaw (quad A)))
    (hAGi : MemLp (fun z => precisionRow A i z * G z) 2 (gibbsLaw (quad A))) :
    (∫ z, sitePartial i F z * G z ∂gibbsLaw (quad A)) =
      ∫ z, F z * (precisionRow A i z * G z - sitePartial i G z) ∂gibbsLaw (quad A) := by
  have hd : HasGibbsDensity (quad A) := by
    rw [quad_eq]
    exact (gibbsLawQuadratic X A 0 hA).1
  have hsym : A.IsSymm := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq
  have hD₁ : Integrable (fun z => sitePartial i F z * G z) (gibbsLaw (quad A)) :=
    hDi.integrable_mul hGi
  have hD₂ : Integrable (fun z => F z * sitePartial i G z) (gibbsLaw (quad A)) :=
    hFi.integrable_mul hDGi
  have hS : Integrable (fun z => F z * (precisionRow A i z * G z)) (gibbsLaw (quad A)) :=
    hFi.integrable_mul hAGi
  let T : (X → ℝ) → ℝ := fun z => F z * G z
  have hD : sitePartial i T = fun z => sitePartial i F z * G z + F z * sitePartial i G z :=
    funext (sitePartial_mul hF hG i)
  have hscore : (fun z => sitePartial i (quad A) z * T z) =
      fun z => F z * (precisionRow A i z * G z) := by
    funext z
    rw [quad_partial A hsym]
    dsimp only [T]
    ring
  have h := criticalFlow_gibbsParts (F := T) i
    (fun z => (quad_hasFDerivAt A z).differentiableAt) hd
    (hF.mul hG) (hFi.integrable_mul hGi)
    (by rw [hD]; exact hD₁.add hD₂) (by rwa [hscore])
  rw [hD, hscore, integral_add hD₁ hD₂] at h
  simp_rw [mul_sub]
  rw [integral_sub hS hD₂]
  exact eq_sub_of_add_eq h

omit [Fintype X] in
private theorem sitePartial_const (i : X) (c : ℝ) :
    sitePartial i (fun _ : X → ℝ => c) = fun _ => 0 := by
  funext z
  simp only [sitePartial, fderiv_const_apply, zero_apply]

private theorem sitePartial_row (A : Matrix X X ℝ) (i j : X) :
    sitePartial i (precisionRow A j) = fun _ => A j i := by
  funext z
  rw [sitePartial, (precisionRow A j).hasFDerivAt.fderiv, precisionRow_single]

private theorem gaussian_quad_law (A : Matrix X X ℝ) (hA : A.PosDef) :
    gibbsLaw (quad A) = (multivariateGaussian 0 A⁻¹).map WithLp.ofLp := by
  rw [quad_eq]
  simpa only [Matrix.mulVec_zero, WithLp.toLp_zero] using (gibbsLawQuadratic X A 0 hA).2

private theorem gaussian_row_memLp {A : Matrix X X ℝ} (hA : A.PosDef)
    (i : X) (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (precisionRow A i) p (gibbsLaw (quad A)) := by
  rw [gaussian_quad_law A hA]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ)
  let L := (precisionRow A i).comp e.toContinuousLinearMap
  exact (memLp_map_measure_iff (precisionRow A i).continuous.aestronglyMeasurable
    e.continuous.measurable.aemeasurable).2 (IsGaussian.memLp_dual _ L p hp)

omit [Fintype X] [DecidableEq X] in
private theorem allMoments_mul {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℝ}
    (hf : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ)
    (hg : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp g p μ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (fun z => f z * g z) p μ := by
  have hp2 := ENNReal.mul_ne_top hp (show (2 : ℝ≥0∞) ≠ ⊤ from ENNReal.ofNat_ne_top)
  let : ENNReal.HolderTriple (p * 2) (p * 2) p :=
    ⟨by rw [ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inl hp),
      ← div_eq_mul_inv, ENNReal.add_halves]⟩
  exact (hf _ hp2).mul (hg _ hp2)

/-- The first Gaussian integration-by-parts identity of line 2950. -/
public theorem criticalFlow_gaussianParts_one {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : (X → ℝ) → ℝ} (i : X) (hF : Differentiable ℝ F)
    (hFi : MemLp F 2 ((multivariateGaussian 0 C).map WithLp.ofLp))
    (hDi : MemLp (sitePartial i F) 2 ((multivariateGaussian 0 C).map WithLp.ofLp)) :
    (∫ z, sitePartial i F z ∂(multivariateGaussian 0 C).map WithLp.ofLp) =
      ∫ z, F z * (C⁻¹ *ᵥ z) i ∂(multivariateGaussian 0 C).map WithLp.ofLp := by
  have hμ : gibbsLaw (quad C⁻¹) = (multivariateGaussian 0 C).map WithLp.ofLp := by
    rw [gaussian_quad_law _ hC.inv, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)]
  have : IsProbabilityMeasure (gibbsLaw (quad C⁻¹)) := by
    rw [hμ]
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← hμ] at hFi hDi ⊢
  simpa only [mul_one, sitePartial_const, sub_zero, precisionRow_apply] using
    gaussian_transfer hC.inv i hF (differentiable_const (1 : ℝ)) hFi hDi
      (memLp_const 1) (by rw [sitePartial_const]; exact memLp_const 0)
      (by simpa only [mul_one] using gaussian_row_memLp hC.inv i 2 ENNReal.ofNat_ne_top)

private theorem sitePartial_contDiff {F : (X → ℝ) → ℝ} {k n : ℕ∞ω}
    (hF : ContDiff ℝ n F) (hk : k + 1 ≤ n) (i : X) :
    ContDiff ℝ k (sitePartial i F) := by
  let L : ((X → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  exact L.contDiff.comp (hF.fderiv_right hk)

/-- The third Gaussian integration-by-parts identity of line 2950.
The three contractions use the covariance of the precision field. -/
public theorem criticalFlow_gaussianParts_three {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : (X → ℝ) → ℝ} (i j k : X) (hF : ContDiff ℝ 3 F)
    (hFi : MemLp F 2 ((multivariateGaussian 0 C).map WithLp.ofLp))
    (hDi : MemLp (sitePartial k F) 2 ((multivariateGaussian 0 C).map WithLp.ofLp))
    (hDDi : MemLp (sitePartial j (sitePartial k F)) 2 ((multivariateGaussian 0 C).map WithLp.ofLp))
    (hDDDi : MemLp (sitePartial i (sitePartial j (sitePartial k F))) 2
      ((multivariateGaussian 0 C).map WithLp.ofLp)) :
    (∫ z, sitePartial i (sitePartial j (sitePartial k F)) z
      ∂(multivariateGaussian 0 C).map WithLp.ofLp) =
      ∫ z, F z * ((C⁻¹ *ᵥ z) i * (C⁻¹ *ᵥ z) j * (C⁻¹ *ᵥ z) k
        - C⁻¹ i j * (C⁻¹ *ᵥ z) k - C⁻¹ i k * (C⁻¹ *ᵥ z) j
        - C⁻¹ j k * (C⁻¹ *ᵥ z) i) ∂(multivariateGaussian 0 C).map WithLp.ofLp := by
  let A := C⁻¹
  let μ := gibbsLaw (quad A)
  have hμ : μ = (multivariateGaussian 0 C).map WithLp.ofLp := by
    rw [show μ = gibbsLaw (quad A) from rfl, gaussian_quad_law _ hC.inv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)]
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← hμ] at hFi hDi hDDi hDDDi ⊢
  let L := precisionRow A
  have hL (x : X) (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (L x) p μ :=
    gaussian_row_memLp hC.inv x p hp
  have hFk := sitePartial_contDiff hF (k := 2) (by norm_num) k
  have hFjk := sitePartial_contDiff hFk (k := 1) (by norm_num) j
  let W₂ (z : X → ℝ) := L i z * L j z - A i j
  have hW₂ : Differentiable ℝ W₂ :=
    ((L i).differentiable.mul (L j).differentiable).sub (differentiable_const _)
  have hW₂int (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp W₂ p μ :=
    (allMoments_mul (hL i) (hL j) p hp).sub (memLp_const (A i j))
  have hW₂der : sitePartial k W₂ = fun z => A i k * L j z + A j k * L i z := by
    funext z
    have hm := sitePartial_mul (L i).differentiable (L j).differentiable k z
    change sitePartial k (fun y => L i y * L j y - A i j) z = _
    rw [sitePartial, fderiv_fun_sub (((L i).differentiable z).fun_mul ((L j).differentiable z))
      (differentiableAt_const _), fderiv_const_apply, sub_zero]
    change sitePartial k (fun y => L i y * L j y) z = _
    rw [hm, show sitePartial k (L i) = _ from sitePartial_row A k i,
      show sitePartial k (L j) = _ from sitePartial_row A k j]
    ring
  have hp₁ := criticalFlow_gaussianParts_one hC i (hFjk.differentiable one_ne_zero)
    (by rwa [← hμ]) (by rwa [← hμ])
  rw [← hμ] at hp₁
  have hp₂ := gaussian_transfer (A := A) hC.inv (F := sitePartial k F) (G := L i) j
    (hFk.differentiable (by norm_num)) (L i).differentiable hDi hDDi (hL i 2 ENNReal.ofNat_ne_top)
    (by change MemLp (sitePartial j (precisionRow A i)) 2 μ; rw [sitePartial_row]; exact memLp_const _)
    (allMoments_mul (hL j) (hL i) 2 ENNReal.ofNat_ne_top)
  have hW₂derint : MemLp (sitePartial k W₂) 2 μ := by
    rw [hW₂der]
    exact ((hL j 2 ENNReal.ofNat_ne_top).const_mul (A i k)).add
      ((hL i 2 ENNReal.ofNat_ne_top).const_mul (A j k))
  have hp₃ := gaussian_transfer (A := A) hC.inv (F := F) (G := W₂) k
    (hF.differentiable (by norm_num)) hW₂ hFi hDi (hW₂int 2 ENNReal.ofNat_ne_top)
    hW₂derint (allMoments_mul (hL k) hW₂int 2 ENNReal.ofNat_ne_top)
  calc
    _ = ∫ z, sitePartial j (sitePartial k F) z * L i z ∂μ := by simpa only [L, precisionRow_apply, A] using hp₁
    _ = ∫ z, sitePartial k F z * W₂ z ∂μ := hp₂.trans (integral_congr_ae (ae_of_all _ fun z => by
      change sitePartial k F z * (L j z * L i z - sitePartial j (precisionRow A i) z) = _
      rw [sitePartial_row]
      dsimp only [W₂]
      ring))
    _ = _ := hp₃.trans (integral_congr_ae (ae_of_all _ fun z => by
      change F z * (L k z * W₂ z - sitePartial k W₂ z) = _
      rw [hW₂der]
      simp only [W₂, L, precisionRow_apply]
      ring))

private theorem derivEntry_cons {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    {k : ℕ} {n : ℕ∞ω} (hH : ContDiff ℝ n H) (hk : k < n)
    (i : TorusSite N) (xs : Fin k → TorusSite N) :
    (fun z => derivEntry (k + 1) H z (Fin.cons i xs)) =
      sitePartial i (fun z => derivEntry k H z xs) := by
  funext z
  rw [derivEntry, (hH.differentiable_iteratedFDeriv hk z).iteratedFDeriv_succ_apply_left']
  have he : Fin.tail (fun a => (Pi.single ((Fin.cons i xs : Fin (k + 1) → TorusSite N) a) 1 : TorusField N)) =
      fun a => Pi.single (xs a) 1 := by
    funext a
    simp only [Fin.tail, Fin.cons_succ]
  rw [he, Fin.cons_zero]
  rfl

private theorem derivEntry_one {N : ℕ} [NeZero N] (H : TorusField N → ℝ) (o : TorusSite N) :
    (fun z => derivEntry 1 H z (Fin.cons o Fin.elim0)) = sitePartial o H := by
  funext z
  rw [derivEntry, iteratedFDeriv_one_apply, Fin.cons_zero]
  rfl

private theorem bounded_memLp_two {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : Continuous F) (hBound : ∃ B, ∀ z, |F z| ≤ B) : MemLp F 2 μ := by
  obtain ⟨B, hB⟩ := hBound
  exact (memLp_const B).of_le hF.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using (hB z).trans (le_abs_self B))

/-- The averaged Hessian entry at level `m` is the reference pairing
of the energy score and a row of the precision applied to the field. -/
public theorem criticalFlow_refHessian_score {b m N : ℕ} [NeZero b] [NeZero N]
    {ν t : ℝ} (hC : (refCov b m N ν t).PosDef) {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (i o : TorusSite N)
    (hScore : MemLp (sitePartial o H) 2 (refLaw b m N ν t))
    (hBound : ∃ B, ∀ z, |hessian H z i o| ≤ B) :
    (∫ z, hessian H z i o ∂refLaw b m N ν t) =
      ∫ z, sitePartial o H z * ((refCov b m N ν t)⁻¹ *ᵥ z) i ∂refLaw b m N ν t := by
  have hm : (fun z => hessian H z i o) = sitePartial i (sitePartial o H) := by
    change (fun z => derivEntry 2 H z ![i, o]) = _
    rw [show (![i, o] : Fin 2 → TorusSite N) = Fin.cons i (Fin.cons o Fin.elim0) by
      ext a; fin_cases a <;> rfl]
    rw [derivEntry_cons hH (by norm_num), derivEntry_one]
  simp_rw [show ∀ z, hessian H z i o = sitePartial i (sitePartial o H) z from congrFun hm] at hBound ⊢
  let μ := refLaw b m N ν t
  have : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hD := sitePartial_contDiff hH (k := 1) (by norm_num) o
  have hD' := sitePartial_contDiff hD (k := 0) (by norm_num) i
  exact criticalFlow_gaussianParts_one hC i (hD.differentiable one_ne_zero) hScore
    (bounded_memLp_two μ hD'.continuous hBound)

/-- The averaged fourth-derivative entry in line 2950, using the cubic
Wick polynomial and only boundedness of the second through fourth
entries in the chosen directions. -/
public theorem criticalFlow_refFourth_score {b m N : ℕ} [NeZero b] [NeZero N]
    {ν t : ℝ} (hC : (refCov b m N ν t).PosDef) {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 4 H) (i j k o : TorusSite N)
    (hScore : MemLp (sitePartial o H) 2 (refLaw b m N ν t))
    (h₂ : ∃ B, ∀ z, |derivEntry 2 H z ![k, o]| ≤ B)
    (h₃ : ∃ B, ∀ z, |derivEntry 3 H z ![j, k, o]| ≤ B)
    (h₄ : ∃ B, ∀ z, |derivEntry 4 H z ![i, j, k, o]| ≤ B) :
    (∫ z, derivEntry 4 H z ![i, j, k, o] ∂refLaw b m N ν t) =
      let A := (refCov b m N ν t)⁻¹
      ∫ z, sitePartial o H z * ((A *ᵥ z) i * (A *ᵥ z) j * (A *ᵥ z) k
        - A i j * (A *ᵥ z) k - A i k * (A *ᵥ z) j - A j k * (A *ᵥ z) i) ∂refLaw b m N ν t := by
  let μ := refLaw b m N ν t
  have : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let F := sitePartial o H
  have hD₁ : (fun z => derivEntry 2 H z ![k, o]) = sitePartial k F := by
    rw [show (![k, o] : Fin 2 → TorusSite N) = Fin.cons k (Fin.cons o Fin.elim0) by
      ext a; fin_cases a <;> rfl, derivEntry_cons hH (by norm_num), derivEntry_one]
  have hD₂ : (fun z => derivEntry 3 H z ![j, k, o]) = sitePartial j (sitePartial k F) := by
    rw [show (![j, k, o] : Fin 3 → TorusSite N) = Fin.cons j ![k, o] by
      ext a; fin_cases a <;> rfl, derivEntry_cons hH (by norm_num), hD₁]
  have hD₃ : (fun z => derivEntry 4 H z ![i, j, k, o]) = sitePartial i (sitePartial j (sitePartial k F)) := by
    rw [show (![i, j, k, o] : Fin 4 → TorusSite N) = Fin.cons i ![j, k, o] by
      ext a; fin_cases a <;> rfl, derivEntry_cons hH (by norm_num), hD₂]
  simp_rw [congrFun hD₁] at h₂
  simp_rw [congrFun hD₂] at h₃
  simp_rw [congrFun hD₃] at h₄ ⊢
  have hF := sitePartial_contDiff hH (k := 3) (by norm_num) o
  have hFk := sitePartial_contDiff hF (k := 2) (by norm_num) k
  have hFjk := sitePartial_contDiff hFk (k := 1) (by norm_num) j
  have hFijk := sitePartial_contDiff hFjk (k := 0) (by norm_num) i
  exact criticalFlow_gaussianParts_three hC i j k hF hScore
    (bounded_memLp_two μ hFk.continuous h₂)
    (bounded_memLp_two μ hFjk.continuous h₃)
    (bounded_memLp_two μ hFijk.continuous h₄)

end Phi44.Proofs
