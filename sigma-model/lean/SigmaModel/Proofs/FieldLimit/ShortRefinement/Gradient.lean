module

public import SigmaModel.Proofs.Mass.LocalDirection.Estimates
public import SigmaModel.Defs.FieldLimit.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! FieldShortRefinement, L8131–L8135.
The derivative energy of a sum of tests on disjoint microscopic cells. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal Matrix

noncomputable section

/-- Reading a family of coordinates as a continuous linear map. -/
@[expose] def readCLM {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (e : J → I) :
    (I → Amb n) →L[ℝ] (J → Amb n) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)

private theorem read_frame {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : J → I) (he : Function.Injective e) (q : Config I n) (j : J) (a : Fin n) :
    readCLM e (FormCalc.frame q (e j, a)) =
      FormCalc.frame (fun k => q (e k)) (j, a) := by
  classical
  funext k
  by_cases h : k = j
  · subst k
    simp [readCLM, FormCalc.frame, FormCalc.ambFrame, ambient]
  · have h' : e k ≠ e j := fun hh => h (he hh)
    simp [readCLM, FormCalc.frame, FormCalc.ambFrame, Pi.single, h, h']

private theorem read_frame_zero {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : J → I) (q : Config I n) (i : I) (a : Fin n) (h : i ∉ Set.range e) :
    readCLM e (FormCalc.frame q (i, a)) = 0 := by
  classical
  funext k
  have h' : e k ≠ i := fun hh => h ⟨k, hh⟩
  simp [readCLM, FormCalc.frame, FormCalc.ambFrame, Pi.single, h']

/-- The trace of the Gram of a scalar-weighted sum on disjoint coordinate
sets equals the corresponding sum of local squared Jacobian sizes. -/
theorem trace_disjoint_reads {I J Z : Type*} [Fintype I] [Fintype J]
    {n : ℕ} (D : Finset Z) (e : Z → J → I)
    (he : ∀ z ∈ D, Function.Injective (e z))
    (hd : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → Disjoint (Set.range (e z)) (Set.range (e w)))
    (y : (J → Amb n) → Amb n) (hy : Differentiable ℝ y)
    (v : Z → ℝ) (T : ℝ) (q : Config I n) :
    let G := fun x => ∑ z ∈ D, v z • y (readCLM (e z) x)
    (fieldGamma T G G q).trace =
      T * ∑ z ∈ D, (v z) ^ 2 *
        (MassLocalDirection.jacobianSize y (fun j => q (e z j))) ^ 2 := by
  classical
  dsimp only
  let d (z : Z) (a : I × Fin n) : Amb n :=
    v z • fderiv ℝ y (ambient (fun j => q (e z j))) (readCLM (e z) (FormCalc.frame q a))
  have hder (a : I × Fin n) :
      fderiv ℝ (fun x => ∑ z ∈ D, v z • y (readCLM (e z) x))
        (ambient q) (FormCalc.frame q a) = ∑ z ∈ D, d z a := by
    have hdiff (z : Z) : Differentiable ℝ (fun x => y (readCLM (e z) x)) :=
      hy.comp (readCLM (e z)).differentiable
    have hw (z : Z) : DifferentiableAt ℝ
        (fun x => v z • y (readCLM (e z) x)) (ambient q) := by
      change DifferentiableAt ℝ (v z • (fun x => y (readCLM (e z) x))) (ambient q)
      exact (hdiff z).differentiableAt.const_smul (v z)
    rw [fderiv_fun_sum (fun z _ => hw z), sum_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [fderiv_fun_const_smul (hdiff z).differentiableAt, smul_apply]
    change v z • fderiv ℝ (y ∘ readCLM (e z)) (ambient q) (FormCalc.frame q a) = _
    rw [fderiv_comp _ (hy _) (readCLM (e z)).differentiableAt,
      (readCLM (e z)).fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hzero (z : Z) (a : I × Fin n) (h : a.1 ∉ Set.range (e z)) : d z a = 0 := by
    dsimp only [d]
    rw [read_frame_zero _ _ _ _ h, map_zero, smul_zero]
  have hsq (a : I × Fin n) (b : Fin n) :
      ((∑ z ∈ D, d z a) b) ^ 2 = ∑ z ∈ D, ((d z a) b) ^ 2 := by
    by_cases hx : ∃ z ∈ D, a.1 ∈ Set.range (e z)
    · obtain ⟨z, hz, hza⟩ := hx
      have hz' (w : Z) (hw : w ∈ D) (h : w ≠ z) : d w a = 0 :=
        hzero w a (fun hwa => Set.disjoint_left.mp (hd w hw z hz h) hwa hza)
      rw [Finset.sum_eq_single z (fun w hw h => hz' w hw h) (fun h => (h hz).elim)]
      rw [Finset.sum_eq_single z (fun w hw h => by rw [hz' w hw h]; simp)
        (fun h => (h hz).elim)]
    · push Not at hx
      simp only [Finset.sum_eq_zero fun z hz => hzero z a (hx z hz)]
      rw [show (0 : Amb n) b ^ 2 = 0 by simp]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      rw [hzero z a (hx z hz)]
      simp
  have hlocal (z : Z) (hz : z ∈ D) (b : Fin n) :
      (∑ a : I × Fin n, ((d z a) b) ^ 2) =
      v z ^ 2 * ∑ a : J × Fin n, (mobJacobian y (fun j => q (e z j)) b a) ^ 2 := by
    let E : J × Fin n ↪ I × Fin n :=
      ⟨fun a => (e z a.1, a.2), fun a a' h =>
        Prod.ext (he z hz (congrArg Prod.fst h))
          (congrArg (fun a : I × Fin n => a.2) h)⟩
    have hmap : (∑ a ∈ Finset.univ.map E, ((d z a) b) ^ 2) =
        ∑ a : I × Fin n, ((d z a) b) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hh : a.1 ∉ Set.range (e z) := by
        rintro ⟨j, hj⟩
        exact ha (Finset.mem_map.mpr ⟨(j,a.2), Finset.mem_univ _, Prod.ext hj rfl⟩)
      rw [hzero z a hh]
      simp
    rw [← hmap, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (v z • fderiv ℝ y (ambient (fun j => q (e z j)))
      (readCLM (e z) (FormCalc.frame q (e z a.1, a.2)))) b ^ 2 = _
    rw [read_frame _ (he z hz), mobJacobian, Matrix.of_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
  simp only [fieldGamma, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, mobJacobian, Matrix.of_apply,
    ← Finset.mul_sum, ← pow_two, hder, hsq]
  congr 1
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := D)]
  apply Finset.sum_congr rfl
  intro z hz
  have hnon : 0 ≤ ∑ b : Fin n, ∑ a : J × Fin n,
      (mobJacobian y (fun j => q (e z j)) b a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [MassLocalDirection.jacobianSize, Real.sq_sqrt hnon]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => hlocal z hz b)

/-- The Lp trace estimate follows from the L(2p) size of each derivative. -/
theorem trace_disjoint_moment {I J Z : Type*} [Fintype I] [Fintype J]
    {n : ℕ} (D : Finset Z) (e : Z → J → I)
    (he : ∀ z ∈ D, Function.Injective (e z))
    (hd : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → Disjoint (Set.range (e z)) (Set.range (e w)))
    (y : (J → Amb n) → Amb n) (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (v : Z → ℝ) {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (μ : Measure (Config I n)) {p : ℝ} (hp : 1 ≤ p)
    (hm : ∀ z ∈ D, eLpNorm (fun q => MassLocalDirection.jacobianSize y
      (fun j => q (e z j))) (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal C) :
    let G := fun x => ∑ z ∈ D, v z • y (readCLM (e z) x)
    eLpNorm (fun q => (fieldGamma T G G q).trace) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (T * C ^ 2 * ∑ z ∈ D, v z ^ 2) := by
  dsimp only
  let F (z : Z) (q : Config I n) := MassLocalDirection.jacobianSize y (fun j => q (e z j))
  have hF (z : Z) : Continuous (F z) :=
    (MassLocalDirection.continuous_jacobianSize hy).comp
      (continuous_pi fun j => continuous_apply (e z j))
  have hsq (z : Z) (hz : z ∈ D) :
      eLpNorm (fun q => F z q ^ 2) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ 2) := by
    have h := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal p) (F z)
      (hF z).aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ENNReal.rpow_ofNat] at h
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ p), mul_comm p 2] at h
    rw [h, ENNReal.ofReal_pow hC]
    gcongr
    exact hm z hz
  have hterm (z : Z) (hz : z ∈ D) :
      eLpNorm (fun q => v z ^ 2 * F z q ^ 2) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (v z ^ 2 * C ^ 2) := by
    change eLpNorm ((v z ^ 2) • (fun q => F z q ^ 2)) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
    exact hsq z hz
  simp_rw [trace_disjoint_reads D e he hd y (hy.differentiable (by simp))]
  change eLpNorm (T • (fun q => ∑ z ∈ D, v z ^ 2 * F z q ^ 2)) _ _ ≤ _
  rw [mul_assoc, eLpNorm_const_smul, Real.enorm_of_nonneg hT, ENNReal.ofReal_mul hT]
  gcongr
  calc
    _ ≤ ∑ z ∈ D, eLpNorm (fun q => v z ^ 2 * F z q ^ 2) (ENNReal.ofReal p) μ := by
      have h := eLpNorm_sum_le (μ := μ) (f := fun z q => v z ^ 2 * F z q ^ 2)
        (s := D) (ENNReal.one_le_ofReal.mpr hp)
      convert h using 1
      · congr 1
        funext q
        simp
    _ ≤ ∑ z ∈ D, ENNReal.ofReal (v z ^ 2 * C ^ 2) :=
      Finset.sum_le_sum hterm
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_mul]
      congr 1
      ring

end
end SigmaModel.FieldShortRefinementAux
