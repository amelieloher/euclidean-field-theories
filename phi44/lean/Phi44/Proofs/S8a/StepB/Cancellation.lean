module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S7b.Mix.Reference
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.S7.RefChain.Chain
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Relabeling the Gaussian law and the averaged derivative tensors -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ContDiff

namespace Phi44.Proofs.StepB

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

private noncomputable def stepB_relabel (e : Equiv.Perm (TorusSite N)) :
    TorusField N →L[ℝ] TorusField N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

private theorem stepB_refLaw_relabel (e : Equiv.Perm (TorusSite N))
    (hC : (refCov b m N ν t).PosDef)
    (hrel : ∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y) :
    (refLaw b m N ν t).map (stepB_relabel e) = refLaw b m N ν t := by
  let A := refCov b m N ν t
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite N)) A
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).toContinuousLinearEquiv.toContinuousLinearMap
  have hL (z : EuclideanSpace ℝ (TorusSite N)) (i : TorusSite N) : (L z) i = z (e i) := rfl
  have hμ : μ.map L = μ := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [ContinuousLinearMap.integral_id_map]
      simp only [μ, integral_id_multivariateGaussian, map_zero]
      exact IsGaussian.integrable_id
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (TorusSite N) ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map]
      · have hb (i : TorusSite N) : (fun z : EuclideanSpace ℝ (TorusSite N) =>
            inner ℝ ((EuclideanSpace.basisFun (TorusSite N) ℝ).toBasis i) z) ∘ L =
            fun z => z (e i) := by
          ext z
          simp [PiLp.inner_apply, hL]
        rw [hb, hb, covariance_eval_multivariateGaussian hC.posSemidef,
          covarianceBilin_multivariateGaussian hC.posSemidef]
        simpa using hrel i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · fun_prop
      · exact IsGaussian.memLp_two_id
  have hof : Measurable (@WithLp.ofLp 2 (TorusField N)) := (PiLp.continuous_ofLp 2 _).measurable
  change (μ.map WithLp.ofLp).map (stepB_relabel e) = μ.map WithLp.ofLp
  rw [Measure.map_map (stepB_relabel e).continuous.measurable hof]
  conv_rhs => rw [← hμ]
  rw [Measure.map_map hof L.continuous.measurable]
  rfl

/-- An averaged derivative is invariant when the energy and Gaussian
covariance are invariant under the same relabeling of sites. -/
private theorem stepB_avg_relabel (e : Equiv.Perm (TorusSite N)) {k : ℕ}
    {H : TorusField N → ℝ} (hH : ContDiff ℝ k H)
    (hs : ∀ z, H (fun x => z (e x)) = H z)
    (hC : (refCov b m N ν t).PosDef)
    (hrel : ∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y)
    (xs : Fin k → TorusSite N) :
    refAvgDeriv b m N ν t k H (fun i => e (xs i)) = refAvgDeriv b m N ν t k H xs := by
  classical
  let L := stepB_relabel e
  have he : H ∘ L = H := funext hs
  have hb (u : TorusSite N) : L (Pi.single (e u) 1) = Pi.single u 1 := by
    ext x
    change (Pi.single (e u) 1 : TorusField N) (e x) = (Pi.single u 1 : TorusField N) x
    simp [Pi.single_apply]
  have hpoint (z : TorusField N) :
      derivEntry k H z (fun i => e (xs i)) = derivEntry k H (L z) xs := by
    have hd := L.iteratedFDeriv_comp_right hH (x := z) (i := k) le_rfl
    rw [he] at hd
    unfold derivEntry
    rw [hd]
    change iteratedFDeriv ℝ k H (L z) (fun i => L (Pi.single (e (xs i)) 1)) = _
    simp only [hb]
  unfold refAvgDeriv
  simp_rw [hpoint]
  have hmeas : AEStronglyMeasurable (fun z => derivEntry k H z xs)
      ((refLaw b m N ν t).map L) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ
      (fun i => Pi.single (xs i) 1)).continuous.comp
      (hH.continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
  rw [← integral_map L.continuous.measurable.aemeasurable hmeas, stepB_refLaw_relabel e hC hrel]

/-- Covariance and the two quadratic coordinate kernels commute with
translations on the torus. -/
private theorem stepB_translation (hC : (refCov b m N ν t).PosDef) (a : TorusSite N) :
    let e := Equiv.addRight a
    (∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y) ∧
    (∀ x y, (refCov b m N ν t)⁻¹ (e x) (e y) = (refCov b m N ν t)⁻¹ x y) ∧
    (∀ x y, refInvDerivT b m N ν t (e x) (e y) = refInvDerivT b m N ν t x y) := by
  intro e
  have hInv (u : ℝ) : ((refCov b m N ν u)⁻¹).submatrix e e = (refCov b m N ν u)⁻¹ := by
    ext x y
    exact mix_refPrecision_isConvolution b m ν u a x y
  have hCov : (refCov b m N ν t).submatrix e e = refCov b m N ν t := by
    have h := congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A⁻¹) (hInv t)
    rw [← inv_submatrix_equiv,
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hC.submatrix e.injective).isUnit),
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC.isUnit)] at h
    exact h
  refine ⟨fun x y => congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y) hCov,
    fun x y => mix_refPrecision_isConvolution b m ν t a x y, fun x y => ?_⟩
  change deriv (fun u => (refCov b m N ν u)⁻¹ (e x) (e y)) t =
    deriv (fun u => (refCov b m N ν u)⁻¹ x y) t
  exact congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun u =>
    mix_refPrecision_isConvolution b m ν u a x y)

private theorem profile_scale_add (s : ℕ) (x y : TorusSite N) :
    scaleSite s (x + y) = scaleSite s x + scaleSite s y := by
  ext i
  change (((x i + y i).val * s : ℕ) : ZMod (s * N)) =
    (((x i).val * s : ℕ) : ZMod (s * N)) + (((y i).val * s : ℕ) : ZMod (s * N))
  rw [← Nat.cast_add, ← Nat.add_mul, ZMod.val_add, ZMod.natCast_eq_natCast_iff]
  change ((x i).val + (y i).val) % N * s % (s * N) =
    ((x i).val + (y i).val) * s % (s * N)
  rw [Nat.mul_comm s N, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]

private theorem mean_translation (hm : 0 < ν) (ht : 0 < t) (a : TorusSite N)
    (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
    condMean b 0 m N ν t (x + scaleSite (b ^ m) a) (y + a) = condMean b 0 m N ν t x y := by
  let s := b ^ m
  let e := Equiv.addRight a
  let f := Equiv.addRight (scaleSite s a)
  let u := t / ((b : ℝ)^m)^2
  let C := refCov b 0 (s * N) ν u
  let A := (refCov b m N ν t)⁻¹
  let T := blockAvg s N
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos ht (pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _)
  have hCpos : C.PosDef := (referenceMatricesPosDef (s * N)).2 b 0 ν u hm hu |>.2
  have hApos := (referenceMatricesPosDef N).2 b m ν t hm ht |>.2
  have hC : C.submatrix f f = C := by
    ext x y
    exact (stepB_translation hCpos (scaleSite s a)).1 x y
  have hA : A.submatrix e e = A := by
    ext x y
    exact (stepB_translation hApos a).2.1 x y
  have hT : T.submatrix e f = T := by
    ext y x
    have hd : torusDistInf (x + scaleSite s a) (scaleSite s (y + a)) =
        torusDistInf x (scaleSite s y) := by
      rw [profile_scale_add]
      simp only [torusDistInf, cdist, Pi.add_apply, add_sub_add_right_eq_sub]
    simp only [T, submatrix_apply, Equiv.coe_addRight, blockAvg, of_apply, inBlock, hd, e, f]
  have hTt : Tᵀ.submatrix f e = Tᵀ := congrArg transpose hT
  have hh : (C * Tᵀ * A).submatrix f e = C * Tᵀ * A := by
    rw [← submatrix_mul_equiv _ _ f e e, ← submatrix_mul_equiv _ _ f f e, hC, hTt, hA]
  exact congrArg (fun M : Matrix (TorusSite (s * N)) (TorusSite N) ℝ => M x y) hh

/-- Translating the four arguments of the reference profile translates
the summation site on the fine torus. -/
private theorem stepB_quarticProfile_translation (hν : 0 < ν) (ht : 0 < t) :
    TensorTranslationInvariant (quarticProfile b m N ν t) := by
  intro a xs
  change (∑ x : TorusSite (b^m * N), ∏ i : Fin 4, condMean b 0 m N ν t x (xs i + a)) =
    ∑ x : TorusSite (b^m * N), ∏ i : Fin 4, condMean b 0 m N ν t x (xs i)
  rw [← Equiv.sum_comp (Equiv.addRight (scaleSite (b^m) a))
    (fun x => ∏ i, condMean b 0 m N ν t x (xs i + a))]
  exact sum_congr rfl fun x _ => prod_congr rfl fun i _ =>
    mean_translation hν ht a x (xs i)

/-- The normalized quartic remainder has zero total and the translation
invariance used by the order-four improvement in Lemma 8.9 (i). -/
public theorem stepB_coordF4_properties {θ r g : ℝ} {H : TorusField N → ℝ}
    (hc : IsCoords b m N θ t H ν r g) (hC : (refCov b m N ν t).PosDef) :
    TensorTranslationInvariant (coordF4 b m N t H ν g) ∧
      tensorTotal (coordF4 b m N t H ν g) = 0 := by
  constructor
  · intro a xs
    have hh : ContDiff ℝ 4 H := hc.1.2.2.1.of_le (by norm_num)
    have h := stepB_avg_relabel (Equiv.addRight a) hh (hc.1.2.2.2.2.1.1 a) hC
      (stepB_translation hC a).1 xs
    have hp := stepB_quarticProfile_translation (b := b) (m := m) (N := N)
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hc.2.1.1) hc.1.1.1 a xs
    simp only [Equiv.coe_addRight] at h
    simp only [coordF4, h, hp]
  · have hg := hc.2.2.2.2.2.2
    simpa only [coordF4, tensorTotal, sum_sub_distrib, ← mul_sum] using sub_eq_zero.mpr hg.symm

private theorem stepB_const_of_conv {L : ℕ} [NeZero L]
    {F : Matrix (TorusSite L) (TorusSite L) ℝ} (hF : MatrixTranslationInvariant F) :
    F *ᵥ (fun _ => 1) = fun _ => matrixTotal F := by
  funext x
  simp only [Matrix.mulVec, dotProduct, mul_one, matrixTotal]
  calc
    _ = ∑ y, F x (y + x) := (Equiv.sum_comp (Equiv.addRight x) (F x)).symm
    _ = _ := Finset.sum_congr rfl fun y _ => by simpa only [zero_add] using hF x 0 y

private theorem stepB_refJ_const (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hT : matrixTotal (refCov b m (b * N) ν t)⁻¹ ≠ 0) :
    ∃ c : ℝ, refJ b m N ν t *ᵥ (fun _ => 1) = fun _ => c := by
  let C := refCov b m (b * N) ν t
  let D := refCov b (m + 1) N ν ((b : ℝ)^2 * t)
  let c := matrixTotal C⁻¹
  let d := matrixTotal D⁻¹
  have hC := ((referenceMatricesPosDef (b * N)).2 b m ν t hν ht).2
  have hc : C⁻¹ *ᵥ (fun _ => 1) = fun _ => c :=
    stepB_const_of_conv (mix_refPrecision_isConvolution b m ν t)
  have hd : D⁻¹ *ᵥ (fun _ => 1) = fun _ => d :=
    stepB_const_of_conv (mix_refPrecision_isConvolution b (m + 1) ν ((b : ℝ)^2 * t))
  have hC₁ : C *ᵥ (fun _ => 1) = fun _ => c⁻¹ := by
    have hh := congrArg (fun v => C *ᵥ v) hc
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),
      Matrix.one_mulVec] at hh
    have he : (fun _ : TorusSite (b * N) => c) = c • fun _ => (1 : ℝ) := by ext; simp
    rw [he, Matrix.mulVec_smul] at hh
    calc
      _ = c⁻¹ • (c • (C *ᵥ fun _ => 1)) := by
        rw [smul_smul, inv_mul_cancel₀ (show c ≠ 0 from hT), one_smul]
      _ = _ := by rw [← hh]; funext x; simp
  have hB := blockAvg_transpose_const
    (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) b N hodd
  have hJ := ((referenceChain_of referenceMatricesPosDef blockAvgMulTranspose) b hodd N m ν t hν ht).2.2
  refine ⟨d * ((b : ℝ)^3)⁻¹ * c⁻¹, ?_⟩
  rw [hJ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd]
  have hconst {L : ℕ} [NeZero L] (a : ℝ) : (fun _ : TorusSite L => a) = a • fun _ => (1 : ℝ) := by ext; simp
  rw [hconst d, Matrix.mulVec_smul, hB, hconst ((b : ℝ)^3)⁻¹, smul_smul, Matrix.mulVec_smul, hC₁]
  rfl

private theorem stepB_row_total_zero {L : ℕ} [NeZero L] (F : (Fin 4 → TorusSite L) → ℝ)
    (hF : TensorTranslationInvariant F) (hzero : tensorTotal F = 0) (x : TorusSite L) :
    ∑ ys : Fin 3 → TorusSite L, F (Fin.cons x ys) = 0 := by
  let e : (Fin 3 → TorusSite L) ≃ (Fin 3 → TorusSite L) :=
    Equiv.addRight (fun _ => x)
  rw [← e.sum_comp]
  calc
    _ = tensorTotal F := by
      unfold tensorTotal
      exact sum_congr rfl fun ys _ => by
        convert hF x (Fin.cons 0 ys) using 2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · rfl
    _ = _ := hzero



private theorem sum_contraction {L : ℕ} [NeZero L]
    (J : Matrix (TorusSite L) (TorusSite N) ℝ) (c : ℝ)
    (hrow : ∀ x, ∑ y, J x y = c)
    (F : (Fin 4 → TorusSite L) → ℝ)
    (hzero : ∀ x, ∑ ys : Fin 3 → TorusSite L, F (Fin.cons x ys) = 0) :
    (∑ ys : Fin 3 → TorusSite N, ∑ xs : Fin 4 → TorusSite L,
      F xs * ∏ i : Fin 4, J (xs i) (Fin.cons (α := fun _ : Fin 4 => TorusSite N) 0 ys i)) = 0 := by
  classical
  rw [sum_comm]
  have hs (xs : Fin 4 → TorusSite L) :
      (∑ ys : Fin 3 → TorusSite N, F xs * ∏ i : Fin 4, J (xs i) (Fin.cons (α := fun _ : Fin 4 => TorusSite N) 0 ys i)) =
        F xs * (J (xs 0) 0 * c ^ 3) := by
    have hh (ys : Fin 3 → TorusSite N) :
        (∏ i : Fin 4, J (xs i) (Fin.cons (α := fun _ : Fin 4 => TorusSite N) 0 ys i)) =
          J (xs 0) 0 * ∏ i : Fin 3, J (xs i.succ) (ys i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [hh, ← mul_sum]
    rw [← Fintype.prod_sum (f := fun i : Fin 3 => fun y => J (xs i.succ) y)]
    simp only [hrow, prod_const, card_univ, Fintype.card_fin]
  simp only [hs]
  rw [← (Fin.consEquiv (fun _ : Fin 4 => TorusSite L)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, ← sum_mul]
  exact sum_eq_zero fun x _ => by
    change (∑ ys : Fin 3 → TorusSite L, F (Fin.cons x ys)) * (J x 0 * c ^ 3) = 0
    rw [hzero x, zero_mul]

/-- Summing the last three output legs contracts them against constant fields.
The input tensor has zero total with any first leg fixed. -/
public theorem contract_total_zero (ho : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hT : matrixTotal (refCov b m (b * N) ν t)⁻¹ ≠ 0)
    {F : (Fin 4 → TorusSite (b * N)) → ℝ}
    (hF : TensorTranslationInvariant F) (hF₀ : tensorTotal F = 0) :
    tensorTotal (contractJ b m N ν t F) = 0 := by
  let J := refJ b m N ν t
  obtain ⟨c, hc⟩ := stepB_refJ_const ho hν ht hT
  have hrow x : ∑ y, J x y = c := by
    simpa only [J, Matrix.mulVec, dotProduct, mul_one] using congrFun hc x
  exact sum_contraction J c hrow F (stepB_row_total_zero F hF hF₀)

end Phi44.Proofs.StepB
