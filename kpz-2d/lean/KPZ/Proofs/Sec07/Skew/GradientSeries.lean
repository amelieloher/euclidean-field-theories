module

public import KPZ.Proofs.Foundations.LinearField.HeatSeries
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Termwise differentiation and multiplication for the gradient square in
Step 2 of the proof of Lemma 7.4. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations.LinearField

private noncomputable def characterFDeriv (k x : Plane) : Plane →L[ℝ] ℂ :=
  (character k x * Complex.I) • Complex.ofRealCLM.comp (innerSL ℝ k)

private theorem hasFDerivAt_character (k x : Plane) :
    HasFDerivAt (character k) (characterFDeriv k x) x := by
  let L : Plane →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ k)
  have h := (L.hasFDerivAt (x := x)).mul_const Complex.I
  change HasFDerivAt (fun y => Complex.exp (L y * Complex.I))
    ((Complex.exp (L x * Complex.I) * Complex.I) • L) x
  rw [mul_smul]
  exact h.cexp

private theorem norm_characterFDeriv_le (k x : Plane) : ‖characterFDeriv k x‖ ≤ ‖k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  simpa only [characterFDeriv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, coe_innerSL_apply, Complex.ofRealCLM_apply,
    norm_mul, norm_character, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    using abs_real_inner_le_norm k y

private theorem gradient_coordinate_hasSum
    {ι : Type*} {f : Plane → ℝ} (hf : Differentiable ℝ f) (k : ι → Plane) (c : ι → ℂ)
    (hc : Summable (fun m => ‖c m‖ * ‖k m‖))
    (hseries : ∀ x, HasSum (fun m => c m * character (k m) x) (f x : ℂ))
    (x : Plane) (i : Fin 2) :
    HasSum (fun m => c m * Complex.I * (k m i : ℂ) * character (k m) x)
      (gradient f x i : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  let D (m : ι) (x : Plane) := c m • characterFDeriv (k m) x
  have hd (m : ι) (x : Plane) : ‖D m x‖ ≤ ‖c m‖ * ‖k m‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    change ‖c m * characterFDeriv (k m) x y‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ y).trans
        (mul_le_mul_of_nonneg_right (norm_characterFDeriv_le _ _) (norm_nonneg _))) (norm_nonneg _)
  have hs := hasFDerivAt_tsum (f := fun m y => c m • character (k m) y) (f' := D) hc
    (fun m y => (hasFDerivAt_character (k m) y).const_smul (c m)) hd
    (hseries 0).summable x
  have he : (fun y => ∑' m, c m • character (k m) y) = fun y => (f y : ℂ) :=
    funext fun y => (hseries y).tsum_eq
  rw [he] at hs
  have hs' := Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  have hD : (∑' m, D m x) = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    hs.unique hs'
  have hsum : Summable (fun m => D m x) := .of_norm_bounded hc (fun m => hd m x)
  let eval := ContinuousLinearMap.apply ℝ ℂ b
  have h := eval.hasSum hsum.hasSum
  rw [hD] at h
  change HasSum (fun m => D m x b) (Complex.ofRealCLM (fderiv ℝ f x b)) at h
  rw [← inner_gradient_left, show ⟪gradient f x, b⟫_ℝ = gradient f x i from
    EuclideanSpace.inner_basisFun_real _ _ _] at h
  change HasSum (fun m => D m x b) (gradient f x i : ℂ) at h
  refine h.congr_fun (g := fun m => c m * Complex.I * (k m i : ℂ) * character (k m) x)
    fun m => ?_
  simp only [D, characterFDeriv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, coe_innerSL_apply, b,
    EuclideanSpace.inner_basisFun_real]
  ring

/-- The contribution of an ordered pair of modes to the gradient product. -/
@[expose] public noncomputable def gradientProductMode
    (k p : Plane) (c z : ℂ) : ℂ :=
  -(⟪k, p⟫_ℝ : ℂ) * c * z

private theorem norm_gradientProductMode_le (k p : Plane) (c z : ℂ) :
    ‖gradientProductMode k p c z‖ ≤ (‖c‖ * ‖k‖) * (‖z‖ * ‖p‖) := by
  simp only [gradientProductMode, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (‖k‖ * ‖p‖) * ‖c‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm k p) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The ordered mode pairs of the gradient product. For the square used in
the Duhamel term, both input series are the series of the same real field. -/
private theorem gradient_product_hasSum {ι κ : Type*} {f g : Plane → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (k : ι → Plane) (p : κ → Plane) (c : ι → ℂ) (z : κ → ℂ)
    (hc : Summable (fun m => ‖c m‖ * ‖k m‖)) (hz : Summable (fun n => ‖z n‖ * ‖p n‖))
    (hseries : ∀ x, HasSum (fun m => c m * character (k m) x) (f x : ℂ))
    (hseries' : ∀ x, HasSum (fun n => z n * character (p n) x) (g x : ℂ))
    (x : Plane) :
    HasSum (fun u : ι × κ => gradientProductMode (k u.1) (p u.2) (c u.1) (z u.2) *
      character (k u.1 + p u.2) x) (⟪gradient f x, gradient g x⟫_ℝ : ℂ) := by
  let A (i : Fin 2) (m : ι) := c m * Complex.I * (k m i : ℂ) * character (k m) x
  let B (i : Fin 2) (n : κ) := z n * Complex.I * (p n i : ℂ) * character (p n) x
  have ha (i : Fin 2) : Summable (fun m => ‖A i m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hc
    simp only [A, norm_mul, Complex.norm_I, mul_one, norm_character, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (k m) i) (norm_nonneg _)
  have hb (i : Fin 2) : Summable (fun n => ‖B i n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hz
    simp only [B, norm_mul, Complex.norm_I, mul_one, norm_character, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p n) i) (norm_nonneg _)
  have h (i : Fin 2) : HasSum (fun u : ι × κ => A i u.1 * B i u.2)
      ((gradient f x i : ℂ) * (gradient g x i : ℂ)) := by
    have hA := gradient_coordinate_hasSum hf k c hc hseries x i
    have hB := gradient_coordinate_hasSum hg p z hz hseries' x i
    exact hA.mul hB (summable_mul_of_summable_norm (f := A i) (g := B i) (ha i) (hb i))
  have hs := (h 0).add (h 1)
  have hinner (a b : Plane) : (⟪a, b⟫_ℝ : ℂ) = (a 0 : ℂ) * (b 0 : ℂ) + (a 1 : ℂ) * (b 1 : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_two,
      Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hinner]
  refine hs.congr_fun (g := fun u : ι × κ =>
    gradientProductMode (k u.1) (p u.2) (c u.1) (z u.2) * character (k u.1 + p u.2) x)
    fun u => ?_
  simp only [A, B, gradientProductMode, hinner, character_add_left]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Heating the gradient product damps each ordered pair at the sum of its
two frequencies. -/
private theorem heat_gradient_product_hasSum {ι κ : Type*} [Countable ι] [Countable κ]
    {f g : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (k : ι → Plane) (p : κ → Plane) (c : ι → ℂ) (z : κ → ℂ)
    (hc : Summable (fun m => ‖c m‖ * ‖k m‖)) (hz : Summable (fun n => ‖z n‖ * ‖p n‖))
    (hseries : ∀ x, HasSum (fun m => c m * character (k m) x) (f x : ℂ))
    (hseries' : ∀ x, HasSum (fun n => z n * character (p n) x) (g x : ℂ))
    {s : ℝ} (hs : 0 < s) (x : Plane) :
    HasSum (fun u : ι × κ => (Real.exp (-s * ‖k u.1 + p u.2‖ ^ 2 / 2) : ℂ) *
      gradientProductMode (k u.1) (p u.2) (c u.1) (z u.2) * character (k u.1 + p u.2) x)
    (heatFlow s (fun y => ⟪gradient f y, gradient g y⟫_ℝ) x : ℂ) := by
  have hgrad (u : Plane → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hu.continuous_fderiv (by simp))
  have hcont : Continuous (fun y => ⟪gradient f y, gradient g y⟫_ℝ) :=
    (hgrad f hf).inner (hgrad g hg)
  let b (i : ι) := ‖c i‖ * ‖k i‖
  let d (j : κ) := ‖z j‖ * ‖p j‖
  let a (u : ι × κ) := gradientProductMode (k u.1) (p u.2) (c u.1) (z u.2)
  have hbd := Summable.mul_of_nonneg (f := b) (g := d) hc hz
    (fun i => mul_nonneg (norm_nonneg (c i)) (norm_nonneg (k i)))
    (fun j => mul_nonneg (norm_nonneg (z j)) (norm_nonneg (p j)))
  have hsum := Summable.of_nonneg_of_le (f := fun u : ι × κ => b u.1 * d u.2)
    (g := fun u => ‖a u‖) (fun u => norm_nonneg (a u))
    (fun u => norm_gradientProductMode_le (k u.1) (p u.2) (c u.1) (z u.2)) hbd
  exact heat_flow_hasSum (f := fun y => ⟪gradient f y, gradient g y⟫_ℝ) hs hcont
    (fun u : ι × κ => k u.1 + p u.2)
    a hsum
    (gradient_product_hasSum (hf.differentiable (by simp)) (hg.differentiable (by simp))
      k p c z hc hz hseries hseries') x

private theorem cellMean_character_series {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {ι : Type*} [Countable ι] {u : Plane → ℝ} (m : ι → Fin 2 → ℤ) (a : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖))
    (h : ∀ x, HasSum (fun i => a i * character (angularFrequency l (m i)) x) (u x : ℂ)) :
    HasSum (fun i => if m i = 0 then a i else 0) (cellMean l u : ℂ) := by
  classical
  let G (i : ι) (x : Plane) := a i * character (angularFrequency l (m i)) x
  have hG (i : ι) : IntegrableOn (G i) (cell l) :=
    integrable_cell_continuous hl hlt (continuous_const.mul (continuous_character _))
  have hs : Summable (fun i => ∫ x in cell l, ‖G i x‖) := by
    simp only [G, norm_mul, norm_character, mul_one, integral_const, smul_eq_mul]
    exact ha.mul_left _
  have hh := hasSum_integral_of_summable_integral_norm (F := G) (μ := volume.restrict (cell l))
    hG hs
  have he (x : Plane) : (∑' i, G i x) = (u x : ℂ) := (h x).tsum_eq
  simp_rw [he, integral_complex_ofReal] at hh
  have hh' := hh.mul_left (((l.toReal ^ 2)⁻¹ : ℝ) : ℂ)
  have hc (i : ι) :
      (((l.toReal ^ 2)⁻¹ : ℝ) : ℂ) * (∫ x in cell l, G i x) = if m i = 0 then a i else 0 := by
    simp only [G, integral_const_mul, integral_character hl hlt]
    split_ifs with hm
    · have hL : l.toReal ≠ 0 := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
      rw [mul_left_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ hL),
        Complex.ofReal_one, mul_one]
    · rw [mul_zero, mul_zero]
  rw [← Complex.ofReal_mul] at hh'
  exact hh'.congr_fun (g := fun i => if m i = 0 then a i else 0) fun i => (hc i).symm

/-- The spatial centering in the Duhamel source removes pairs whose sum
frequency is zero. -/
public theorem centered_heat_gradient_hasSum {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (c : (Fin 2 → ℤ) → ℂ)
    (hc : Summable (fun m => ‖c m‖ * ‖angularFrequency l m‖))
    (h : ∀ x, HasSum (fun m => c m * character (angularFrequency l m) x) (f x : ℂ))
    {s : ℝ} (hs : 0 < s) (x : Plane) :
    let k := angularFrequency l
    HasSum (fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) => if u.1 + u.2 = 0 then 0 else
        (Real.exp (-s * ‖k (u.1 + u.2)‖ ^ 2 / 2) : ℂ) *
          gradientProductMode (k u.1) (k u.2) (c u.1) (c u.2) * character (k (u.1 + u.2)) x)
      ((heatFlow s (fun y => ⟪gradient f y, gradient f y⟫_ℝ) x -
        cellMean l (fun y => ⟪gradient f y, gradient f y⟫_ℝ) : ℝ) : ℂ) := by
  let k := angularFrequency l
  let m := fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) => u.1 + u.2
  let a := fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
    gradientProductMode (k u.1) (k u.2) (c u.1) (c u.2)
  let b (j : Fin 2 → ℤ) := ‖c j‖ * ‖k j‖
  have hb (j : Fin 2 → ℤ) : 0 ≤ b j := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbb := Summable.mul_of_nonneg (f := b) (g := b) hc hc hb hb
  have ha := Summable.of_nonneg_of_le (f := fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) => b u.1 * b u.2)
    (g := fun u => ‖a u‖) (fun u => norm_nonneg (a u))
    (fun u => norm_gradientProductMode_le (k u.1) (k u.2) (c u.1) (c u.2)) hbb
  let u := fun y => ⟪gradient f y, gradient f y⟫_ℝ
  have hdiff := hf.differentiable (by simp)
  have hmean := cellMean_character_series (u := u) hl hlt m a ha (fun y => by
    simpa only [m, a, k, frequency_add] using
      gradient_product_hasSum hdiff hdiff k k c c hc hc h h y)
  have hheat := heat_gradient_product_hasSum hf hf k k c c hc hc h h hs x
  rw [Complex.ofReal_sub]
  refine (hheat.sub hmean).congr_fun (g := fun u => if m u = 0 then 0 else
    (Real.exp (-s * ‖k (m u)‖ ^ 2 / 2) : ℂ) * a u * character (k (m u)) x) fun u => ?_
  simp only [m, a, k]
  rw [frequency_add]
  split_ifs with hu
  · rw [← frequency_add, hu, frequency_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, character, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_self]
  · rw [sub_zero]

end KPZ.Skew
