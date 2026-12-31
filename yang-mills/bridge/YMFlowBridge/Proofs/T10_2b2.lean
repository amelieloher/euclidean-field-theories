import YMFlowBridge.Statements.Hessian
import YMFlow.Proofs.Convergence
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of T10.2b2

Character orthogonality on the probability torus gives the two quadratic forms.
-/

noncomputable section

namespace Bridge.T10_2b2

open YMFlow MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

private abbrev Frequency := UnitAddTorus Dir

private def frequencyMeasure : Measure Frequency :=
  Measure.pi fun _ : Dir => (AddCircle.haarAddCircle : Measure UnitAddCircle)

local instance : IsProbabilityMeasure frequencyMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Dir =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle)))

private theorem kernel_translate {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (x y : Pt ℤ) (i j : Dir) :
    W.kernel (x, i) (y, j) = W.kernel (0, i) (y - x, j) := by
  classical
  have shift (v : Pt ℤ) : y - (v + x) = y - x - v := by abel
  let E : LocalTerms.HessIdx ((0 : Pt ℤ), i) (y - x, j) ≃
      LocalTerms.HessIdx (x, i) (y, j) :=
    { toFun := fun ⟨⟨v, X⟩, h⟩ =>
        ⟨(v + x, X), by simpa [shift] using h⟩
      invFun := fun ⟨⟨v, X⟩, h⟩ =>
        ⟨(v - x, X), by
          have eq₁ : -(v - x) = x - v := by abel
          have eq₂ : y - x - (v - x) = y - v := by abel
          simpa [eq₁, eq₂] using h⟩
      left_inv := fun t => Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
      right_inv := fun t => Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl) }
  unfold LocalTerms.kernel scalarPart
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  unfold LocalTerms.hessian
  rw [← E.tsum_eq]
  congr 1
  funext t
  rcases t with ⟨⟨v, X⟩, h⟩
  have eq₁ : x - (v + x) = (0 : Pt ℤ) - v := by abel
  simp [E, LocalTerms.hessTerm, eq₁, shift]

private theorem integral_character (x : Pt ℤ) :
    (∫ t : Frequency, mFourier x t ∂frequencyMeasure) = if x = 0 then 1 else 0 := by
  have oneDim (n : ℤ) :
      (∫ t : UnitAddCircle, fourier n t ∂AddCircle.haarAddCircle) =
        if n = 0 then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) 0 n
    simp only [ContinuousMap.inner_toLp, ← fourier_neg, ← fourier_add, neg_zero, add_zero] at h
    by_cases hn : n = 0
    · simpa only [if_pos hn, if_pos hn.symm] using h
    · simpa only [if_neg hn, if_neg (Ne.symm hn)] using h
  change (∫ t : Frequency, ∏ i, fourier (x i) (t i) ∂frequencyMeasure) = _
  rw [frequencyMeasure, integral_fintype_prod_eq_prod]
  simp_rw [oneDim]
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [if_neg hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem character_repr (r : Dir → ℝ) (x : Pt ℤ) :
    mFourier x (fun i => (r i : UnitAddCircle)) =
      Complex.exp (Complex.I * ∑ i, ((2 * Real.pi * r i : ℝ) : ℂ) * (x i : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one,
    ← Complex.exp_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private def transform (A : Link ℤ →₀ ℝ) (i : Dir) : C(Frequency, ℂ) :=
  ∑ e ∈ A.support.filter (fun e => e.2 = i), (A e : ℂ) • mFourier (-e.1)

private def monomial (a : ℂ) (z : Pt ℤ) : C(Frequency, ℂ) := a • mFourier z

private theorem monomial_apply (a : ℂ) (z : Pt ℤ) (t : Frequency) :
    monomial a z t = a * mFourier z t := by
  simp [monomial, smul_eq_mul]

private theorem integral_monomial (a : ℂ) (z : Pt ℤ) :
    (∫ t : Frequency, monomial a z t ∂frequencyMeasure) = if z = 0 then a else 0 := by
  simp [monomial_apply, integral_const_mul, integral_character, mul_ite]

private theorem integral_monomial_series (a : Pt ℤ → ℂ) (z : Pt ℤ → Pt ℤ)
    (ha : Summable fun x => ‖a x‖) :
    (∫ t : Frequency, (∑' x, monomial (a x) (z x)) t ∂frequencyMeasure) =
      ∑' x, if z x = 0 then a x else 0 := by
  have hs : Summable fun x => monomial (a x) (z x) :=
    Summable.of_norm (ha.congr fun x => by simp [monomial, norm_smul, mFourier_norm])
  have he (t : Frequency) :
      (∑' x, monomial (a x) (z x)) t = ∑' x, monomial (a x) (z x) t :=
    ((ContinuousMap.evalCLM ℂ t).map_tsum hs)
  simp_rw [he, ← integral_monomial]
  apply (integral_tsum_of_summable_integral_norm
    (fun x => (monomial (a x) (z x)).continuous.integrable_of_hasCompactSupport (μ := frequencyMeasure)
      (HasCompactSupport.of_compactSpace _)) ?_).symm
  have hn (x : Pt ℤ) (t : Frequency) : ‖mFourier (z x) t‖ = 1 := by
    simp [mFourier, fourier_apply, norm_prod]
  simpa [monomial_apply, norm_mul, hn] using ha

private theorem row_summable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (h : ∀ i j : Dir, Summable fun z : Pt ℤ =>
      ‖(W.kernel (0, i) (z, j) : ℂ)‖) (e f : Link ℤ) (t : Frequency) :
    Summable fun z : Pt ℤ => (W.kernel (0, e.2) (z, f.2) : ℂ) * mFourier z t := by
  apply Summable.of_norm
  simpa [norm_mul, mFourier, fourier_apply, norm_prod] using h e.2 f.2

private def kernelPair {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (A : Link ℤ →₀ ℝ) (e f : Link ℤ) : C(Frequency, ℂ) :=
  ∑' z : Pt ℤ, monomial (A e * W.kernel (0, e.2) (z, f.2) * A f : ℝ) (e.1 + z - f.1)

private theorem kernelPair_apply {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (h : ∀ i j : Dir, Summable fun z : Pt ℤ =>
      ‖(W.kernel (0, i) (z, j) : ℂ)‖) (A : Link ℤ →₀ ℝ) (e f : Link ℤ) (t : Frequency) :
    kernelPair W A e f t = (A e : ℂ) * mFourier e.1 t *
      (∑' z : Pt ℤ, (W.kernel (0, e.2) (z, f.2) : ℂ) * mFourier z t) *
      ((A f : ℂ) * mFourier (-f.1) t) := by
  have ha : Summable fun z : Pt ℤ => ‖((A e * W.kernel (0, e.2) (z, f.2) * A f : ℝ) : ℂ)‖ := by
    simpa only [Complex.ofReal_mul, norm_mul] using ((h e.2 f.2).mul_left ‖(A e : ℂ)‖).mul_right ‖(A f : ℂ)‖
  have hs : Summable fun z : Pt ℤ =>
      monomial (A e * W.kernel (0, e.2) (z, f.2) * A f : ℝ) (e.1 + z - f.1) :=
    Summable.of_norm (ha.congr fun z => by simp [monomial, norm_smul, mFourier_norm])
  rw [kernelPair, show (∑' z : Pt ℤ, monomial
    (A e * W.kernel (0, e.2) (z, f.2) * A f : ℝ) (e.1 + z - f.1)) t =
      ∑' z : Pt ℤ, monomial
        (A e * W.kernel (0, e.2) (z, f.2) * A f : ℝ) (e.1 + z - f.1) t
    from (ContinuousMap.evalCLM ℂ t).map_tsum hs]
  rw [← (row_summable W h e f t).tsum_mul_left, ← ((row_summable W h e f t).mul_left _).tsum_mul_right]
  apply tsum_congr
  intro z
  simp only [monomial_apply, sub_eq_add_neg, mFourier_add, Complex.ofReal_mul]
  ring

private theorem integral_kernelPair {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (h : ∀ i j : Dir, Summable fun z : Pt ℤ =>
      ‖(W.kernel (0, i) (z, j) : ℂ)‖) (A : Link ℤ →₀ ℝ) (e f : Link ℤ) :
    (∫ t, kernelPair W A e f t ∂frequencyMeasure) = (A e * W.kernel e f * A f : ℝ) := by
  unfold kernelPair
  rw [integral_monomial_series]
  · have eq (z : Pt ℤ) : e.1 + z - f.1 = 0 ↔ z = f.1 - e.1 := by
      rw [sub_eq_zero, add_comm, eq_sub_iff_add_eq]
    classical
    simp only [eq, tsum_ite_eq, kernel_translate W e.1 f.1 e.2 f.2]
  · simpa only [Complex.ofReal_mul, norm_mul] using
      ((h e.2 f.2).mul_left ‖(A e : ℂ)‖).mul_right ‖(A f : ℂ)‖

private def kernelEnergy {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (A : Link ℤ →₀ ℝ) : C(Frequency, ℂ) :=
  ∑ e ∈ A.support, ∑ f ∈ A.support, kernelPair W A e f

private theorem integral_kernelEnergy {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (A : Link ℤ →₀ ℝ) :
    (∫ t, (kernelEnergy W A t).re ∂frequencyMeasure) = W.kernel.quad A := by
  have h (i j : Dir) : Summable fun z : Pt ℤ => ‖(W.kernel (0, i) (z, j) : ℂ)‖ := by
    simpa using W.summable_symbol_row 0 i j
  have hre : (∫ t, (kernelEnergy W A t).re ∂frequencyMeasure) =
      (∫ t, kernelEnergy W A t ∂frequencyMeasure).re :=
    integral_re ((kernelEnergy W A).continuous.integrable_of_hasCompactSupport (μ := frequencyMeasure)
      (HasCompactSupport.of_compactSpace _))
  rw [hre]
  have eq : (∫ t, kernelEnergy W A t ∂frequencyMeasure) = (W.kernel.quad A : ℂ) := by
    simp only [kernelEnergy, ContinuousMap.sum_apply]
    rw [integral_finsetSum]
    · unfold Kern.quad
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      rw [integral_finsetSum]
      · simp_rw [integral_kernelPair W h]
        push_cast
        rfl
      · intro f _
        exact (kernelPair W A e f).continuous.integrable_of_hasCompactSupport (μ := frequencyMeasure)
          (HasCompactSupport.of_compactSpace _)
    · intro e _
      exact integrable_finsetSum _ fun f _ =>
        (kernelPair W A e f).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  change (∫ t, kernelEnergy W A t ∂frequencyMeasure).re = _
  rw [eq, Complex.ofReal_re]

private theorem sum_direction {M : Type*} [AddCommMonoid M] (S : Finset (Link ℤ))
    (g : Link ℤ → M) :
    (∑ i : Dir, ∑ e ∈ S.filter (fun e => e.2 = i), g e) = ∑ e ∈ S, g e :=
  Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ e.2) g

private theorem kernelEnergy_repr {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : LocalTerms N c Cj) (A : Link ℤ →₀ ℝ) (r : Dir → ℝ) :
    (kernelEnergy W A (fun i => (r i : UnitAddCircle))).re =
      hform (W.symbol (fun i => 2 * Real.pi * r i))
        (fun i => transform A i (fun j => (r j : UnitAddCircle))) := by
  have h (i j : Dir) : Summable fun z : Pt ℤ => ‖(W.kernel (0, i) (z, j) : ℂ)‖ := by
    simpa using W.summable_symbol_row 0 i j
  let t : Frequency := fun i => (r i : UnitAddCircle)
  change (kernelEnergy W A t).re = _
  unfold hform
  congr 1
  simp only [kernelEnergy, ContinuousMap.sum_apply, dotProduct, Matrix.mulVec_apply, Pi.star_apply]
  rw [← sum_direction A.support]
  apply Finset.sum_congr rfl
  intro i _
  simp only [transform, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, ← mFourier_neg, neg_neg,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [← sum_direction A.support, Finset.mul_sum]
  obtain ⟨_, hei⟩ := Finset.mem_filter.mp he
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨_, hfj⟩ := Finset.mem_filter.mp hf
  rw [kernelPair_apply W h, hei, hfj]
  simp only [t, LocalTerms.symbol, Matrix.row, Matrix.of_apply, character_repr]
  ring

private abbrev Orientation := {ij : Dir × Dir // ij.1 < ij.2}

private theorem free_form (k : Dir → ℝ) (z : Dir → ℂ) :
    hform (symbolK0 k) z =
      ∑ q : Orientation, Complex.normSq
        (hvec k q.1.1 * z q.1.2 - hvec k q.1.2 * z q.1.1) := by
  have orientations : (Finset.univ : Finset Orientation) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [orientations]
  unfold hform symbolK0 hsq
  simp [dotProduct, Matrix.mulVec_apply, Matrix.row, Matrix.vecMulVec_apply,
    Matrix.one_apply, Fin.sum_univ_four, Fin.isValue, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

private def polynomial (S : Finset (Pt ℤ)) (B : Pt ℤ → ℝ) : C(Frequency, ℂ) :=
  ∑ x ∈ S, monomial (B x) (-x)

private theorem polynomial_apply (S : Finset (Pt ℤ)) (B : Pt ℤ → ℝ) (t : Frequency) :
    polynomial S B t = ∑ x ∈ S, (B x : ℂ) * mFourier (-x) t := by
  simp [polynomial, ContinuousMap.sum_apply, monomial_apply]

private theorem integral_polynomial_sq (S : Finset (Pt ℤ)) (B : Pt ℤ → ℝ) :
    (∫ t, Complex.normSq (polynomial S B t) ∂frequencyMeasure) = ∑ x ∈ S, B x ^ 2 := by
  classical
  have product_eq (t : Frequency) :
      conj (polynomial S B t) * polynomial S B t =
        ∑ x ∈ S, ∑ y ∈ S, monomial (B x * B y : ℝ) (x - y) t := by
    simp only [polynomial_apply, map_sum, map_mul, Complex.conj_ofReal, ← mFourier_neg,
      neg_neg, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [monomial_apply, Complex.ofReal_mul, sub_eq_add_neg, mFourier_add]
    ring
  have h_int (x y : Pt ℤ) :
      Integrable (monomial (B x * B y : ℝ) (x - y)) frequencyMeasure :=
    (monomial _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ t, conj (polynomial S B t) * polynomial S B t ∂frequencyMeasure) =
      ((∑ x ∈ S, B x ^ 2 : ℝ) : ℂ) := by
    simp_rw [product_eq]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => h_int x y))]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [integral_finsetSum _ (fun y _ => h_int x y)]
    simp_rw [integral_monomial, sub_eq_zero, eq_comm (a := x)]
    simp [hx, pow_two]
  apply Complex.ofReal_injective
  have hc : (∫ t, (Complex.normSq (polynomial S B t) : ℂ) ∂frequencyMeasure) =
      ((∫ t, Complex.normSq (polynomial S B t) ∂frequencyMeasure) : ℝ) :=
    integral_complex_ofReal
  rw [← hc]
  simpa only [Complex.normSq_eq_conj_mul_self] using he

private def directionBases (A : Link ℤ →₀ ℝ) (i : Dir) : Finset (Pt ℤ) :=
  (A.support.filter (fun e => e.2 = i)).image Prod.fst

private theorem transform_polynomial (A : Link ℤ →₀ ℝ) (i : Dir) :
    transform A i = polynomial (directionBases A i) (fun x => A (x, i)) := by
  classical
  unfold directionBases polynomial transform
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro e he
    rw [← (Finset.mem_filter.mp he).2]
    rfl
  · intro e he f hf h
    exact Prod.ext h ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

private theorem zero_outside_direction (A : Link ℤ →₀ ℝ) (i : Dir) (x : Pt ℤ)
    (hx : x ∉ directionBases A i) : A (x, i) = 0 := by
  by_contra hn
  exact hx (Finset.mem_image.mpr ⟨(x, i), Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr hn, rfl⟩, rfl⟩)

private theorem polynomial_tsum (S : Finset (Pt ℤ)) (B : Pt ℤ → ℝ)
    (hB : ∀ x ∉ S, B x = 0) (t : Frequency) :
    polynomial S B t = ∑' x : Pt ℤ, (B x : ℂ) * mFourier (-x) t := by
  rw [polynomial_apply, tsum_eq_sum]
  intro x hx
  rw [hB x hx, Complex.ofReal_zero, zero_mul]

private theorem summable_polynomial (S : Finset (Pt ℤ)) (B : Pt ℤ → ℝ)
    (hB : ∀ x ∉ S, B x = 0) (t : Frequency) :
    Summable fun x : Pt ℤ => (B x : ℂ) * mFourier (-x) t := by
  apply (hasSum_sum_of_ne_finset_zero (s := S) _).summable
  intro x hx
  rw [hB x hx, Complex.ofReal_zero, zero_mul]

private theorem shift_term (B : Pt ℤ → ℝ) (u x : Pt ℤ) (t : Frequency) :
    (B (x + u) : ℂ) * mFourier (-x) t =
      mFourier u t * ((B (x + u) : ℂ) * mFourier (-(x + u)) t) := by
  have eq : -x = u + -(x + u) := by abel
  rw [eq, mFourier_add]
  ring

private theorem shift_tsum (B : Pt ℤ → ℝ) (u : Pt ℤ) (t : Frequency)
    (h : Summable fun x : Pt ℤ => (B x : ℂ) * mFourier (-x) t) :
    (∑' x : Pt ℤ, (B (x + u) : ℂ) * mFourier (-x) t) =
       mFourier u t * ∑' x : Pt ℤ, (B x : ℂ) * mFourier (-x) t := by
  rw [← h.tsum_mul_left]
  calc
    _ = ∑' x : Pt ℤ, mFourier u t *
        ((B (x + u) : ℂ) * mFourier (-(x + u)) t) :=
      tsum_congr fun x => shift_term B u x t
    _ = _ := (Equiv.addRight u).tsum_eq
      (fun x : Pt ℤ => mFourier u t * ((B x : ℂ) * mFourier (-x) t))

private theorem shift_summable (B : Pt ℤ → ℝ) (u : Pt ℤ) (t : Frequency)
    (h : Summable fun x : Pt ℤ => (B x : ℂ) * mFourier (-x) t) :
    Summable fun x : Pt ℤ => (B (x + u) : ℂ) * mFourier (-x) t :=
  ((h.mul_left (mFourier u t)).comp_injective (Equiv.addRight u).injective).congr
    fun x => (shift_term B u x t).symm

private def plaquetteBases (A : Link ℤ →₀ ℝ) (q : Orientation) : Finset (Pt ℤ) :=
  ((plaqAround A.support).filter (fun p => p.2 = q)).image Prod.fst

private theorem zero_outside_plaquette (A : Link ℤ →₀ ℝ) (q : Orientation) (x : Pt ℤ)
    (hx : x ∉ plaquetteBases A q) : curl (⇑A) (x, q) = 0 := by
  apply curl_eq_zero_of_notMem
  intro hp
  exact hx (Finset.mem_image.mpr ⟨(x, q), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)

private def curlPolynomial (A : Link ℤ →₀ ℝ) (q : Orientation) : C(Frequency, ℂ) :=
  polynomial (plaquetteBases A q) (fun x => curl (⇑A) (x, q))

private theorem curlPolynomial_apply (A : Link ℤ →₀ ℝ) (q : Orientation) (t : Frequency) :
    curlPolynomial A q t =
      (mFourier (unit q.1.1) t - 1) * transform A q.1.2 t -
      (mFourier (unit q.1.2) t - 1) * transform A q.1.1 t := by
  let i := q.1.1
  let j := q.1.2
  have B (d : Dir) := summable_polynomial (directionBases A d) (fun x => A (x, d))
    (zero_outside_direction A d) t
  have si := shift_summable (fun x => A (x, i)) (unit j) t (B i)
  have sj := shift_summable (fun x => A (x, j)) (unit i) t (B j)
  unfold curlPolynomial
  rw [polynomial_tsum _ _ (zero_outside_plaquette A q)]
  change (∑' x : Pt ℤ, ((curl (⇑A) (x, q) : ℝ) : ℂ) * mFourier (-x) t) = _
  have term (x : Pt ℤ) :
      ((curl (⇑A) (x, q) : ℝ) : ℂ) * mFourier (-x) t =
        (A (x, i) : ℂ) * mFourier (-x) t +
        (A (x + unit i, j) : ℂ) * mFourier (-x) t -
        (A (x + unit j, i) : ℂ) * mFourier (-x) t -
        (A (x, j) : ℂ) * mFourier (-x) t := by
    unfold curl
    push_cast
    dsimp [i, j]
    ring
  simp only [term]
  rw [((B i).add sj |>.sub si).tsum_sub (B j), ((B i).add sj).tsum_sub si,
    (B i).tsum_add sj, shift_tsum _ _ _ (B j), shift_tsum _ _ _ (B i)]
  have F (d : Dir) : transform A d t =
      ∑' x : Pt ℤ, (A (x, d) : ℂ) * mFourier (-x) t := by
    rw [transform_polynomial, polynomial_tsum _ _ (zero_outside_direction A d)]
  simp only [F]
  ring

private def curlEnergy (A : Link ℤ →₀ ℝ) (t : Frequency) : ℝ :=
  ∑ q : Orientation, Complex.normSq (curlPolynomial A q t)

private theorem continuous_curlEnergy (A : Link ℤ →₀ ℝ) : Continuous (curlEnergy A) := by
  unfold curlEnergy
  exact continuous_finsetSum _ fun q _ => Complex.continuous_normSq.comp (curlPolynomial A q).continuous

private theorem integral_curlEnergy (A : Link ℤ →₀ ℝ) :
    (∫ t, curlEnergy A t ∂frequencyMeasure) = curlSq A := by
  classical
  unfold curlEnergy
  rw [integral_finsetSum]
  · simp_rw [curlPolynomial, integral_polynomial_sq]
    unfold curlSq
    rw [← Finset.sum_fiberwise (plaqAround A.support) Prod.snd]
    apply Finset.sum_congr rfl
    intro q _
    unfold plaquetteBases
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [← (Finset.mem_filter.mp hp).2]
    · intro p hp p' hp' hp₁
      exact Prod.ext hp₁ ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
  · intro q _
    exact (Complex.continuous_normSq.comp (curlPolynomial A q).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem curlEnergy_repr (A : Link ℤ →₀ ℝ) (r : Dir → ℝ) :
    curlEnergy A (fun i => (r i : UnitAddCircle)) =
      hform (symbolK0 (fun i => 2 * Real.pi * r i))
        (fun i => transform A i (fun j => (r j : UnitAddCircle))) := by
  let t : Frequency := fun i => (r i : UnitAddCircle)
  have hu (i : Dir) : mFourier (unit i) t - 1 = hvec (fun j => 2 * Real.pi * r j) i := by
    rw [show (unit i : Pt ℤ) = Pi.single i 1 from rfl, mFourier_single]
    unfold hvec
    simp only [t, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, div_one, mul_one]
    congr 2
    push_cast
    ring
  change curlEnergy A t = _
  unfold curlEnergy
  rw [free_form]
  simp_rw [curlPolynomial_apply, hu]
  rfl

theorem proof : T10_2b2.Stmt := by
  intro N c Cj W c' C' h A
  have ht (t : Frequency) :
      c' * curlEnergy A t ≤ (kernelEnergy W A t).re ∧
        (kernelEnergy W A t).re ≤ C' * curlEnergy A t := by
    have hr (i : Dir) : ∃ r : ℝ, (r : UnitAddCircle) = t i :=
      QuotientAddGroup.mk_surjective (t i)
    choose r hr using hr
    have eq : (fun i => (r i : UnitAddCircle)) = t := funext hr
    rw [← eq, kernelEnergy_repr, curlEnergy_repr]
    exact h _ _
  have hc : Integrable (curlEnergy A) frequencyMeasure :=
    (continuous_curlEnergy A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun t => (kernelEnergy W A t).re) frequencyMeasure :=
    (Complex.continuous_re.comp (kernelEnergy W A).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono (hc.const_mul c') hk (fun t => (ht t).1)
  have hu := integral_mono hk (hc.const_mul C') (fun t => (ht t).2)
  rw [integral_const_mul, integral_curlEnergy, integral_kernelEnergy] at hl
  rw [integral_const_mul, integral_curlEnergy, integral_kernelEnergy] at hu
  exact ⟨hl, hu⟩

end Bridge.T10_2b2
