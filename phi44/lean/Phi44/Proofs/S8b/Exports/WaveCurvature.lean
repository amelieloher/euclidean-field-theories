module

public import Phi44.Proofs.S8b.Exports.ForceHessian
public import Phi44.Proofs.S8b.Exports.Projection
public import Phi44.Statements.S7.ReferenceAlias
import Mathlib.MeasureTheory.Function.L2Space

/-! The averaged Hessian in the inverse-wave identity, paper lines 2631–2637. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped Matrix ComplexConjugate ContDiff

private theorem ref_wave_curvature {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hAlias : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hA : (refCov b m N ν t).PosDef)
    (p : TorusSite N) :
    ∑ x, ∑ y, conj (waveCoeff p x) * ((refCov b m N ν t)⁻¹ x y : ℂ) * waveCoeff p y =
      (convSymbol (refCov b m N ν t) p)⁻¹ := by
  let A := refCov b m N ν t
  let z := convSymbol A p
  let w := waveCoeff p
  let v (x : TorusSite N) := exp (wavePhase p x * I)
  let a := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum p) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum p) k
  have he (x : TorusSite N) : ∑ y, (A x y : ℂ) * v y = (a : ℂ) * v x :=
    hAlias b hb ho N hN m ν hν t ht p x
  have hv : v 0 = 1 := by simp [v, wavePhase]
  have hz : z = (a : ℂ) := by
    change (∑ y, (A 0 y : ℂ) * v y) = _
    rw [he, hv, mul_one]
  have hw : A.map Complex.ofRealHom *ᵥ w = z • w := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul, w, waveCoeff]
    rw [show (∑ y, (A x y : ℂ) * (((N : ℂ) ^ 2)⁻¹ * v y)) =
        ((N : ℂ) ^ 2)⁻¹ * ∑ y, (A x y : ℂ) * v y by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring, he, hz]
    ring
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hi := congrArg (fun w : TorusSite N → ℂ => A⁻¹.map Complex.ofRealHom *ᵥ w) hw
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu,
    Matrix.map_one (Complex.ofRealHom : ℝ →+* ℂ) (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom),
    Matrix.one_mulVec, Matrix.mulVec_smul] at hi
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hz₀ : z ≠ 0 := by
    intro hz₀
    rw [hz₀, zero_smul] at hi
    have hh := congrFun hi (0 : TorusSite N)
    change ((N : ℂ) ^ 2)⁻¹ * v 0 = 0 at hh
    rw [hv, mul_one] at hh
    exact (inv_ne_zero (pow_ne_zero _ hNz)) hh
  have hAw : A⁻¹.map Complex.ofRealHom *ᵥ w = z⁻¹ • w := by
    calc
      _ = z⁻¹ • (z • (A⁻¹.map Complex.ofRealHom *ᵥ w)) := by
        rw [smul_smul, inv_mul_cancel₀ hz₀, one_smul]
      _ = _ := congrArg (z⁻¹ • ·) hi.symm
  have hw_norm (x : TorusSite N) : conj (w x) * w x = (((N : ℝ) ^ 4)⁻¹ : ℝ) := by
    rw [mul_comm, mul_conj']
    simp only [w, waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      norm_exp_ofReal_mul_I, mul_one]
    push_cast
    ring
  change ∑ x, ∑ y, conj (w x) * (A⁻¹ x y : ℂ) * w y = z⁻¹
  have hsum (x : TorusSite N) : ∑ y, conj (w x) * (A⁻¹ x y : ℂ) * w y =
      z⁻¹ * (conj (w x) * w x) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    change conj (w x) * (A⁻¹.map Complex.ofRealHom *ᵥ w) x = _
    rw [hAw]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [hsum, hw_norm, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite, ZMod.card]]
  push_cast
  field_simp [hNz]

private theorem transported_quartic_contraction {N X : ℕ} [NeZero N] [NeZero X]
    (J : Matrix (TorusSite X) (TorusSite N) ℝ)
    (A : TorusSite X → ℝ) (w : TorusSite N → ℂ) :
    ∑ x, ∑ y, conj (w x) * ((∑ z, A z * J z x * J z y : ℝ) : ℂ) * w y =
      ∑ z, (A z : ℂ) * (‖∑ y, (J z y : ℂ) * w y‖ ^ 2 : ℝ) := by
  simp only [ofReal_sum, ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hs (u : ℂ) : ((‖u‖ ^ 2 : ℝ) : ℂ) = conj u * u := by
    rw [ofReal_pow, mul_comm, mul_conj']
  rw [hs]
  simp only [map_sum, map_mul, conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- After integration by parts, the only non-remainder correction to the
reference inverse symbol is the transported variance error. -/
public theorem exports_wave_curvature_expansion {b N : ℕ} [NeZero b] [NeZero N]
    (m : ℕ) {ν t g : ℝ} (H : TorusField N → ℝ) (hH : ContDiff ℝ ∞ H)
    (hAlias : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hA : (refCov b m N ν t).PosDef)
    (p : TorusSite N) (φ : TorusField N) :
    let J := condMean b 0 m N ν t
    let C := levelZeroCov b m N ν t
    let R := expandRemainder b m N ν t g H
    ∑ x, ∑ y, conj (waveCoeff p x) * (hessian H φ x y : ℂ) * waveCoeff p y =
      (convSymbol (refCov b m N ν t) p)⁻¹ +
      ((3 * ν ^ 2 * g : ℝ) : ℂ) * ∑ z, (((J *ᵥ φ) z ^ 2 - C z z : ℝ) : ℂ) *
        (‖∑ y, (J z y : ℂ) * waveCoeff p y‖ ^ 2 : ℝ) +
      ∑ x, ∑ y, conj (waveCoeff p x) * (hessian R φ x y : ℂ) * waveCoeff p y := by
  intro J C R
  let w := waveCoeff p
  let A (z : TorusSite (b ^ (m - 0) * N)) := (J *ᵥ φ) z ^ 2 - C z z
  have he (x y : TorusSite N) : hessian H φ x y = (refCov b m N ν t)⁻¹ x y +
    (3 * ν ^ 2 * g) * ∑ z, A z * J z x * J z y + hessian R φ x y :=
    exports_hessian_expansion m ν t g H hH hA φ x y
  simp_rw [he, ofReal_add, ofReal_mul, mul_add, add_mul, Finset.sum_add_distrib]
  rw [ref_wave_curvature m hAlias hb ho hN hν ht hA p]
  congr 1
  congr 1
  rw [← transported_quartic_contraction J A w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

private theorem weighted_integral_error {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a E B : ℝ} {c : ℂ} (W : X → ℝ)
    (T : X → Ω → ℝ) (D : Ω → ℂ) (hD : Integrable D μ) (hW : ∀ z, 0 ≤ W z)
    (hT : ∀ z, Integrable (T z) μ) (hVar : ∀ z, |∫ φ, T z φ ∂μ| ≤ E)
    (hAvg : (∫ φ, ‖D φ‖ ∂μ) ≤ B) :
    ‖(∫ φ, c + (a : ℂ) * ∑ z, (T z φ : ℂ) * (W z : ℂ) + D φ ∂μ) - c‖ ≤
      |a| * E * (∑ z, W z) + B := by
  have hM : Integrable (fun φ => (a : ℂ) * ∑ z, (T z φ : ℂ) * (W z : ℂ)) μ :=
    (integrable_finsetSum _ fun z _ => (hT z).ofReal.mul_const _).const_mul _
  have hSum : Integrable (fun φ => c + (a : ℂ) * ∑ z, (T z φ : ℂ) * (W z : ℂ)) μ :=
    (integrable_const c).add hM
  rw [integral_add hSum hD, integral_add (integrable_const c) hM, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum _ (fun z _ => (hT z).ofReal.mul_const _)]
  simp_rw [integral_mul_const, integral_complex_ofReal]
  rw [add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_integral_le_integral_norm D).trans hAvg))
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hW z)]
  exact mul_le_mul_of_nonneg_right (hVar z) (hW z)

/-- The expected Hessian correction is bounded by the maximum transported
variance error times the squared transported coefficient norm, plus the
expected remainder contribution. -/
public theorem exports_wave_curvature_error {b N : ℕ} [NeZero b] [NeZero N]
    (m : ℕ) {ν t g : ℝ} (H : TorusField N → ℝ) (hH : ContDiff ℝ ∞ H)
    (hAlias : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hA : (refCov b m N ν t).PosDef)
    (p : TorusSite N) {E B : ℝ}
    (hμ : HasGibbsDensity H) (hLp : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 (gibbsLaw H)) :
    let J := condMean b 0 m N ν t
    let C := levelZeroCov b m N ν t
    let R := expandRemainder b m N ν t g H
    (∀ x y, Integrable (fun φ => hessian R φ x y) (gibbsLaw H)) →
    (∀ x, |(∫ φ, (J *ᵥ φ) x ^ 2 ∂gibbsLaw H) - C x x| ≤ E) →
    (∫ φ, ‖∑ x, ∑ y, conj (waveCoeff p x) * (hessian R φ x y : ℂ) * waveCoeff p y‖
      ∂gibbsLaw H) ≤ B →
    ‖(∫ φ, ∑ x, ∑ y, conj (waveCoeff p x) * (hessian H φ x y : ℂ) * waveCoeff p y
      ∂gibbsLaw H) - (convSymbol (refCov b m N ν t) p)⁻¹‖ ≤
      |3 * ν ^ 2 * g| * E * ∑ z, ‖∑ y, (J z y : ℂ) * waveCoeff p y‖ ^ 2 + B := by
  intro J C R hR hVar hAvg
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let w := waveCoeff p
  let W (z : TorusSite (b ^ (m - 0) * N)) := ‖∑ y, (J z y : ℂ) * w y‖ ^ 2
  let T (z : TorusSite (b ^ (m - 0) * N)) (φ : TorusField N) := (J *ᵥ φ) z ^ 2 - C z z
  let D (φ : TorusField N) := ∑ x, ∑ y, conj (w x) * (hessian R φ x y : ℂ) * w y
  let a := (3 * ν ^ 2 * g : ℝ)
  let c := (convSymbol (refCov b m N ν t) p)⁻¹
  have hD : Integrable D μ := integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (((hR x y).ofReal).const_mul _).mul_const _
  have hJ (z : TorusSite (b ^ (m - 0) * N)) : MemLp (fun φ => (J *ᵥ φ) z) 2 μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun y _ => (hLp y).const_mul _
  have hT₂ (z : TorusSite (b ^ (m - 0) * N)) : Integrable (fun φ => (J *ᵥ φ) z ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hJ z).integrable_norm_pow (p := 2) (by decide)
  have hT (z : TorusSite (b ^ (m - 0) * N)) : Integrable (T z) μ :=
    (hT₂ z).sub (integrable_const _)
  have he (φ : TorusField N) :
      ∑ x, ∑ y, conj (w x) * (hessian H φ x y : ℂ) * w y =
        c + (a : ℂ) * ∑ z, (T z φ : ℂ) * (W z : ℂ) + D φ :=
    exports_wave_curvature_expansion m H hH hAlias hb ho hN hν ht hA p φ
  change ‖(∫ φ, ∑ x, ∑ y, conj (w x) * (hessian H φ x y : ℂ) * w y ∂μ) - c‖ ≤
    |a| * E * (∑ z, W z) + B
  simp_rw [he]
  have htvar (z) : |∫ φ, T z φ ∂μ| ≤ E := by
    change |∫ φ, (J *ᵥ φ) z ^ 2 - C z z ∂μ| ≤ E
    rw [integral_sub (hT₂ z) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact hVar z
  exact weighted_integral_error W T D hD (fun z => sq_nonneg _) hT htvar hAvg

end Phi44.Proofs
