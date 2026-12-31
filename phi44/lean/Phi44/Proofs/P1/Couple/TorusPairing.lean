module

public import Phi44.Proofs.S1011.Cov.MomentSymbol
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Defs.S1314.Symbol
public import Phi44.Defs.P1.LatticeOps
public import Phi44.Defs.S9.FiniteVolume
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S7.Ref.Form

/-! The Fourier quadratic form for a stationary difference field on the torus,
which computes the tested pairing cost in paper lines 3348–3350. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped ComplexConjugate

private theorem planeWave_conj {N : ℕ} [NeZero N] (j z : TorusSite N) :
    conj (covariance_planeWave j z) = covariance_planeWave j (-z) := by
  have hh := covariance_planeWave_add j z (-z)
  rw [add_neg_cancel] at hh
  have hzero : covariance_planeWave j 0 = 1 := by
    simp [covariance_planeWave, wavePhase, ZMod.val_zero]
  have hnorm : ‖covariance_planeWave j z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu : covariance_planeWave j z * conj (covariance_planeWave j z) = 1 := by
    rw [mul_conj', hnorm, ofReal_one, one_pow]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)) (hu.trans (hzero ▸ hh))

private theorem stationary_eigenvalue {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (hI : ∀ x y, Integrable (fun φ => φ x * φ y) μ)
    (hshift : ∀ x y, (∫ φ, φ x * φ (y + x) ∂μ) = ∫ φ, φ 0 * φ y ∂μ)
    (j : TorusSite N) :
    covariance_complexMatrix (covariance_secondMoments μ) *ᵥ covariance_planeWave j =
      ((∫ φ, ‖wave j φ‖ ^ 2 ∂μ : ℝ) : ℂ) • covariance_planeWave j := by
  let S := covariance_secondMoments μ
  let w := covariance_planeWave j
  let e : ℂ := ∑ z, (S 0 z : ℂ) * w z
  have hsym (x y : TorusSite N) : S x y = S y x := by
    change (∫ φ, φ x * φ y ∂μ) = ∫ φ, φ y * φ x ∂μ
    simp only [mul_comm]
  have htr (x y : TorusSite N) : S x (y + x) = S 0 y := hshift x y
  have heven (z : TorusSite N) : S 0 (-z) = S 0 z := by
    have hh := htr z (-z)
    rw [neg_add_cancel, hsym z 0] at hh
    exact hh.symm
  have he : conj e = e := by
    simp only [e, map_sum, map_mul, conj_ofReal, w, planeWave_conj]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun z => by
      change (S 0 z : ℂ) * w (-z) = (S 0 (-z) : ℂ) * w (-z)
      rw [heven]
  have hreal : (e.re : ℂ) = e := by
    have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · exact ofReal_re _
    · rw [ofReal_im]
      linarith only [hi]
  have hE : covariance_complexMatrix S *ᵥ w = (e.re : ℂ) • w := by
    rw [hreal]
    funext x
    change (∑ z, (S x z : ℂ) * w z) = e * w x
    rw [← (Fintype.sum_equiv (Equiv.addRight x) (fun z => (S x (z + x) : ℂ) * w (z + x))
      (fun z => (S x z : ℂ) * w z) (fun _ => rfl))]
    simp only [htr, w, covariance_planeWave_add, ← mul_assoc, ← Finset.sum_mul]
    rfl
  rw [covariance_wave_variance_of_eigenvalue hI hE]
  exact hE

/-- The expected squared pairing against a real torus test is the sum of
the squared Fourier coefficients times the normalized wave variances. -/
public theorem coupling_stationary_torus_pairing {N : ℕ} [NeZero N]
    (μ : Measure (TorusField N))
    (hI : ∀ x y, Integrable (fun φ => φ x * φ y) μ)
    (hshift : ∀ x y, (∫ φ, φ x * φ (y + x) ∂μ) = ∫ φ, φ 0 * φ y ∂μ)
    (f : TorusField N) :
    (∫ φ, (f ⬝ᵥ φ) ^ 2 ∂μ) =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
        ‖torusFourier (fun x => (f x : ℂ)) j‖ ^ 2 * ∫ φ, ‖wave j φ‖ ^ 2 ∂μ := by
  let S := covariance_secondMoments μ
  let G (j : TorusSite N) : ℝ := ∫ φ, ‖wave j φ‖ ^ 2 ∂μ
  have he (j x : TorusSite N) :
      ∑ y, (S x y : ℂ) * exp (wavePhase j y * I) = (G j : ℂ) * exp (wavePhase j x * I) :=
    congrFun (stationary_eigenvalue μ hI hshift j) x
  have hform := ((torusFourier N).2.2.2 S (fun j => (G j : ℂ)) he).2 f
  have hpair : (∫ φ, (f ⬝ᵥ φ) ^ 2 ∂μ) = f ⬝ᵥ (S *ᵥ f) := by
    have hi (i j : TorusSite N) :
        Integrable (fun φ => f i * φ i * (f j * φ j)) μ :=
      (((hI i j).const_mul (f j)).const_mul (f i)).congr
        (Filter.Eventually.of_forall fun _ => by ring)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, pow_two, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi j i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi j i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : (fun φ : TorusField N => f j * φ j * (f i * φ i)) =
        fun φ => f i * (f j * (φ i * φ j)) := by funext φ; ring
    rw [hf, integral_const_mul, integral_const_mul]
    change f i * (f j * ∫ φ, φ i * φ j ∂μ) = f i * ((∫ φ, φ i * φ j ∂μ) * f j)
    ring
  rw [hpair]
  apply Complex.ofReal_injective
  simp only [ofReal_mul, ofReal_pow, ofReal_inv, ofReal_natCast, ofReal_sum]
  simpa only [inv_pow, ofReal_pow, G, mul_comm ((G _ : ℝ) : ℂ)] using hform

private def reduceSite (N : ℕ) (x : Site) : TorusSite N := fun i => (x i : ZMod N)

private noncomputable def torusWeights {N : ℕ} (v : Site →₀ ℝ) (i : TorusSite N) : ℝ :=
  ∑ x ∈ v.support, if reduceSite N x = i then v x else 0

private theorem torusWeights_pairing {N : ℕ} [NeZero N] (v : Site →₀ ℝ) (φ : TorusField N) :
    torusWeights v ⬝ᵥ φ = finsuppPairing v (periodize N φ) := by
  simp only [dotProduct, torusWeights, finsuppPairing, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem centered_phase {N : ℕ} [NeZero N] (j : TorusSite N) (x : Site) :
    exp (wavePhase j (reduceSite N x) * I) = exp ((momentumDot (torusMomentumBZ j) x : ℂ) * I) := by
  change formWave j (reduceSite N x) = _
  rw [formWave_char]
  have hcast : ∑ i, j i * reduceSite N x i = ((∑ i, (j i).valMinAbs * x i : ℤ) : ZMod N) := by
    simp only [reduceSite, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  unfold momentumDot torusMomentumBZ
  push_cast
  have hh : (2 * (Real.pi : ℂ) * I * ∑ i, (((j i).valMinAbs : ℤ) : ℂ) * (x i : ℂ)) / N =
      ∑ i, ((2 * (Real.pi : ℂ) * (((j i).valMinAbs : ℤ) : ℂ)) / N) * (x i : ℂ) * I := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hh, Finset.sum_mul]

private theorem torusWeights_fourier {N : ℕ} [NeZero N] (v : Site →₀ ℝ) (j : TorusSite N) :
    Phi44.torusFourier (fun y => (torusWeights v y : ℂ)) j = latticeFourier v (torusMomentumBZ j) := by
  simp only [Phi44.torusFourier, torusWeights, latticeFourier, Finsupp.sum, ofReal_sum,
    apply_ite Complex.ofReal, ofReal_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [exp_neg, centered_phase, ← exp_neg, mul_comm _ I]

/-- The pairing with a finitely supported lattice test uses the same Fourier
weight after periodization. Summing the coefficients over each residue
class also handles sides smaller than the support of the test. -/
public theorem coupling_stationary_periodic_pairing {N : ℕ} [NeZero N]
    (μ : Measure (TorusField N))
    (hI : ∀ x y, Integrable (fun φ => φ x * φ y) μ)
    (hshift : ∀ x y, (∫ φ, φ x * φ (y + x) ∂μ) = ∫ φ, φ 0 * φ y ∂μ)
    (v : Site →₀ ℝ) :
    (∫ φ, finsuppPairing v (periodize N φ) ^ 2 ∂μ) =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
        ‖latticeFourier v (torusMomentumBZ j)‖ ^ 2 * ∫ φ, ‖wave j φ‖ ^ 2 ∂μ := by
  simp_rw [← torusWeights_pairing]
  rw [coupling_stationary_torus_pairing μ hI hshift]
  simp only [torusWeights_fourier]


end Phi44.Proofs
