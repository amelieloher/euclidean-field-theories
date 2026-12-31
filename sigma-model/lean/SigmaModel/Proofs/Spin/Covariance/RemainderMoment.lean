module

public import SigmaModel.Proofs.Spin.Covariance.RemainderDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import SigmaModel.Proofs.Spin.Prediction.Tail

/-! L3704–L3707. Integrate the good-chord derivative estimate and the
arbitrarily small cutoff exceptional set. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory Bg SpinPredictionBounds
open scoped ENNReal

/-- Explicit measurable majorants for the local remainder derivative.
The inputs are the sixth size moment, the first remainder moment, and
a tail estimate at the half-cutoff. -/
theorem remainder_derivative_majorant {S : Finset Lattice} {n : ℕ}
    (μ : Measure (Config S n)) [IsProbabilityMeasure μ]
    (o : S) (b σ A T : ℝ) (hb : 1 < b) (hσ : 0 ≤ σ)
    (hA : 0 ≤ A) (_hT : 0 ≤ T) (k : ℕ)
    (N R : (S → Amb n) → Tensor n 1)
    (hN : SpinCOne N) (hR : SpinTestNear b R) (heq : SpinTensorEquivariant R)
    (hsemi : spinSemi o b 1 6 R ≤ ENNReal.ofReal (A*spinNoise b^3))
    (he : ∀ q : Config S n, spinGood b 1 q → N (ambientConfig q) = R (ambientConfig q))
    (hglobal : ∀ q y, spinSiteDeriv N q y ≤ ENNReal.ofReal (A*spinNoise b^2*σ^k))
    (hsize : Integrable (fun q => (spinSize o b 1 q).toReal^6) μ)
    (hsizei : (∫ q, (spinSize o b 1 q).toReal^6 ∂μ) ≤ T)
    (hvalue : Integrable (fun q => ‖N (ambientConfig q)‖) μ)
    (hvaluei : (∫ q, ‖N (ambientConfig q)‖ ∂μ) ≤ A*spinNoise b^3)
    (htail : ∀ y : S, σ^k*(μ {q | ¬ spinGood b (1/2) q}).toReal ≤
      (1+euclNorm (y.1-o.1))⁻¹^2) :
    ∃ d : S → Config S n → ℝ, (∀ y q, 0 ≤ d y q) ∧
      (∀ y q, spinSiteDeriv N q y ≤ ENNReal.ofReal (d y q)) ∧
      (∀ y, Integrable (d y) μ) ∧
      ∀ y, (∫ q, d y q ∂μ) ≤
        (4*A*T+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*A+A)*
          spinNoise b^2/(1+euclNorm (y.1-o.1))^2 := by
  classical
  let g := spinNoise b
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg₁ : g ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb.le)
  let a := (Fintype.card (Fin 1 → Fin n) : ℝ)^2
  let w := fun y : S => (1+euclNorm (y.1-o.1))^2
  have hw (y : S) : 0 < w y := by
    dsimp [w]
    have := ObsTorus.euclNorm_nonneg (y.1-o.1)
    positivity
  let s : Set (Config S n) := {q | ¬ spinGood b (1/2) q}
  have hs : MeasurableSet s := (spinGood_measurable b (1/2)).compl
  let d := fun y q => 4*A*g^2/w y*(spinSize o b 1 q).toReal^6 +
    (if y = o then a*‖N (ambientConfig q)‖ else 0) +
    s.indicator (fun _ => A*g^2*σ^k) q
  have hi₁ (y : S) : Integrable (fun q => 4*A*g^2/w y*(spinSize o b 1 q).toReal^6) μ :=
    hsize.const_mul _
  have hi₂ (y : S) : Integrable (fun q => if y = o then a*‖N (ambientConfig q)‖ else 0) μ := by
    by_cases hy : y = o
    · simpa [hy] using hvalue.const_mul a
    · simp [hy]
  have hi₃ : Integrable (s.indicator (fun _ : Config S n => A*g^2*σ^k)) μ :=
    (integrable_const _).indicator hs
  refine ⟨d,?_,?_,?_,?_⟩
  · intro y q
    dsimp [d]
    have h₁ : 0 ≤ 4*A*g^2/w y*(spinSize o b 1 q).toReal^6 := by positivity
    have h₂ : 0 ≤ (if y = o then a*‖N (ambientConfig q)‖ else 0) := by split <;> positivity
    have h₃ : 0 ≤ s.indicator (fun _ : Config S n => A*g^2*σ^k) q := by
      unfold Set.indicator
      split <;> positivity
    linarith
  · intro y q
    by_cases hq : spinGood b (1/2) q
    · have h := remainder_site_good o b 1 A hb hA N R hN hR heq hsemi he q hq y
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hqs : q ∉ s := by simpa [s] using hq
      dsimp only [d]
      rw [Set.indicator_of_notMem hqs]
      dsimp [a,w,g]
      simp only [Nat.cast_one,mul_one,add_zero]
      ring_nf
      exact le_rfl
    · have hqs : q ∈ s := hq
      refine (hglobal q y).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [d]
      rw [Set.indicator_of_mem hqs]
      have h₁ : 0 ≤ 4*A*g^2/w y*(spinSize o b 1 q).toReal^6 := by positivity
      have h₂ : 0 ≤ (if y = o then a*‖N (ambientConfig q)‖ else 0) := by split <;> positivity
      change A*g^2*σ^k ≤ _
      linarith
  · intro y
    exact ((hi₁ y).add (hi₂ y)).add hi₃
  · intro y
    have h' := htail y
    have hwi : (1+euclNorm (y.1-o.1))⁻¹^2 = (w y)⁻¹ := by simp [w,inv_pow]
    rw [hwi] at h'
    have htail' : μ.real s*(A*g^2*σ^k) ≤ A*g^2/w y := by
      have h := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ A*g^2)
      change (μ s).toReal*(A*g^2*σ^k) ≤ A*g^2/w y
      change A*g^2*(σ^k*(μ s).toReal) ≤ A*g^2*(w y)⁻¹ at h
      rw [div_eq_mul_inv]
      linarith only [h]
    have hmid : (∫ q, (if y = o then a*‖N (ambientConfig q)‖ else 0) ∂μ) ≤ a*A*g^2/w y := by
      by_cases hy : y = o
      · subst y
        simp only [ite_true,integral_const_mul]
        have hw₀ : w o = 1 := by simp [w,euclNorm]
        rw [hw₀,div_one]
        exact (mul_le_mul_of_nonneg_left hvaluei (by positivity)).trans (by
          nlinarith only [mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ a*A*g^2 by positivity)])
      · simp only [ite_eq_right hy,integral_zero]
        positivity
    have hfirst : (∫ q, 4*A*g^2/w y*(spinSize o b 1 q).toReal^6 ∂μ) ≤
        4*A*T*g^2/w y := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hsizei (by positivity)).trans_eq (by ring)
    change (∫ q, (4*A*g^2/w y*(spinSize o b 1 q).toReal^6+
      (if y = o then a*‖N (ambientConfig q)‖ else 0))+
      s.indicator (fun _ => A*g^2*σ^k) q ∂μ) ≤ _
    have hi12 : Integrable (fun q => 4*A*g^2/w y*(spinSize o b 1 q).toReal^6+
      (if y = o then a*‖N (ambientConfig q)‖ else 0)) μ := (hi₁ y).add (hi₂ y)
    rw [integral_add hi12 hi₃,integral_add (hi₁ y) (hi₂ y),
      integral_indicator hs,setIntegral_const,smul_eq_mul]
    change _ ≤ (4*A*T+a*A+A)*g^2/w y
    linarith only [hfirst,hmid,htail',
      show 4*A*T*g^2/w y+a*A*g^2/w y+A*g^2/w y = (4*A*T+a*A+A)*g^2/w y by ring]

end SigmaModel.SpinCovarianceProof
