module

public import SigmaModel.Proofs.Spin.Source.GaussianNormMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! L3683–L3687. A polynomial supremum bound on a growing auxiliary
Gaussian chart gives finite moments with a fixed power of the log scale. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory Bg SpinSource
open scoped ENNReal NNReal

/-- A fixed natural moment of a polynomially bounded test costs a fixed
power of the log scale, uniformly in the growing finite coordinate set. -/
theorem gaussian_growth_lp (p m d : ℕ) (hp : 0 < p) (hm : 0 < m)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
        (P : Matrix I I ℝ) (u : I → ℝ) (σ : ℝ), 1 ≤ σ →
      P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |u i| ≤ K*σ^12) →
      (Fintype.card I : ℝ) ≤ K*σ^20 →
      ∀ f : (I → ℝ) → E, StronglyMeasurable f →
      (∀ z, ‖f z‖ ≤ K*σ^d*(1+‖z‖)^m) →
      MemLp f (p : ℝ≥0∞) (gaussianCoords u P) ∧
      eLpNorm f (p : ℝ≥0∞) (gaussianCoords u P) ≤
        ENNReal.ofReal (C*σ^(d*p+20+12*(m*p))) := by
  obtain ⟨D,hD,HD⟩ := gaussian_sup_moment (m*p) (Nat.mul_pos hm hp) K (by linarith)
  let C := K^p * 2^(m*p) * (1 + D*K*K^(m*p))
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hK) (one_le_pow₀ (by norm_num)))
        (by linarith [show 0 ≤ D*K*K^(m*p) by positivity])
  refine ⟨C,hC,?_⟩
  intro I E _ _ _ P u σ hσ hP hdiag hmean hcard f hf hfg
  let μ := gaussianCoords u P
  let r := m*p
  let Q := K^p * σ^(d*p) * 2^r
  obtain ⟨hI,hM⟩ := HD P u hP hdiag (K*σ^12)
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hσ)) hmean
  have hpoint (z : I → ℝ) : ‖f z‖^p ≤ Q*(1+‖z‖^r) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hfg z) p
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at h
    refine h.trans ?_
    have hnorm : (1+‖z‖)^r ≤ 2^r*(1+‖z‖^r) := by
      by_cases hz : ‖z‖ ≤ 1
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖z‖ ≤ 2) r).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg z) r]))
      · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖)
          (by linarith : 1+‖z‖ ≤ 2*‖z‖) r
        rw [mul_pow] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left zero_le_one) (by positivity))
    dsimp [Q,r]
    calc
      _ ≤ K^p*σ^(d*p)*(2^(m*p)*(1+‖z‖^(m*p))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by ring
  have hdom : Integrable (fun z => Q*(1+‖z‖^r)) μ :=
    ((integrable_const _).add hI).const_mul Q
  have hpow : Integrable (fun z => ‖f z‖^p) μ := hdom.mono'
    (hf.norm.pow p).aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hpoint z)
  have hmoment : (∫ z, ‖f z‖^p ∂μ) ≤ C*σ^(d*p+20+12*r) := by
    refine (integral_mono hpow hdom hpoint).trans ?_
    rw [integral_const_mul,integral_add (integrable_const _) hI,integral_const,probReal_univ,
      one_smul]
    have hM' := hM.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard hD.le) (by positivity : 0 ≤ (K*σ^12)^r))
    have hs : 1 ≤ σ^(20+12*r) := one_le_pow₀ hσ
    calc
      _ ≤ Q*(1+D*(K*σ^20)*(K*σ^12)^r) := by
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hM') (by positivity [Q])
      _ = Q*(1+D*K*K^r*σ^(20+12*r)) := by rw [mul_pow,← pow_mul,pow_add]; ring
      _ ≤ Q*((1+D*K*K^r)*σ^(20+12*r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity [Q])
        nlinarith only [hs]
      _ = _ := by dsimp [C,Q,r]; rw [pow_add]; ring
  have hp₀ : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp' : (p:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  let B := C*σ^(d*p+20+12*r)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hσ)
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := p) (by exact_mod_cast hp.ne')
    hf.aestronglyMeasurable
  simp only [ENNReal.coe_natCast,NNReal.coe_natCast] at h
  have he : (eLpNorm f (p:ℝ≥0∞) μ)^((p:ℕ):ℝ) ≤ ENNReal.ofReal B := by
    rw [h]
    simp_rw [← ofReal_norm, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hpow (ae_of_all _ fun z => by positivity)]
    exact ENNReal.ofReal_le_ofReal hmoment
  have hbound : eLpNorm f (p:ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
    apply (ENNReal.rpow_le_rpow_iff (by exact_mod_cast hp : (0:ℝ) < p)).1
    refine he.trans ?_
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by linarith : 0 ≤ B)]
    exact ENNReal.ofReal_le_ofReal (le_self_pow₀ hB hp.ne')
  have hmem : MemLp f (p:ℝ≥0∞) μ := by
    exact memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top)
  exact And.intro hmem hbound

end SigmaModel.SpinCovarianceProof
