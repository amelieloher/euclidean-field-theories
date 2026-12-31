module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.TwoGrad.DivergenceBound

/-!
The variational comparison at the shorter length in Lemma 13.9.
The two conjugate trial functions cancel the sine in the shift form.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.SmallMomentumAux

variable {L : ℕ} [NeZero L]

private theorem domain_conj {μ : Measure (TorusField L)} {F G}
    (h : HpFormDomain L μ F G) :
    HpFormDomain L μ (fun x => conj (F x)) (fun x i => conj (G x i)) :=
  by
  refine ⟨TwoGrad.weakGrad_conj h.1, ?_⟩
  have hc : MemLp (fun φ => conj ((φ 0 : ℂ) * F φ)) 2 μ := h.2.star
  simpa only [map_mul, Complex.conj_ofReal] using hc

omit [NeZero L] in
private theorem sqNorm_conj {μ : Measure (TorusField L)} (F : TorusField L → ℂ) :
    sqNorm μ (fun x => conj (F x)) = sqNorm μ F := by
  simp only [sqNorm, enorm_eq_nnnorm, RCLike.nnnorm_conj]

omit [NeZero L] in
private theorem sqNorm_integral {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (h : MemLp F 2 μ) : (sqNorm μ F).toReal = ∫ φ, ‖F φ‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (h.aestronglyMeasurable.norm.pow 2), sqNorm]
  congr 1
  apply lintegral_congr
  intro φ
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem pair_norm_le (a b : ℂ) (t : ℝ) :
    ‖a - Complex.exp (Complex.I * (t : ℂ)) * b‖ ^ 2 +
      ‖conj a - Complex.exp (Complex.I * (t : ℂ)) * conj b‖ ^ 2 ≤
    2 * ‖a - b‖ ^ 2 + 2 * (1 - Real.cos t) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let z := Complex.exp (Complex.I * (t : ℂ))
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]
  have hre : z.re = Real.cos t := by simp [z, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  change ‖a - z * b‖ ^ 2 + ‖conj a - z * conj b‖ ^ 2 ≤ _
  simp only [← Complex.normSq_eq_norm_sq]
  have he : Complex.normSq (a - z * b) + Complex.normSq (conj a - z * conj b) =
      2 * Complex.normSq (a - b) + 2 * (1 - z.re) *
        (Complex.normSq a + Complex.normSq b - Complex.normSq (a - b)) := by
    simp only [Complex.normSq_sub, Complex.normSq_conj, hz, map_mul,
      Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [he, hre]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (Complex.normSq_nonneg (a - b))]

omit [NeZero L] in
private theorem pair_integral_le (t : ℝ) {μ : Measure (TorusField L)}
    {F B : TorusField L → ℂ} (hF : MemLp F 2 μ) (hB : MemLp B 2 μ)
    (hBint : ∫ φ, ‖B φ‖ ^ 2 ∂μ = ∫ φ, ‖F φ‖ ^ 2 ∂μ) :
    let z := Complex.exp (Complex.I * (t : ℂ))
    (sqNorm μ (fun φ => F φ - z * B φ)).toReal +
      (sqNorm μ (fun φ => conj (F φ) - z * conj (B φ))).toReal ≤
      2 * (sqNorm μ (fun φ => F φ - B φ)).toReal +
        (4 * (1 - Real.cos t)) * (sqNorm μ F).toReal := by
  let z := Complex.exp (Complex.I * (t : ℂ))
  change (sqNorm μ (fun φ => F φ - z * B φ)).toReal +
    (sqNorm μ (fun φ => conj (F φ) - z * conj (B φ))).toReal ≤ _
  have h₁ : MemLp (fun φ => F φ - z * B φ) 2 μ := hF.sub (hB.const_smul z)
  have h₂ : MemLp (fun φ => conj (F φ) - z * conj (B φ)) 2 μ :=
    hF.star.sub (hB.star.const_smul z)
  have h₀ : MemLp (fun φ => F φ - B φ) 2 μ := hF.sub hB
  rw [sqNorm_integral h₁, sqNorm_integral h₂, sqNorm_integral h₀, sqNorm_integral hF]
  have hi {u : TorusField L → ℂ} (hu : MemLp u 2 μ) :
      Integrable (fun φ => ‖u φ‖ ^ 2) μ := hu.integrable_norm_pow (by norm_num)
  rw [← integral_add (hi h₁) (hi h₂)]
  calc
    _ ≤ ∫ φ, 2 * ‖F φ - B φ‖ ^ 2 + 2 * (1 - Real.cos t) * (‖F φ‖ ^ 2 + ‖B φ‖ ^ 2) ∂μ :=
      integral_mono ((hi h₁).add (hi h₂))
        (((hi h₀).const_mul 2).add (((hi hF).add (hi hB)).const_mul _))
        (fun φ => pair_norm_le (F φ) (B φ) t)
    _ = _ := by
      have he : Integrable (fun φ => 2 * (1 - Real.cos t) * (‖F φ‖ ^ 2 + ‖B φ‖ ^ 2)) μ :=
        ((hi hF).add (hi hB)).const_mul _
      rw [integral_add ((hi h₀).const_mul 2) he, integral_const_mul, integral_const_mul,
        integral_add (hi hF) (hi hB), hBint]
      ring

private theorem pair_shift_le (mass g t : ℝ) (y : TorusSite L) {F : TorusField L → ℂ}
    (hF : MemLp F 2 (torusGibbs L mass g)) :
    let μ := torusGibbs L mass g
    let B := torusShift L y F
    (sqNorm μ (fun φ => F φ - Complex.exp (Complex.I * (t : ℂ)) * B φ)).toReal +
      (sqNorm μ (fun φ => conj (F φ) - Complex.exp (Complex.I * (t : ℂ)) * conj (B φ))).toReal ≤
      2 * (sqNorm μ (fun φ => F φ - B φ)).toReal +
        (4 * (1 - Real.cos t)) * (sqNorm μ F).toReal := by
  let μ := torusGibbs L mass g
  let e (φ : TorusField L) (x : TorusSite L) := φ (x + y)
  have he : MeasurePreserving e μ μ := measurePreserving_torusGibbs_shift mass g y
  have hB : MemLp (F ∘ e) 2 μ := hF.comp_measurePreserving he
  have hBint : ∫ φ, ‖(F ∘ e) φ‖ ^ 2 ∂μ = ∫ φ, ‖F φ‖ ^ 2 ∂μ := by
    calc
      _ = ∫ φ, ‖F φ‖ ^ 2 ∂(Measure.map e μ) :=
        (integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hF.aestronglyMeasurable.norm.pow 2)).symm
      _ = _ := by rw [he.map_eq]
  exact pair_integral_le t hF hB hBint

private theorem pair_form_le (mass g : ℝ) (p : Fin 4 → ℝ) {F G}
    (h : HpFormDomain L (torusGibbs L mass g) F G) :
    let μ := torusGibbs L mass g
    hpForm L μ mass g p F G + hpForm L μ mass g p (fun φ => conj (F φ)) (fun φ x => conj (G φ x)) ≤
      2 * hpForm L μ mass g 0 F G + 2 * latticeSymbol p * (sqNorm μ F).toReal := by
  dsimp only
  have hu := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun k _ => pair_shift_le mass g (p k) (unitSite k) h.1.1)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hu
  simp only [hpForm, latticeSymbol, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, torusShift, Complex.norm_conj, sqNormField,
    enorm_eq_nnnorm, RCLike.nnnorm_conj]
  simp only [torusShift] at hu
  linarith only [hu]

/-- Comparison from the two trials at momentum q and the same minimizer at a smaller rate t. -/
public theorem variational_comparison (mass g : ℝ) (q : Fin 4 → ℝ) {s t a b d : ℝ}
    (hst : t < s)
    (ha : IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L mass g) F G ∧
      meanC (torusGibbs L mass g) F = 1 ∧
      v = hpForm L (torusGibbs L mass g) mass g 0 F G + s * (sqNorm (torusGibbs L mass g) F).toReal} a)
    (hb : IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L mass g) F G ∧
      meanC (torusGibbs L mass g) F = 1 ∧
      v = hpForm L (torusGibbs L mass g) mass g q F G + s * (sqNorm (torusGibbs L mass g) F).toReal} b)
    (hd : IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L mass g) F G ∧
      meanC (torusGibbs L mass g) F = 1 ∧
      v = hpForm L (torusGibbs L mass g) mass g 0 F G + t * (sqNorm (torusGibbs L mass g) F).toReal} d) :
    b - a ≤ latticeSymbol q * ((a - d) / (s - t)) := by
  obtain ⟨F, G, hF, hm, hmin⟩ := ha.1
  have hmc : meanC (torusGibbs L mass g) (fun φ => conj (F φ)) = 1 := by
    simp only [meanC] at hm ⊢
    rw [integral_conj, hm, map_one]
  have hb₁ := hb.2 ⟨F, G, hF, hm, rfl⟩
  have hb₂ := hb.2 ⟨_, _, domain_conj hF, hmc, rfl⟩
  have hd₁ := hd.2 ⟨F, G, hF, hm, rfl⟩
  rw [sqNorm_conj] at hb₂
  have hn : (sqNorm (torusGibbs L mass g) F).toReal ≤ (a - d) / (s - t) := by
    apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
    linarith only [hmin, hd₁]
  have hpair := pair_form_le mass g q hF
  have hω : 0 ≤ latticeSymbol q :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one (q k)))
  refine (show b - a ≤ latticeSymbol q * (sqNorm (torusGibbs L mass g) F).toReal from ?_).trans
    (mul_le_mul_of_nonneg_left hn hω)
  linarith only [hmin, hb₁, hb₂, hpair]

end Phi44.Proofs.SmallMomentumAux
