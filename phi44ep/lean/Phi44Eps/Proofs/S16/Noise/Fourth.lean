module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Noise.Kernels
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.Variance
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Tower

/-!
# A weighted layer with fourth moments

Paper `paper/phi44eps.tex`, proof of e.obs.sigma (lines 6438–6445), for fixed `h_ρ = k`. With `Φ = E[(Y - f_{i-1})² | h_{ρ_i}] = (f_i - f_{i-1})² + ϑ_i` the inequality of Cauchy and Schwarz, used twice, gives
`E[wΦ] ≤ E[Φ]^{1/2} (E[w⁴]^{1/2} E[Φ²]^{1/2})^{1/2}`. Here `E[Φ] = E[ϑ_{i-1}]` and `E[Φ²] ≤ 16 E[Y⁴]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.NoiseLayer

section General

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]

theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `(∫ f)² ≤ ∫ f²` for a probability measure. -/
theorem sq_lintegral_le {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have key := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hf.pow_const 2) (aemeasurable_const (b := (1 : ℝ≥0∞))) (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [sq_half, ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at key
  exact (pow_le_pow_left' key 2).trans_eq (half_sq _)

/-- The fourth moment of a centred variable. -/
theorem lintegral_centred_le {μ : Measure E} [IsProbabilityMeasure μ] {Y : E → ℝ} (hY : Measurable Y) : ∫⁻ x, ‖Y x - ∫ y, Y y ∂μ‖ₑ ^ 4 ∂μ ≤ 16 * ∫⁻ x, ‖Y x‖ₑ ^ 4 ∂μ := by
  have h1 (a b : ℝ≥0∞) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := (4 : ℕ)) (by norm_num)
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast, show ((4 : ℕ) : ℝ) - 1 = (3 : ℕ) by norm_num, ENNReal.rpow_natCast] at h
    exact h.trans_eq (by norm_num)
  have m1 : Measurable fun x => ‖Y x‖ₑ := hY.enorm
  have h2 : ‖∫ y, Y y ∂μ‖ₑ ^ 4 ≤ ∫⁻ x, ‖Y x‖ₑ ^ 4 ∂μ := by
    have a1 := pow_le_pow_left' ((pow_le_pow_left' (enorm_integral_le_lintegral_enorm (μ := μ) Y) 2).trans (sq_lintegral_le m1.aemeasurable)) 2
    have a2 := a1.trans (sq_lintegral_le (m1.pow_const 2).aemeasurable)
    simpa only [← pow_mul] using a2
  calc _ ≤ ∫⁻ x, 8 * (‖Y x‖ₑ ^ 4 + ‖∫ y, Y y ∂μ‖ₑ ^ 4) ∂μ := lintegral_mono fun x => (pow_le_pow_left' (enorm_sub_le) 4).trans (h1 _ _)
    _ = 8 * (∫⁻ x, ‖Y x‖ₑ ^ 4 ∂μ + ‖∫ y, Y y ∂μ‖ₑ ^ 4) := by
      rw [lintegral_const_mul _ ((m1.pow_const 4).add_const _), lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 8 * (∫⁻ x, ‖Y x‖ₑ ^ 4 ∂μ + ∫⁻ x, ‖Y x‖ₑ ^ 4 ∂μ) := by gcongr
    _ = _ := by ring

/-- The inequality of Cauchy and Schwarz, twice, for a weight that depends on the middle variable. -/
theorem lintegral_weight_le (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ] (K : Kernel B E) [IsMarkovKernel K] {Y : E → ℝ} (hY : Measurable Y) {c : A → ℝ} (hc : Measurable c)
    {w : B → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ a, ∫⁻ b, w b * ∫⁻ y, ‖Y y - c a‖ₑ ^ 2 ∂K b ∂κ a ∂μ ≤ (∫⁻ a, ∫⁻ b, ∫⁻ y, ‖Y y - c a‖ₑ ^ 2 ∂K b ∂κ a ∂μ) ^ (1 / 2 : ℝ) *
      ((∫⁻ a, ∫⁻ b, w b ^ 4 ∂κ a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, ∫⁻ b, ∫⁻ y, ‖Y y - c a‖ₑ ^ 4 ∂K b ∂κ a ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let F (a : A) (b : B) : ℝ≥0∞ := ∫⁻ y, ‖Y y - c a‖ₑ ^ 2 ∂K b
  have m0 : Measurable fun p : (A × B) × E => ‖Y p.2 - c p.1.1‖ₑ := ((hY.comp measurable_snd).sub (hc.comp (measurable_fst.comp measurable_fst))).enorm
  have mF : Measurable fun p : A × B => F p.1 p.2 := Measurable.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft A K) (m0.pow_const 2)
  have mw : Measurable fun p : A × B => w p.2 := hw.comp measurable_snd
  have h1 (a : A) (b : B) : w b * F a b = F a b ^ (1 / 2 : ℝ) * (w b ^ 2 * F a b) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half, mul_left_comm, ← sq, half_sq]
  have h2 (a : A) (b : B) : w b ^ 2 * F a b = (w b ^ 4) ^ (1 / 2 : ℝ) * (F a b ^ 2) ^ (1 / 2 : ℝ) := by
    rw [sq_half, show w b ^ 4 = (w b ^ 2) ^ 2 by ring, sq_half]
  have k1 := lintegral_two_le μ κ (F := F) (G := fun a b => w b ^ 2 * F a b) mF ((mw.pow_const 2).mul mF)
  have k2 := lintegral_two_le μ κ (F := fun _ b => w b ^ 4) (G := fun a b => F a b ^ 2) (mw.pow_const 4) (mF.pow_const 2)
  simp only [← h1] at k1
  simp only [← h2] at k2
  refine k1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (k2.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)) (by norm_num)) _)
  refine lintegral_mono fun a => lintegral_mono fun b => ?_
  have m1 : Measurable fun y => ‖Y y - c a‖ₑ ^ 2 := ((hY.sub_const _).enorm).pow_const 2
  refine (sq_lintegral_le m1.aemeasurable).trans (le_of_eq (lintegral_congr fun y => ?_))
  ring

end General

variable {M : ObsModel}

/-- **A weighted layer for fixed `h_ρ = k`**, with the weight `w(h_s)` and a factor `r ≤ 1` in front of the conditional variance. -/
theorem fixed_weight (hM : M.IsAdmissible) {s s' ρ : ℝ} (h1 : M.s₀ < s) (h2 : s < s') (h3 : s' ≤ ρ) (k : M.Fld) {Y : M.Fld → ℝ} (mY : Measurable Y) (hY : MemLp Y 2 (M.etaLaw (.ofReal ρ) k))
    {w : M.Fld → ℝ} (mw : Measurable w) (hw : ∀ q, 0 ≤ w q) {r : ℝ} (hr : r ≤ 1) :
    ∫⁻ k', ∫⁻ q, .ofReal (w q * ((∫ η, Y η ∂M.etaLaw (.ofReal s) q - ∫ η, Y η ∂M.etaLaw (.ofReal s') k') ^ 2 + r * Var[Y; M.etaLaw (.ofReal s) q])) ∂M.obsLaw s (.ofReal s') k'
        ∂M.obsLaw s' (.ofReal ρ) k ≤
      (∫⁻ k', .ofReal (Var[Y; M.etaLaw (.ofReal s') k']) ∂M.obsLaw s' (.ofReal ρ) k) ^ (1 / 2 : ℝ) *
        ((∫⁻ q, .ofReal (w q) ^ 4 ∂M.obsLaw s (.ofReal ρ) k) ^ (1 / 2 : ℝ) * (16 * ∫⁻ η, ‖Y η‖ₑ ^ 4 ∂M.etaLaw (.ofReal ρ) k) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans h1
  have hs0' := hs0.trans h2
  have hρ := hs0'.trans_le h3
  have hb : IsChainBase (.ofReal ρ) k := (ObsResponse.isBase_ofReal hM ((h1.trans h2).trans_le h3) k).chain
  have hb' (k' : M.Fld) : IsChainBase (.ofReal s') k' := (ObsResponse.isBase_ofReal hM (h1.trans h2) k').chain
  have hP := isProbabilityMeasure_obsLaw hM s' (.ofReal ρ) k
  have hκ := isMarkovKernel_obsKernel hM s hs0'
  have hK := isMarkovKernel_obsKernel hM M.s₀ hs0
  have hK' := isMarkovKernel_obsKernel hM M.s₀ hs0'
  have eκ (k' : M.Fld) : M.obsLaw s (.ofReal s') k' = obsKernel M s s' k' := (obsKernel_apply hM s hs0' k').symm
  have eK (q : M.Fld) : M.etaLaw (.ofReal s) q = obsKernel M M.s₀ s q := (obsKernel_apply hM M.s₀ hs0 q).symm
  have eK' (q : M.Fld) : M.etaLaw (.ofReal s') q = obsKernel M M.s₀ s' q := (obsKernel_apply hM M.s₀ hs0' q).symm
  have mix (k' : M.Fld) : M.etaLaw (.ofReal s') k' = obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal s') k' := obsLaw_eq_comp hM (hb' k') h0 h1.le (ENNReal.ofReal_le_ofReal h2.le)
  have mix' : M.etaLaw (.ofReal ρ) k = obsKernel M M.s₀ s' ∘ₘ M.obsLaw s' (.ofReal ρ) k := obsLaw_eq_comp hM hb h0 (h1.trans h2).le (ENNReal.ofReal_le_ofReal h3)
  have mixs : M.obsLaw s (.ofReal ρ) k = obsKernel M s s' ∘ₘ M.obsLaw s' (.ofReal ρ) k := obsLaw_eq_comp hM hb hs0 h2.le (ENNReal.ofReal_le_ofReal h3)
  let c (k' : M.Fld) : ℝ := ∫ η, Y η ∂M.etaLaw (.ofReal s') k'
  have mc : Measurable c := by
    have := (mY.stronglyMeasurable.integral_kernel (κ := obsKernel M M.s₀ s')).measurable
    simpa only [← eK'] using this
  -- the pointwise bound
  have pt (k' q : M.Fld) : ENNReal.ofReal (w q * ((∫ η, Y η ∂M.etaLaw (.ofReal s) q - c k') ^ 2 + r * Var[Y; M.etaLaw (.ofReal s) q])) ≤ .ofReal (w q) * ∫⁻ η, ‖Y η - c k'‖ₑ ^ 2 ∂obsKernel M M.s₀ s q := by
    have hPq := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) q
    have hYq : MemLp Y 2 (M.etaLaw (.ofReal s) q) := memLp_of_finer hM h1 (h2.trans_le h3) hY q
    have hYc : MemLp (fun η => Y η - c k') 2 (M.etaLaw (.ofReal s) q) := hYq.sub (memLp_const _)
    have e1 : ∫ η, (Y η - c k') ^ 2 ∂M.etaLaw (.ofReal s) q = (∫ η, Y η ∂M.etaLaw (.ofReal s) q - c k') ^ 2 + Var[Y; M.etaLaw (.ofReal s) q] := by
      have e2 := variance_eq_sub hYc
      rw [variance_sub_const mY.aestronglyMeasurable, integral_sub (hYq.integrable one_le_two) (integrable_const _), integral_const, probReal_univ, one_smul] at e2
      rw [e2]
      simp only [Pi.pow_apply]
      ring
    have e3 : ∫⁻ η, ‖Y η - c k'‖ₑ ^ 2 ∂obsKernel M M.s₀ s q = .ofReal (∫ η, (Y η - c k') ^ 2 ∂M.etaLaw (.ofReal s) q) := by
      rw [← eK, ofReal_integral_eq_lintegral_ofReal hYc.integrable_sq (.of_forall fun η => sq_nonneg _)]
      refine lintegral_congr fun η => ?_
      rw [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
    rw [e3, e1, ← ENNReal.ofReal_mul (hw q)]
    have hv := variance_nonneg Y (M.etaLaw (.ofReal s) q)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left hv hr) _) (hw q))
  have key := lintegral_weight_le (M.obsLaw s' (.ofReal ρ) k) (obsKernel M s s') (obsKernel M M.s₀ s) mY mc mw.ennreal_ofReal
  simp only [eκ]
  refine (lintegral_mono fun k' => lintegral_mono fun q => pt k' q).trans (key.trans ?_)
  -- the three factors
  have bnd {G : M.Fld → ℝ≥0∞} (hG : Measurable G) (k' : M.Fld) : ∫⁻ q, ∫⁻ η, G η ∂obsKernel M M.s₀ s q ∂obsKernel M s s' k' = ∫⁻ η, G η ∂M.etaLaw (.ofReal s') k' := by
    rw [mix, Measure.lintegral_bind (obsKernel M M.s₀ s).measurable.aemeasurable hG.aemeasurable, eκ]
  have mG (k' : M.Fld) (n : ℕ) : Measurable fun η => ‖Y η - c k'‖ₑ ^ n := ((mY.sub_const _).enorm).pow_const n
  have f1 : ∫⁻ k', ∫⁻ q, ∫⁻ η, ‖Y η - c k'‖ₑ ^ 2 ∂obsKernel M M.s₀ s q ∂obsKernel M s s' k' ∂M.obsLaw s' (.ofReal ρ) k = ∫⁻ k', .ofReal (Var[Y; M.etaLaw (.ofReal s') k']) ∂M.obsLaw s' (.ofReal ρ) k := by
    have hY' : MemLp Y 2 (obsKernel M M.s₀ s' ∘ₘ M.obsLaw s' (.ofReal ρ) k) := by rwa [← mix']
    refine lintegral_congr_ae ((ObsResponse.ae_memLp hY').mono fun k' h4 => ?_)
    rw [← eK'] at h4
    have hPk := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s') k'
    simp only [bnd (mG k' 2)]
    rw [h4.ofReal_variance_eq]
    rfl
  have f2 : ∫⁻ k', ∫⁻ q, ENNReal.ofReal (w q) ^ 4 ∂obsKernel M s s' k' ∂M.obsLaw s' (.ofReal ρ) k = ∫⁻ q, .ofReal (w q) ^ 4 ∂M.obsLaw s (.ofReal ρ) k := by
    rw [mixs, Measure.lintegral_bind (obsKernel M s s').measurable.aemeasurable (mw.ennreal_ofReal.pow_const 4).aemeasurable]
  have f3 : ∫⁻ k', ∫⁻ q, ∫⁻ η, ‖Y η - c k'‖ₑ ^ 4 ∂obsKernel M M.s₀ s q ∂obsKernel M s s' k' ∂M.obsLaw s' (.ofReal ρ) k ≤ 16 * ∫⁻ η, ‖Y η‖ₑ ^ 4 ∂M.etaLaw (.ofReal ρ) k := by
    have m4 : Measurable fun η => ‖Y η‖ₑ ^ 4 := mY.enorm.pow_const 4
    rw [mix', Measure.lintegral_bind (obsKernel M M.s₀ s').measurable.aemeasurable m4.aemeasurable, ← lintegral_const_mul _ (m4.lintegral_kernel (κ := obsKernel M M.s₀ s'))]
    refine lintegral_mono fun k' => ?_
    have hPk := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s') k'
    simp only [bnd (mG k' 4)]
    rw [← eK']
    exact lintegral_centred_le mY
  rw [f1, f2]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.rpow_le_rpow f3 (by norm_num)) _) (by norm_num)) _

end Phi44Eps.Proofs.NoiseLayer
