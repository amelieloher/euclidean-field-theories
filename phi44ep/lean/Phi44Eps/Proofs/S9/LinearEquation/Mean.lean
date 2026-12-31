module

public import Phi44Eps.Proofs.S9.LinearEquation.Represent
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# The mean of a value along the backward path

Paper `paper/phi44eps.tex`, Step 1 of the proof of Theorem 9.10 (lines 3246–3263). The source `h_r = (F_ω)^r` and the directions `𝒥_r q_i` are random; by Lemma 9.11 the directions are integrals of unit tests with the weights
`B e^{-c|ρb - p_i|}`, `ρ = r/R`, and the amplitude `[F_ω]_b` has the moments e.src.pathsize. For a functional that is bounded by `G`, the mean of its value is at most
`C B^ℓ (1 + ρ^θ v)^{40ℓ} ∫ G(b) ∏ (1+δ_i)^{40ℓ} e^{-cδ_i} db`, `v = max_i [f]_{p_i}`, `δ_i = |ρb_i - p_i|` (`lintegral_value_le`).

The mean over the path and the integral over `b` are interchanged without a joint measurability of the amplitude: it varies by a bounded factor in unit balls (`lintegral_slow_comm_le`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open BackPath

variable {l : ℕ}

/-- `∑_i (1+[f]_{b_i})^{40ℓ}`, which is measurable in the path at every `b`. -/
private noncomputable def ampSum (f : Space → ℝ) (b : Fin l → Space) : ℝ≥0∞ := ∑ i, ENNReal.ofReal ((1 + c2Amplitude f (b i)) ^ (40 * l))

private theorem amp_le_ampSum (hl : 1 ≤ l) (f : Space → ℝ) (b : Fin l → Space) : amp f b ≤ ampSum f b := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => c2Amplitude f (b i))
  rw [amp, maxAmp, ← hi]
  exact single_le_sum (f := fun i => ENNReal.ofReal ((1 + c2Amplitude f (b i)) ^ (40 * l))) (fun _ _ => zero_le) (mem_univ i)

private theorem ampSum_slow {f : Space → ℝ} (hf : IsC2Source f) : Slow (ENNReal.ofReal (2 ^ (40 * l))) (ampSum f : (Fin l → Space) → ℝ≥0∞) := by
  intro a a' h
  rw [ampSum, ampSum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [c2Amplitude_nonneg f (a i)]) ((one_add_amplitude_shift hf (a i) (a' i)).trans ?_) _)
  exact mul_le_mul_of_nonneg_right (by linarith [h i]) (by linarith [c2Amplitude_nonneg f (a' i)])

/-- The weights in Lemma 9.11(i). -/
@[expose] noncomputable def pathWeight (B c ρ : ℝ) (p : Fin l → Space) : Fin l → Space → ℝ := fun i b => B * Real.exp (-(c * ‖ρ • b - p i‖))

private theorem isFamily_pathWeight {B c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (p : Fin l → Space) {q : Fin l → Space → Space → ℝ} (hq : ∀ i b, IsUnitTest b (q i b)) (hqm : ∀ i, Measurable (Function.uncurry (q i))) : IsFamily (pathWeight B c ρ p) q where
  decay := by
    refine ⟨|B| * Real.exp (c * ∑ i, ‖p i‖), c * ρ, mul_pos hc hρ, fun i b => ?_⟩
    rw [pathWeight, abs_mul, Real.abs_exp, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg B)
    have h1 : ‖p i‖ ≤ ∑ i, ‖p i‖ := single_le_sum (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    have h2 : ρ * ‖b‖ ≤ ‖ρ • b - p i‖ + ‖p i‖ := by
      have := norm_add_le (ρ • b - p i) (p i)
      rwa [sub_add_cancel, norm_smul, Real.norm_of_nonneg hρ.le] at this
    nlinarith
  measurable_weight i := by
    unfold pathWeight
    fun_prop
  test := hq
  measurable_test := hqm

private theorem prod_pathWeight (B c ρ : ℝ) (p b : Fin l → Space) : ∏ i, ENNReal.ofReal |pathWeight B c ρ p i (b i)| = ENNReal.ofReal (|B| ^ l) * ∏ i, tail c (ρ • b i - p i) := by
  have h (i : Fin l) : ENNReal.ofReal |pathWeight B c ρ p i (b i)| = ENNReal.ofReal |B| * tail c (ρ • b i - p i) := by rw [pathWeight, abs_mul, Real.abs_exp, ENNReal.ofReal_mul (abs_nonneg _), tail]
  simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow (abs_nonneg B)]

/-- The mean of `∑_i (1+[F_ω]_{b_i})^{40ℓ}`. -/
private theorem lintegral_ampSum_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Space → ℝ} {D κ : ℝ} (hκ : 0 ≤ κ) {ρ : ℝ} {f : Space → ℝ} {p : Fin l → Space}
    (hmom : ∀ i b, HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) (40 * l) (D * (1 + κ * c2Amplitude f (p i) * (1 + ‖ρ • b - p i‖)) ^ (40 * l))) (b : Fin l → Space) :
    ∫⁻ ω, ampSum (F ω) b ∂P ≤ ENNReal.ofReal (l * |D|) * ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) * ∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l)) := by
  have hv := maxAmp_nonneg f p
  have h1 (i : Fin l) : ∫⁻ ω, ENNReal.ofReal ((1 + c2Amplitude (F ω) (b i)) ^ (40 * l)) ∂P ≤ ENNReal.ofReal |D| * (ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) * ∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l))) := by
    obtain ⟨k1, k2⟩ := hmom i (b i)
    rw [← ofReal_integral_eq_lintegral_ofReal k1 (.of_forall fun ω => pow_nonneg (by linarith [c2Amplitude_nonneg (F ω) (b i)]) _), ← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg D)]
    refine ENNReal.ofReal_le_ofReal (k2.trans ?_)
    have h3 : 0 ≤ 1 + κ * c2Amplitude f (p i) * (1 + ‖ρ • b i - p i‖) := by have := c2Amplitude_nonneg f (p i); positivity
    refine (mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg h3 _)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg D))
    have h4 : (1 + ‖ρ • b i - p i‖) ^ (40 * l) ≤ ∏ i, (1 + ‖ρ • b i - p i‖) ^ (40 * l) := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun j _ => one_le_pow₀ (by linarith [norm_nonneg (ρ • b j - p j)]))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
    rw [← mul_pow]
    refine pow_le_pow_left₀ h3 ?_ _
    have h5 := mul_le_mul_of_nonneg_left (le_maxAmp f p i) hκ
    have h6 := norm_nonneg (ρ • b i - p i)
    nlinarith [mul_le_mul_of_nonneg_right h5 h6]
  have hm (i : Fin l) (_ : i ∈ univ) : AEMeasurable (fun ω => ENNReal.ofReal ((1 + c2Amplitude (F ω) (b i)) ^ (40 * l))) P := (hmom i (b i)).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  simp only [ampSum]
  rw [lintegral_finsetSum' _ hm]
  refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  ring

/-- **The mean of a value along the backward path.** -/
theorem lintegral_value_le (hl : 1 ≤ l) (D : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ {ε r : ℝ} {Φ : (Space → ℝ) → (Fin l → Space → ℝ) → ℝ} {G : (Fin l → Space) → ℝ≥0∞}, IsBoundedBy ε r Φ G → Measurable G →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Space → ℝ} {V : Ω → Fin l → Space → ℝ} {B c ρ κ : ℝ}, 0 < c → 0 < ρ → 0 ≤ κ → ∀ {f : Space → ℝ} {p : Fin l → Space},
      (∀ᵐ ω ∂P, IsC2Source (F ω) ∧ ∃ q : Fin l → Space → Space → ℝ, (∀ i b, IsUnitTest b (q i b)) ∧ (∀ i, Measurable (Function.uncurry (q i))) ∧ V ω = direction ε r (pathWeight B c ρ p) q) →
      (∀ i b, HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) (40 * l) (D * (1 + κ * c2Amplitude f (p i) * (1 + ‖ρ • b - p i‖)) ^ (40 * l))) →
      ∫⁻ ω, ENNReal.ofReal |Φ (scaled ε r (F ω)) (V ω)| ∂P ≤ ENNReal.ofReal (K * |B| ^ l) * ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) *
        ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l)) * tail c (ρ • b i - p i)) * G b := by
  refine ⟨2 ^ (40 * l) * 2 ^ (40 * l) * (l * |D| + 1), by positivity, ?_⟩
  intro ε r Φ G hΦ hG Ω _ P F V B c ρ κ hc hρ hκ f p hV hmom
  let w : (Fin l → Space) → ℝ≥0∞ := fun b => (∏ i, tail c (ρ • b i - p i)) * G b
  have hw : Measurable w := (Finset.measurable_prod _ fun i _ => (measurable_tail c).comp (by fun_prop)).mul hG
  have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal |Φ (scaled ε r (F ω)) (V ω)| ≤ ENNReal.ofReal (|B| ^ l) * ∫⁻ b, w b * ampSum (F ω) b := by
    filter_upwards [hV] with ω ⟨h2, q, h3, h4, h5⟩
    rw [h5, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (hΦ _ h2 _ _ (isFamily_pathWeight hc hρ p h3 h4)).trans (lintegral_mono fun b => ?_)
    rw [prod_pathWeight, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (amp_le_ampSum hl _ _) _) _
  have h2 := lintegral_slow_comm_le P volume (C := ENNReal.ofReal (2 ^ (40 * l))) ENNReal.ofReal_ne_top hw (Φ := fun ω => ampSum (F ω)) (hV.mono fun ω h => ampSum_slow h.1)
    fun b => Finset.aemeasurable_fun_sum _ fun i _ => (hmom i (b i)).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h2.trans (mul_le_mul_right (lintegral_mono fun b => mul_le_mul_right (lintegral_ampSum_le hκ hmom b) _) _)) _).trans ?_
  have h3 (b : Fin l → Space) : w b * (ENNReal.ofReal (l * |D|) * ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) * ∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l))) =
      ENNReal.ofReal (l * |D|) * ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) * ((∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l)) * tail c (ρ • b i - p i)) * G b) := by
    rw [prod_mul_distrib]
    simp only [w]
    ring
  simp only [h3]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (40 * l) * 2 ^ (40 * l) * (l * |D| + 1)), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (40 * l) * 2 ^ (40 * l)), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (40 * l))]
  generalize ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l)) * tail c (ρ • b i - p i)) * G b = J
  calc _ = ENNReal.ofReal (2 ^ (40 * l)) * ENNReal.ofReal (2 ^ (40 * l)) * ENNReal.ofReal (l * |D|) * ENNReal.ofReal (|B| ^ l) * ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) * J := by ring
    _ ≤ _ := by
      refine mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _) _) _
      linarith

end Phi44Eps.Proofs.LinearEq
