module

public import Phi44.Proofs.P1.W2.Cutoff
public import Phi44.Proofs.P1.W2.Window
import Phi44.Proofs.P1.W2.Packing

/-! The Fourier form of the localized window bound, paper lines 3370–3379. -/

public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

/-- The window estimate for a rescaled cutoff and a separated frequency set,
expressed directly on the sum of translated Fourier windows. -/
theorem localizedFourierWindow (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type} [Countable ι] (γ : ι → ℂ)
      (p : ι → EuclideanSpace ℝ (Fin 4)),
      (Summable fun i => ‖γ i‖ ^ 2) → (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) →
      ∀ (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
        (a : EuclideanSpace ℝ (Fin 4)) (L : ℝ), 1 ≤ L →
      let K := 𝓕 (fun x => f (L⁻¹ • A (x - a)))
      ∫⁻ q, windowWeight (-s) q * ENNReal.ofReal (‖∑' i, γ i * K (q - p i)‖ ^ 2) ≤
        ENNReal.ofReal (B * L ^ 4) * ∑' i, ENNReal.ofReal (‖γ i‖ ^ 2) * windowWeight (-s) (p i) := by
  let E := EuclideanSpace ℝ (Fin 4)
  have hd : Module.finrank ℝ E = 4 := by simp [E]
  obtain ⟨C, hC, hdecay⟩ := fourierRescaledWindow_decay f 6
  obtain ⟨P, hP, hpack⟩ := separatedEnvelopeSum (μ := (volume : Measure E))
    (r := 6) (by rw [hd]; norm_num)
  obtain ⟨M, hM, hmoment⟩ := fourierRescaledWindow_moment f hs
  refine ⟨C * P * 2 ^ s * M, by positivity, ?_⟩
  intro ι _ γ p hγ hp A a L hL
  dsimp only
  let K := 𝓕 (fun x => f (L⁻¹ • A (x - a)))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hK : Measurable K := by
    let F : 𝓢(E, ℂ) := 𝓕 f
    have hF (q : E) : (𝓕 (⇑f)) q = F q :=
      (congrFun (SchwartzMap.fourier_coe f) q).symm
    have hKfun : K = fun q => Real.fourierChar (-⟪a, q⟫) •
        (L ^ Module.finrank ℝ E • F (L • A q)) := by
      funext q
      exact (fourierRescaledWindow (⇑f) A a q hL₀).trans (by rw [hF])
    rw [hKfun]
    have hp : Continuous (fun q : E => Real.fourierChar (-⟪a, q⟫)) :=
      Real.continuous_fourierChar.comp (by fun_prop)
    have hA : Continuous (fun q : E => L • A q) := A.continuous.const_smul L
    exact (hp.smul ((F.continuous.comp hA).const_smul (L ^ Module.finrank ℝ E))).measurable
  have hdec (q : E) : ‖K q‖ ≤ (L ^ 4 * C) * (1 + ‖q‖) ^ (-(6 : ℝ)) := by
    have h := hdecay A a q L hL₀
    change (1 + L * ‖q‖) ^ 6 * ‖K q‖ ≤ L ^ Module.finrank ℝ E * C at h
    rw [hd] at h
    have hnorm : (1 + ‖q‖) ^ 6 ≤ (1 + L * ‖q‖) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right (le_mul_of_one_le_left (norm_nonneg _) hL) _) 6
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans h).trans_eq' (mul_comm _ _)
  have hrow (q : E) (I : Finset ι) : ∑ i ∈ I, ‖K (q - p i)‖ ≤ L ^ 4 * C * P := by
    calc
      _ ≤ ∑ i ∈ I, (L ^ 4 * C) * (1 + ‖q - p i‖) ^ (-(6 : ℝ)) :=
        Finset.sum_le_sum fun i _ => hdec (q - p i)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hpack I p (fun i _ j _ hij => hp i j hij) q) (by positivity)
  let U := Real.sqrt (∑' i, ‖γ i‖ ^ 2)
  have hU (i : ι) : ‖γ i‖ ≤ U := Real.le_sqrt_of_sq_le
    (hγ.le_tsum i (fun j _ => sq_nonneg ‖γ j‖))
  have hsum (q : E) : Summable fun i => γ i * K (q - p i) := by
    apply Summable.of_norm
    refine summable_of_sum_le (c := U * (L ^ 4 * C * P)) (fun _ => norm_nonneg _) (fun I => ?_)
    calc
      _ ≤ ∑ i ∈ I, U * ‖K (q - p i)‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hU i) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow q I) (Real.sqrt_nonneg _)
  have hm : (∫⁻ q, windowWeight s q * ‖K q‖ₑ) ≤ ENNReal.ofReal M := by
    obtain ⟨hi, hI⟩ := hmoment A a L hL
    have he (q : E) : windowWeight s q * ‖K q‖ₑ =
        ENNReal.ofReal ((1 + ‖q‖ ^ 2) ^ s * ‖K q‖) := by
      rw [windowWeight, ENNReal.ofReal_mul (by positivity), ofReal_norm]
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal hI
  refine (windowTsum hs γ p hK (show 0 ≤ L ^ 4 * C * P by positivity) hrow hsum).trans ?_
  calc
    _ ≤ ENNReal.ofReal (L ^ 4 * C * P * 2 ^ s) * ENNReal.ofReal M * _ := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ 4 * C * P * (2 : ℝ) ^ s)]
      congr 2
      ring

end Phi44.Proofs.W2
