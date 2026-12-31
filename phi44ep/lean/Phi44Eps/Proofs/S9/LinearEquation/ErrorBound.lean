module

public import Phi44Eps.Proofs.S9.LinearEquation.Laws
import Phi44Eps.Proofs.S9.LinearEquation.ErrorPoint
import Phi44Eps.Proofs.S9.LinearEquation.Forcing
import Phi44Eps.Proofs.S9.LinearEquation.BlurMass
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The bound of the error term `S_R`

Paper `paper/phi44eps.tex`, lines 3167 and 3276–3282: in units of `r` the function `∂^ℓ S_r` of situation (a) is bounded by a function of the centres with the integral `C (N₁^{-2}+N₂^{-2}) r^{-2}` (`exists_error_bound`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm BackPath

variable {l : ℕ}

/-- `e^{-κ diam b}`. -/
private noncomputable def expDiam (κ : ℝ) (b : Fin l → Space) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(κ * configDiam b)))

private theorem measurable_expDiam (κ : ℝ) : Measurable (expDiam κ : (Fin l → Space) → ℝ≥0∞) := (continuous_configDiam.measurable.const_mul κ).neg.exp.ennreal_ofReal

private theorem expDiam_shift (κ : ℝ) : Invariant (expDiam κ : (Fin l → Space) → ℝ≥0∞) := fun b x => by rw [expDiam, expDiam, configDiam_add]

private theorem exists_expDiam_mass {κ : ℝ} (hκ : 0 < κ) (hl : 1 ≤ l) (hl9 : l ≤ 9) : ∃ P : ℝ, 0 ≤ P ∧ mass (expDiam κ : (Fin l → Space) → ℝ≥0∞) ≤ ENNReal.ofReal P := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 400 := ⟨_, rfl⟩
  obtain ⟨P, hP, h1⟩ := Derivatives.exists_pow_mul_exp_le hκ (p + 32)
  have hfin := lintegral_diam_lt_top (k := k) (by omega)
  set J := ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 32)⁻¹ ∂pinnedVolume (k + 1)
  refine ⟨P * J.toReal, by positivity, ?_⟩
  have h2 (b : Fin (k + 1) → Space) : weight b * expDiam κ b ≤ ENNReal.ofReal P * ENNReal.ofReal ((1 + configDiam b) ^ 32)⁻¹ := by
    have hd := configDiam_nonneg b
    have ht : 0 < 1 + configDiam b := by linarith
    have h3 := h1 _ hd
    rw [weight_eq, ← hp, expDiam, ← ENNReal.ofReal_mul (pow_nonneg ht.le _), ← ENNReal.ofReal_mul hP]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos ht 32), mul_right_comm, ← pow_add]
    exact h3
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hP, ENNReal.ofReal_toReal hfin.ne]

/-- **The bound of the error.** -/
theorem exists_error_bound (hl : 1 ≤ l) (hl8 : l ≤ 8) {c : ℝ} (hc : 0 < c) (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r : ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space), JetSeriesIntegral.Stmt →
    ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodLength ε N g lam r → HasCumulants ε N g lam r K c →
    ∃ G : (Fin l → Space) → ℝ≥0∞, Measurable G ∧ Invariant G ∧ IsBoundedBy ε r (twoLawErrorValue ε N g lam O r) G ∧ mass G ≤ ENNReal.ofReal C * twoLawError N r := by
  obtain ⟨B, hB, hpt⟩ := exists_error_point hc K hK
  have hκ : 0 < min c (1 / 4) / 2 := half_pos (lt_min hc (by norm_num))
  set κ := min c (1 / 4) / 2
  obtain ⟨P, hP, hmass⟩ := exists_expDiam_mass (l := l) hκ hl (by omega)
  refine ⟨B * P, by positivity, fun {ε N g lam r} O HJ hε H hC => ?_⟩
  have hM (i : Fin 2) := one_pos.trans_le (H.one_le i)
  let β (i : Fin 2) : ℝ := B * (N i * r)⁻¹ ^ 2
  have hβ (i : Fin 2) : 0 ≤ β i := by
    have := hM i
    positivity
  let G (i : Fin 2) (b : Fin l → Space) : ℝ≥0∞ := ENNReal.ofReal (β i) * expDiam κ b
  -- the values at unit tests
  have hval (i : Fin 2) (O : Space ≃ₗᵢ[ℝ] Space) {f : Space → ℝ} (hf : IsC2Source f) (b : Fin l → Space) (t : Fin l → Space → ℝ) (ht : ∀ j, IsUnitTest (b j) (t j)) :
      ENNReal.ofReal |errorJet ε N g lam i r l (unitSource ε (N i * r) (f ∘ O)) fun j => unitSource ε (N i * r) (t j ∘ O)| ≤ G i b * amp f b := by
    have h1 := hpt hε H hC i O hf hl hl8 b t ht
    have h2 := le_maxAmp f b ⟨0, hl⟩
    have h3 := c2Amplitude_nonneg f (b ⟨0, hl⟩)
    have h4 : (1 + c2Amplitude f (b ⟨0, hl⟩)) ^ 2 ≤ (1 + maxAmp f b) ^ (40 * l) := (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have hE := Real.exp_pos (-(κ * configDiam b))
    simp only [G]
    rw [expDiam, amp, ← ENNReal.ofReal_mul (hβ i), ← ENNReal.ofReal_mul (mul_nonneg (hβ i) hE.le)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (hβ i) hE.le)
  have hGm (i : Fin 2) : Measurable (G i) := (measurable_expDiam κ).const_mul _
  have hGmass (i : Fin 2) : mass (G i) ≤ ENNReal.ofReal (β i * P) := by
    simp only [G]
    rw [mass_const_mul ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (hβ i)]
    exact mul_le_mul_right hmass _
  have hnorm (i : Fin 2) : jetNorm ε (N i * r) (errorJet ε N g lam i r) l < ⊤ := by
    have h1 : jetNorm ε (N i * r) (errorJet ε N g lam i r) l ≤ mass (G i) := by
      rw [jetNorm, formNorm_eq_mass]
      refine lintegral_mono fun a => mul_le_mul_right (formSup_le fun x f hf q hq => ?_) _
      have h2 := hval i (LinearIsometryEquiv.refl ℝ Space) hf (fun i => x + a i) q hq
      have h3 : G i (fun i => x + a i) = G i a := by
        have := expDiam_shift κ a x
        simp only [G]
        rw [← this]
        simp only [add_comm x]
      rw [h3] at h2
      exact h2
    exact h1.trans_lt ((hGmass i).trans_lt ENNReal.ofReal_lt_top)
  have hbound (i : Fin 2) : IsBoundedBy ε r (fun h (v : Fin l → Space → ℝ) => (-1) ^ i.val * jetSeries (errorJet ε N g lam i r) (lawSource ε N O i h) (fun j => lawSource ε N O i (v j)) / 2) (G i) := by
    intro f hf a q haq
    have k := jetSeries_rotate HJ hε (H.one_le i) (O i) hl (fun h hh => linear_errorJet H hC hε i hl h hh) (hnorm i) hf haq
    dsimp only
    simp only [lawSource_scaled O _ (H.pos_law _) H.pos, lawSource_direction O _ (H.pos_law _) H.pos]
    rw [k.2.2]
    have h1 (X : ℝ) : |(-1) ^ i.val * X / 2| ≤ |X| := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two]
      linarith [abs_nonneg X]
    refine (ENNReal.ofReal_le_ofReal (h1 _)).trans ?_
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun b => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
    exact mul_le_mul_right (hval i (O i) hf b _ fun j => haq.test j (b j)) _
  refine ⟨fun b => G 0 b + G 1 b, (hGm 0).add (hGm 1), fun b x => ?_, ?_, ?_⟩
  · simp only [G]
    rw [expDiam_shift]
  · intro f hf a q haq
    have h1 := (hbound 0).add (hbound 1) (hGm 0) (hGm 1) f hf a q haq
    refine le_trans (le_of_eq ?_) h1
    rw [twoLawErrorValue, Fin.sum_univ_two, add_div]
  · rw [mass_add (hGm 0)]
    refine (add_le_add (hGmass 0) (hGmass 1)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (hβ 0) hP) (mul_nonneg (hβ 1) hP), twoLawError, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [β, mul_inv, mul_pow, inv_pow]
    ring

end Phi44Eps.Proofs.LinearEq
