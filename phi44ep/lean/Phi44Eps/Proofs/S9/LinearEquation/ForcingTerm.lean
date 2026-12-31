module

public import Phi44Eps.Proofs.S9.LinearEquation.Push
public import Phi44Eps.Proofs.S9.LinearEquation.Split
import Phi44Eps.Proofs.S9.LinearEquation.PushFun
import Phi44Eps.Proofs.S9.LinearEquation.PushDecay
import Phi44Eps.Proofs.S9.LinearEquation.Localise
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One term of the forcing

Paper `paper/phi44eps.tex`, lines 3270–3274. For a set `I` of at least two indices the term `∂^{ℓ+1-|I|}T_r(h)[Q_r ∂^{|I|+1}W̄_r(h)[v_I], v_{I^c}]` is bounded, in units of `r`, by a multiple of `joined I A S`: `A` is the bound of the cumulants with a power of the diameter
from the amplitude, and `S` is the integrand of the norm of `T_{ℓ+1-|I|,r}` (`forcing_term`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm BackPath

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ}

theorem IsFamily.on {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ} (h : IsFamily a q) (I : Finset (Fin l)) : IsFamily (on I a) (on I q) := by
  obtain ⟨A, c, hc, h1⟩ := h.decay
  exact ⟨⟨A, c, hc, fun s => h1 _⟩, fun s => h.measurable_weight _, fun s => h.test _, fun s => h.measurable_test _⟩

/-- The bound of the cumulants with the power `(1+diam)^m` from the amplitude at the last point. -/
@[expose] noncomputable def pushBound (K c γ : ℝ) (m : ℕ) {k : ℕ} (b : Fin (k + 1) → Space) : ℝ≥0∞ := ENNReal.ofReal ((1 + configDiam b) ^ m) * blur K c γ b

theorem measurable_pushBound (K c γ : ℝ) (m : ℕ) {k : ℕ} : Measurable (pushBound K c γ m : (Fin (k + 1) → Space) → ℝ≥0∞) :=
  ((continuous_configDiam.measurable.const_add 1).pow_const m).ennreal_ofReal.mul (measurable_blur K c γ)

theorem pushBound_shift (K c γ : ℝ) (m : ℕ) {k : ℕ} : Invariant (pushBound K c γ m : (Fin (k + 1) → Space) → ℝ≥0∞) := fun b x => by rw [pushBound, pushBound, configDiam_add, blur_shift]

/-- The amplitudes of the two factors, seen from the points of the whole configuration. -/
private theorem amp_join_le {f : Space → ℝ} (hf : IsC2Source f) {I : Finset (Fin l)} (hI : 2 ≤ I.card) (b : Fin l → Space) (x : Space) :
    firstAmp f (by omega) (on I b) * amp f (join (on Iᶜ b) x) ≤ ENNReal.ofReal ((1 + configDiam (join (on I b) x)) ^ (40 * (Iᶜ.card + 1))) * amp f b := by
  have hm := maxAmp_nonneg f b
  have hd := configDiam_nonneg (join (on I b) x)
  have h1 (i : Fin l) := le_maxAmp f b i
  have h2 : 1 + maxAmp f (join (on Iᶜ b) x) ≤ (1 + configDiam (join (on I b) x)) * (1 + maxAmp f b) := by
    have h0 : 0 ≤ (1 + configDiam (join (on I b) x)) * (1 + maxAmp f b) - 1 := by nlinarith [mul_nonneg hd hm]
    have h3 : maxAmp f (join (on Iᶜ b) x) ≤ (1 + configDiam (join (on I b) x)) * (1 + maxAmp f b) - 1 := maxAmp_le h0 fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [join_last]
        have h4 := one_add_amplitude_shift hf x (on I b ⟨0, by omega⟩)
        have h5 : ‖x - on I b ⟨0, by omega⟩‖ ≤ configDiam (join (on I b) x) := by
          rw [norm_sub_rev]
          exact dist_join_le (on I b) x ⟨0, by omega⟩
        have h6 : c2Amplitude f (on I b ⟨0, by omega⟩) ≤ maxAmp f b := h1 _
        have h7 := c2Amplitude_nonneg f (on I b ⟨0, by omega⟩)
        have h8 : (1 + ‖x - on I b ⟨0, by omega⟩‖) * (1 + c2Amplitude f (on I b ⟨0, by omega⟩)) ≤ (1 + configDiam (join (on I b) x)) * (1 + maxAmp f b) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
      · rw [join_castSucc]
        have h4 : c2Amplitude f (on Iᶜ b i) ≤ maxAmp f b := h1 _
        nlinarith [mul_nonneg hd hm]
    linarith
  have h9 : c2Amplitude f (on I b ⟨0, by omega⟩) ≤ maxAmp f b := h1 _
  have h10 := c2Amplitude_nonneg f (on I b ⟨0, by omega⟩)
  have hcard : I.card + Iᶜ.card = l := by rw [card_add_card_compl, Fintype.card_fin]
  rw [firstAmp, amp, amp, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 := maxAmp_nonneg f (join (on Iᶜ b) x)
  refine (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith : _ ≤ 1 + maxAmp f b) 40) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [mul_pow, mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (pow_nonneg (by linarith) _)

private theorem tonelli_split (I : Finset (Fin l)) {V : Space × (Fin I.card → Space) → ℝ≥0∞} (hV : Measurable V) {B : (Fin Iᶜ.card → Space) × Space → ℝ≥0∞} (hB : Measurable B) {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    ∫⁻ b : Fin Iᶜ.card → Space, ∫⁻ x, L * ∫⁻ b', V (x, b') * B (b, x) = L * ∫⁻ b : Fin l → Space, ∫⁻ x, V (x, on I b) * B (on Iᶜ b, x) := by
  have hVB : Measurable fun p : ((Fin I.card → Space) × (Fin Iᶜ.card → Space)) × Space => V (p.2, p.1.1) * B (p.1.2, p.2) :=
    (hV.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul (hB.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [lintegral_on I (F := fun p => ∫⁻ x, V (x, p.1) * B (p.2, x)) hVB.lintegral_prod_right']
  simp only [lintegral_const_mul' L _ hL]
  congr 1
  have h6 (b : Fin Iᶜ.card → Space) : ∫⁻ x, ∫⁻ b', V (x, b') * B (b, x) = ∫⁻ b', ∫⁻ x, V (x, b') * B (b, x) := by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact hVB.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  simp only [h6]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact Measurable.lintegral_prod_right' (f := fun p : ((Fin Iᶜ.card → Space) × (Fin I.card → Space)) × Space => V (p.2, p.1.2) * B (p.1.1, p.2)) (hVB.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd))

/-- The integrand over the centres of `I^c` and the last point. -/
private noncomputable def outer (f : Space → ℝ) (a : Fin l → Space → ℝ) (I : Finset (Fin l)) (S : (Fin (Iᶜ.card + 1) → Space) → ℝ≥0∞) (p : (Fin Iᶜ.card → Space) × Space) : ℝ≥0∞ :=
  (∏ s, ENNReal.ofReal |on Iᶜ a s (p.1 s)|) * (S (join p.1 p.2) * amp f (join p.1 p.2))

/-- The integrand over the centres of `I`. -/
private noncomputable def inner' (K c γ : ℝ) (f : Space → ℝ) (a : Fin l → Space → ℝ) {I : Finset (Fin l)} (hk : 0 < I.card) (p : Space × (Fin I.card → Space)) : ℝ≥0∞ :=
  (∏ s, ENNReal.ofReal |on I a s (p.2 s)|) * (firstAmp f hk p.2 * blur K c γ (join p.2 p.1))

private theorem integrand_le {f : Space → ℝ} (hf : IsC2Source f) (γ : ℝ) (a : Fin l → Space → ℝ) {I : Finset (Fin l)} (hI : 2 ≤ I.card) (S : (Fin (Iᶜ.card + 1) → Space) → ℝ≥0∞) (b : Fin l → Space) :
    ∫⁻ x, inner' K c γ f a (I := I) (by omega) (x, on I b) * outer f a I S (on Iᶜ b, x) ≤ (∏ i, ENNReal.ofReal |a i (b i)|) * amp f b * joined I (pushBound K c γ (40 * (Iᶜ.card + 1))) S b := by
  have hp : (∏ i, ENNReal.ofReal |a i (b i)|) = (∏ s, ENNReal.ofReal |on I a s (on I b s)|) * ∏ s, ENNReal.ofReal |on Iᶜ a s (on Iᶜ b s)| := prod_on I fun i => ENNReal.ofReal |a i (b i)|
  have hpt : (∏ i, ENNReal.ofReal |a i (b i)|) * amp f b ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) (amp_ne_top f b)
  rw [joined, ← lintegral_const_mul' _ _ hpt]
  refine lintegral_mono fun x => ?_
  have h8 := amp_join_le hf hI b x
  simp only [inner', outer, pushBound]
  rw [hp]
  generalize ENNReal.ofReal ((1 + configDiam (join (on I b) x)) ^ (40 * (Iᶜ.card + 1))) = D at h8 ⊢
  generalize (∏ s, ENNReal.ofReal |on I a s (on I b s)|) = P₁
  generalize (∏ s, ENNReal.ofReal |on Iᶜ a s (on Iᶜ b s)|) = P₂
  generalize blur K c γ (join (on I b) x) = B
  generalize S (join (on Iᶜ b) x) = S'
  calc _ = P₁ * P₂ * (B * S') * (firstAmp f (by omega) (on I b) * amp f (join (on Iᶜ b) x)) := by ring
    _ ≤ P₁ * P₂ * (B * S') * (D * amp f b) := mul_le_mul_right h8 _
    _ = _ := by ring

/-- **One term of the forcing.** -/
theorem forcing_term (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (H : IsGoodLength ε N g lam r) (hC : HasCumulants ε N g lam r K c) (HJ : JetSeriesIntegral.Stmt) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hl8 : l ≤ 8)
    {I : Finset (Fin l)} (hI : 2 ≤ I.card) {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P)
    {C : ℝ} (hCh : ∀ (z : Space) (k : ℕ), k ≤ 4 → ‖iteratedFDeriv ℝ k (spaceHeatKernel 1) z‖ ≤ C * Real.exp (-‖z‖)) :
    IsBoundedBy ε r (fun h (v : Fin l → Space → ℝ) => twoLawValue ε N g lam O r h (Fin.snoc (α := fun _ => Space → ℝ) (on Iᶜ v) (twoLawPush ε N g lam O r h v I)))
      fun b => ENNReal.ofReal (12 * (|alphaExp ε * cutMass ε 1| * (12 * C * P)) * P) *
        joined I (pushBound K c (coupling ε N g lam r ^ (I.card / 2)) (40 * (Iᶜ.card + 1))) (formSup (twoLawForm ε N g lam O (Iᶜ.card + 1) r)) b := by
  intro f hf a q haq
  have hcard : I.card + Iᶜ.card = l := by rw [card_add_card_compl, Fintype.card_fin]
  have hP : 0 ≤ P := (hψ.jet 0).nonneg
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hCh 0 0 (by norm_num))
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set γ := coupling ε N g lam r ^ (I.card / 2)
  set Λ := |alphaExp ε * cutMass ε 1| * (12 * C * P) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hk : 0 < I.card := by omega
  let W : Space → ℝ≥0∞ := pushWeight K c γ hk f (on I a)
  have hWm : Measurable W := measurable_pushWeight K c γ hk hf (haq.on I).measurable_weight
  obtain ⟨A, c', hA, hc', hW⟩ := exists_pushWeight_le hC.nonneg hC.pos γ hk hf (haq.on I)
  have hWt (z : Space) : W z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW z)
  obtain ⟨φ, hφ, hjet, hpush⟩ := exists_push O H hC HJ hε hf haq hI (by omega) hψ hCh hWt
  let w : Space → ℝ := fun b => 3 * Λ * (W b).toReal
  have hw : Measurable w := hWm.ennreal_toReal.const_mul _
  obtain ⟨q', hq1, hq2, hq3⟩ := exists_tests hψ hφ hw fun b z hz => (hjet z).mono (by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWt b)) (pushWeight_near K c γ hk f (on I a) hz)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos 1).le] at h1
    have h2 : (W z).toReal ≤ 3 * (W b).toReal := h1.trans (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)
    calc Λ * (W z).toReal ≤ Λ * (3 * (W b).toReal) := mul_le_mul_of_nonneg_left h2 hΛ0
      _ = _ := by simp only [w]; ring)
  let a' : Space → ℝ := fun b => 4 * w b * P
  have ha' (b : Space) : a' b = 12 * Λ * P * (W b).toReal := by
    simp only [a', w]
    ring
  have ha0 (b : Space) : 0 ≤ a' b := by
    rw [ha']
    positivity
  have hfam := (haq.on Iᶜ).snoc ((hw.const_mul 4).mul_const P : Measurable a') hq1 hq2 ⟨12 * Λ * P * A, c', hc', fun b => by
    change |a' b| ≤ _
    rw [abs_of_nonneg (ha0 b), ha', mul_assoc (12 * Λ * P)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (hW b)) (by positivity)⟩
  have h1 := twoLawValue_bounded O HJ hε H (Nat.le_add_left 1 Iᶜ.card) (by omega) f hf _ _ hfam
  rw [direction_snoc, ← hq3 ε r, ← hpush] at h1
  refine h1.trans ?_
  -- the integral over the centres of `I^c`, the last point and the centres of `I`
  let S := formSup (twoLawForm ε N g lam O (Iᶜ.card + 1) r)
  have hS : Measurable S := measurable_formSup O H (Nat.le_add_left 1 _)
  have hB : Measurable (outer f a I S) := ((measurable_weights (haq.on Iᶜ).measurable_weight).comp measurable_fst).mul ((hS.comp measurable_join).mul ((measurable_amp hf).comp measurable_join))
  have hV : Measurable (inner' K c γ f a hk) := measurable_pushIntegrand K c γ hk hf (haq.on I).measurable_weight
  have hm : Measurable fun b : Fin (Iᶜ.card + 1) → Space => (∏ s, ENNReal.ofReal |(Fin.snoc (α := fun _ => Space → ℝ) (on Iᶜ a) a' : Fin (Iᶜ.card + 1) → Space → ℝ) s (b s)|) * (S b * amp f b) :=
    (measurable_weights hfam.measurable_weight).mul (hS.mul (measurable_amp hf))
  set L := ENNReal.ofReal (12 * Λ * P) with hL
  have h2 (b : Fin Iᶜ.card → Space) (x : Space) : (∏ s, ENNReal.ofReal |(Fin.snoc (α := fun _ => Space → ℝ) (on Iᶜ a) a' : Fin (Iᶜ.card + 1) → Space → ℝ) s (join b x s)|) * (S (join b x) * amp f (join b x)) =
      L * ∫⁻ b', inner' K c γ f a hk (x, b') * outer f a I S (b, x) := by
    have h3 : ENNReal.ofReal |a' x| = L * W x := by rw [abs_of_nonneg (ha0 x), ha', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hWt x)]
    have h4 : ∫⁻ b', inner' K c γ f a hk (x, b') * outer f a I S (b, x) = W x * outer f a I S (b, x) := lintegral_mul_const _ (hV.comp measurable_prodMk_left)
    rw [h4, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, join_castSucc, join_last, h3, outer]
    ring
  refine (lintegral_join hm).trans_le ?_
  simp only [h2]
  rw [tonelli_split I hV hB ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => (mul_le_mul_right (integrand_le hf γ a hI S b) L).trans_eq ?_
  ring

end Phi44Eps.Proofs.LinearEq
