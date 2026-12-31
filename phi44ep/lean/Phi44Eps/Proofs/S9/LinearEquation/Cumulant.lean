module

public import Phi44Eps.Proofs.S9.LinearEquation.Laws
public import Phi44Eps.Proofs.S9.LinearEquation.Split
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# The cumulants of the two laws on unit tests

Paper `paper/phi44eps.tex`, lines 3270–3272: by Propositions 9.3 and 9.4 `|∂^{j+1}W̄_r(h)[…]| ≤ C ḡ_r^{⌊j/2⌋} (1+[f]_{b_1})^{40} (1+diam)^{-N}` for unit tests at the points of a configuration, in units of `r` (`HasCumulants.value_le`). The function
`cum` of the configuration is the smaller one of this bound and of an exponential one. `blur` is its mean over the position of the last point.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm BackPath

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ}

/-! ### Unit tests and unit probes -/

private theorem scaled_sub {M : ℝ} (hM : 0 < M) (z : Site) (p : Space) : ‖siteToSpace z - M • p‖ = M * ‖scaledSite M z - p‖ := by
  have h : siteToSpace z - M • p = M • (scaledSite M z - p) := by rw [scaledSite, smul_sub, smul_inv_smul₀ hM.ne']
  rw [h, norm_smul, Real.norm_of_nonneg hM.le]

private theorem rotate_sub (O : Space ≃ₗᵢ[ℝ] Space) (z p : Space) : ‖z - O.symm p‖ = ‖O z - p‖ := by
  rw [← O.norm_map, map_sub, O.apply_symm_apply]

theorem unitProbe_rotate (O : Space ≃ₗᵢ[ℝ] Space) {M : ℝ} (hM : 0 < M) {p : Space} {q : Space → ℝ} (hq : IsUnitTest p q) : IsUnitProbe ε M (M • O.symm p) (unitSource ε M (q ∘ O)) := by
  have hν : 0 < M ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hM _
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · rw [unitSource, abs_mul, abs_of_pos hν]
    have h1 := hq.bound 0 (by norm_num) Fin.elim0 (O (scaledSite M z))
    rw [coordDeriv, iteratedFDeriv_zero_apply] at h1
    exact mul_le_of_le_one_right hν.le h1
  · rw [scaled_sub hM, rotate_sub] at hz
    rw [unitSource, Function.comp_apply, hq.eq_zero _ (by nlinarith), mul_zero]

theorem amplitude_rotate_le (O : Space ≃ₗᵢ[ℝ] Space) {M : ℝ} (hM : 0 < M) {f : Space → ℝ} (hf : IsC2Source f) (p : Space) : sourceAmplitude ε M (M • O.symm p) (unitSource ε M (f ∘ O)) ≤ c2Amplitude f p := by
  have hν : 0 < M ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hM _
  refine ciSup_le fun z => ?_
  have h1 := abs_coordDeriv_le_amplitude hf p (Nat.zero_le 2) Fin.elim0 (O (scaledSite M z))
  rw [coordDeriv, iteratedFDeriv_zero_apply] at h1
  dsimp only
  rw [scaled_sub hM, mul_div_cancel_left₀ _ hM.ne', unitSource, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hM _), Real.rpow_neg hM.le, mul_inv_cancel_left₀ hν.ne', rotate_sub, div_le_iff₀ (by positivity)]
  exact h1

theorem configDiam_rotate (O : Space ≃ₗᵢ[ℝ] Space) {m : ℕ} (b : Fin m → Space) : configDiam (fun i => O.symm (b i)) = configDiam b := by
  refine le_antisymm (configDiam_le (configDiam_nonneg b) fun i j => ?_) (configDiam_le (configDiam_nonneg _) fun i j => ?_)
  · rw [← map_sub, O.symm.norm_map]
    exact dist_le_configDiam b i j
  · have h := dist_le_configDiam (fun i => O.symm (b i)) i j
    rwa [← map_sub, O.symm.norm_map] at h

/-! ### The bound -/

/-- The bound of the cumulants, a function of the diameter. -/
@[expose] noncomputable def cum (K c γ : ℝ) {m : ℕ} (b : Fin m → Space) : ℝ≥0∞ := ENNReal.ofReal (K * min (γ * ((1 + configDiam b) ^ 800)⁻¹) (Real.exp (-(c * configDiam b))))

theorem measurable_cum (K c γ : ℝ) {m : ℕ} : Measurable (cum K c γ : (Fin m → Space) → ℝ≥0∞) := by
  have h : Measurable fun b : Fin m → Space => configDiam b := continuous_configDiam.measurable
  exact (((((h.const_add 1).pow_const 800).inv.const_mul γ).min ((h.const_mul c).neg.exp)).const_mul K).ennreal_ofReal

private theorem cum_shift (K c γ : ℝ) {m : ℕ} : Invariant (cum K c γ : (Fin m → Space) → ℝ≥0∞) := fun b x => by rw [cum, cum, configDiam_add]

theorem cum_le_exp (hK : 0 ≤ K) (c γ : ℝ) {m : ℕ} (b : Fin m → Space) : cum K c γ b ≤ ENNReal.ofReal (K * Real.exp (-(c * configDiam b))) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hK)

theorem cum_le_pow (hK : 0 ≤ K) (c γ : ℝ) {m : ℕ} (b : Fin m → Space) : cum K c γ b ≤ ENNReal.ofReal (K * γ * ((1 + configDiam b) ^ 800)⁻¹) := by
  rw [mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)

/-- **The cumulants on unit tests.** -/
theorem HasCumulants.value_le (hC : HasCumulants ε N g lam r K c) (H : IsGoodLength ε N g lam r) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (i : Fin 2) {k : ℕ} (hk : 2 ≤ k) (hk8 : k ≤ 8) {f : Space → ℝ} (hf : IsC2Source f)
    {b : Fin (k + 1) → Space} {t : Fin (k + 1) → Space → ℝ} (ht : ∀ j, IsUnitTest (b j) (t j)) :
    ENNReal.ofReal |lawJet ε N g lam i r (k + 1) (unitSource ε (N i * r) (f ∘ O i)) fun j => unitSource ε (N i * r) (t j ∘ O i)| ≤
      cum K c (coupling ε N g lam r ^ (k / 2)) b * ENNReal.ofReal ((1 + c2Amplitude f (b 0)) ^ 40) := by
  have hM := one_pos.trans_le (H.one_le i)
  have hs : IsSource (unitSource ε (N i * r) (f ∘ O i)) := Transfer.isSource_unitSource (H.one_le i) (source_rotate (O i) hf)
  have hp (j : Fin (k + 1)) := unitProbe_rotate (ε := ε) (O i) hM (ht j)
  have hd := configDiam_rotate (O i) b
  have h1 := hC.decay i _ hs (k + 1) (by omega) (by omega) (fun j => (O i).symm (b j)) _ hp
  have h2 := hC.small i _ hs k (by omega) (by omega) (fun j => (O i).symm (b j)) _ hp
  have hK := hC.nonneg
  have hg := hC.coupling_nonneg
  have hd0 := configDiam_nonneg b
  have ha0 := c2Amplitude_nonneg f (b 0)
  have ha : (1 : ℝ) ≤ (1 + c2Amplitude f (b 0)) ^ 40 := one_le_pow₀ (by linarith)
  rw [hd] at h1 h2
  rw [show (k + 1 + 1) / 2 - 1 = k / 2 by omega] at h2
  have hD : 0 ≤ ((1 + configDiam b) ^ 800)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  rw [cum, ← ENNReal.ofReal_mul (mul_nonneg hK (le_min (mul_nonneg (pow_nonneg hg _) hD) (Real.exp_pos _).le))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_min_of_nonneg _ _ hK, min_mul_of_nonneg _ _ (zero_le_one.trans ha)]
  refine le_min (h2.trans ?_) (h1.trans (le_mul_of_one_le_right (mul_nonneg hK (Real.exp_pos _).le) ha))
  have h3 := amplitude_rotate_le (ε := ε) (O i) hM hf (b 0)
  have h4 : 0 ≤ sourceAmplitude ε (N i * r) ((N i * r) • (O i).symm (b 0)) (unitSource ε (N i * r) (f ∘ O i)) := Real.iSup_nonneg fun z => by positivity
  have h5 := pow_le_pow_left₀ (by linarith) (by linarith [h3] : 1 + sourceAmplitude ε (N i * r) ((N i * r) • (O i).symm (b 0)) (unitSource ε (N i * r) (f ∘ O i)) ≤ 1 + c2Amplitude f (b 0)) 40
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (mul_nonneg hK (pow_nonneg hg _))) (inv_nonneg.2 (pow_nonneg (by linarith) _))).trans_eq ?_
  rw [mul_right_comm, mul_assoc K]

/-! ### The mean over the last point -/

/-- `∫ e^{-|x-y|} cum (b,y) dy` for the configuration `(b,x)`. -/
@[expose] noncomputable def blur (K c γ : ℝ) {k : ℕ} (b : Fin (k + 1) → Space) : ℝ≥0∞ := ∫⁻ y, tail 1 (b (Fin.last k) - y) * cum K c γ (join (Fin.init (α := fun _ => Space) b) y)

private theorem measurable_init {k : ℕ} : Measurable fun b : Fin (k + 1) → Space => (Fin.init (α := fun _ => Space) b : Fin k → Space) := measurable_pi_iff.2 fun i => measurable_pi_apply i.castSucc

theorem measurable_blur (K c γ : ℝ) {k : ℕ} : Measurable (blur K c γ : (Fin (k + 1) → Space) → ℝ≥0∞) := by
  have h1 : Measurable fun p : (Fin (k + 1) → Space) × Space => tail 1 (p.1 (Fin.last k) - p.2) := (measurable_tail 1).comp (by fun_prop)
  have h2 : Measurable fun p : (Fin (k + 1) → Space) × Space => cum K c γ (join (Fin.init (α := fun _ => Space) p.1) p.2) :=
    (measurable_cum K c γ).comp (measurable_join.comp ((measurable_init.comp measurable_fst).prodMk measurable_snd))
  exact (h1.mul h2).lintegral_prod_right'

theorem blur_shift (K c γ : ℝ) {k : ℕ} : Invariant (blur K c γ : (Fin (k + 1) → Space) → ℝ≥0∞) := by
  intro b x
  rw [blur, ← lintegral_add_right_eq_self _ x]
  refine lintegral_congr fun y => ?_
  rw [add_sub_add_right_eq_sub]
  have h : join (Fin.init (α := fun _ => Space) fun i => b i + x) (y + x) = fun i => join (Fin.init (α := fun _ => Space) b) y i + x := (join_add _ y x).symm
  rw [h, cum_shift]

theorem blur_join (K c γ : ℝ) {k : ℕ} (b : Fin k → Space) (x : Space) : blur K c γ (join b x) = ∫⁻ y, tail 1 (x - y) * cum K c γ (join b y) := by
  have h : Fin.init (α := fun _ => Space) (join b x) = b := by
    funext i
    exact join_castSucc b x i
  rw [blur, join_last, h]

end Phi44Eps.Proofs.LinearEq
