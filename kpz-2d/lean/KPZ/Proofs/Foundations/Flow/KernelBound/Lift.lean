module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Proofs.Foundations.Flow.KernelBound.ExpJet
public import KPZ.Proofs.Foundations.Flow.KernelBound.ProfileJets
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Moments for a single heat-kernel lift and bridge path

The heat jet supplies a deterministic Gaussian weight. The Gaussian-process
estimates control the normalized spatial derivatives uniformly in the lift.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.KernelProof

variable {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

/-- The endpoint displacement before adding the bridge fluctuation. -/
@[expose] def endpointDiff : (Fin 4 → ℝ) →L[ℝ] Plane :=
  ((ContinuousLinearMap.snd ℝ Plane Plane) - (ContinuousLinearMap.fst ℝ Plane Plane)).comp
    endpoints.toContinuousLinearMap

/-- The linear endpoint displacement evaluated at a coordinate vector. -/
theorem endpointDiff_apply (z : Fin 4 → ℝ) :
    endpointDiff z = (endpoints z).2 - (endpoints z).1 := rfl

/-- Gaussian factor which is summable over all the possible lifts. -/
@[expose] def liftDecay (a : Plane) (z : Fin 4 → ℝ) : ℝ :=
  Real.exp (-‖endpointDiff z - a‖ ^ 2 / 4)

/-- The heat kernel multiplied by the bridge weight prior to averaging. -/
@[expose] def liftedIntegrand (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (s t : ℝ) (a : Plane) (q : (Fin 4 → ℝ) × (C(unitInterval, Plane) × Ω)) : ℝ :=
  heatKernel (t - s) (endpointDiff q.1 - a) *
    Real.exp (ξ (liftedProfile η d v l s t a q.2.1 q.1) q.2.2 -
      pairPotential η d v 0 * (volume (Icc s t)).toReal / 2)

/-- The integrand is jointly measurable, including the bridge variable. -/
theorem measurable_liftedIntegrand (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (a : Plane) :
    Measurable (liftedIntegrand η d v ξ s t a) := by
  have hh : Measurable (fun z : Fin 4 → ℝ => heatKernel (t - s) (endpointDiff z - a)) := by
    unfold heatKernel
    fun_prop
  have hg := measurable_liftedProfile η hd hv hl s t a
  exact (hh.comp measurable_fst).mul
    (((hξ.comp ((hg.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd)).sub_const _).exp)

private theorem contDiff_liftedHeat (τ : ℝ) (a : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ => heatKernel τ (endpointDiff z - a)) :=
  (KPZ.contDiff_heatKernel τ).comp (endpointDiff.contDiff.sub contDiff_const)

private theorem exists_liftedHeat_bound (j : ℕ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C ≥ 0, ∀ {τ : ℝ}, τ₀ ≤ τ → τ ≤ 1 → ∀ a z k, k ≤ j →
      ‖iteratedFDeriv ℝ k (fun y : Fin 4 → ℝ => heatKernel τ (endpointDiff y - a)) z‖ ≤
        C * liftDecay a z := by
  obtain ⟨C, hC, h⟩ := exists_heat_deriv_bound j hτ₀
  let L := max 1 ‖endpointDiff‖
  refine ⟨C * L ^ j, by dsimp only [L]; positivity, ?_⟩
  intro τ hτ hτ₁ a z k hk
  let f (y : Plane) := heatKernel τ (y - a)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (KPZ.contDiff_heatKernel τ).comp (contDiff_id.sub
    contDiff_const)
  change ‖iteratedFDeriv ℝ k (f ∘ endpointDiff) z‖ ≤ _
  rw [endpointDiff.iteratedFDeriv_comp_right hf z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ k (fun y => heatKernel τ (y - a)) (endpointDiff z)‖ *
    ‖endpointDiff‖ ^ k ≤ _
  rw [iteratedFDeriv_comp_sub]
  have hL : ‖endpointDiff‖ ^ k ≤ L ^ j :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  calc
    _ ≤ (C * liftDecay a z) * L ^ j :=
      mul_le_mul (h hτ hτ₁ _ k hk) hL (by positivity) (by unfold liftDecay; positivity)
    _ = _ := by ring

/-- The integrand is smooth in the endpoints for each bridge on a full sample event. -/
theorem ae_contDiff_liftedIntegrand [IsProbabilityMeasure P] (h1 : RegularDeriv.Stmt)
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (s t : ℝ) (a : Plane) (b : C(unitInterval, Plane)) :
    ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (fun z => liftedIntegrand η d v ξ s t a (z, b, ω)) := by
  filter_upwards [h1 l Ω P ξ hξ 4 _ (contDiff_liftedProfile η hd hv hl s t a b)] with ω hω
  exact (contDiff_liftedHeat _ _).mul (hω.1.sub contDiff_const).exp

private theorem norm_iteratedFDeriv_mul_le_common {m : ℕ} {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Fin 4 → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hf' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hg' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun y => f y * g y) z‖ ≤ 2 ^ m * A * B := by
  intro k hk
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast le_top)).trans ?_
  have hB := (norm_nonneg _).trans (hg' 0 (Nat.zero_le _))
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf' i (hik.trans hk)) (hg' (k - i) ((Nat.sub_le _ _).trans hk))
          (norm_nonneg _) hA) (by positivity)
    _ = 2 ^ k * A * B := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
        mul_assoc]
    _ ≤ _ := by gcongr; norm_num

/-- Moments of a single normalized lift, including its endpoint derivatives. -/
theorem exists_normalized_liftMoment (h1 : RegularDeriv.Stmt) (h3 : ProfileDerivBound.Stmt)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hl : 0 < l) (j p : ℕ) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (V : ℝ) :
    ∃ C ≥ 0, ∀ {v : ℝ}, 0 ≤ v → v ≤ V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ s t : ℝ, τ₀ ≤ t - s → t - s ≤ 1 →
      ∀ (a : Plane) (b : C(unitInterval, Plane)) (z : Fin 4 → ℝ) (α : List (Fin 4)),
        α.length ≤ j →
        ∫⁻ ω, (ENNReal.ofReal
          |jetField (liftedIntegrand η d v ξ s t a) α (z, b, ω) / liftDecay a z|) ^ p ∂P ≤
          ENNReal.ofReal C := by
  obtain ⟨B, _, hB⟩ := exists_coordinateDeriv_liftedProfile_bound h3 η hd hl j V
  obtain ⟨Ch, hCh, hheat⟩ := exists_liftedHeat_bound j hτ₀
  obtain ⟨Ce, hCe, hnoise⟩ := exists_expJetBound_moment (l := l) j 4 p B
  let c₀ := max V 0 * |rescale d η.autocorr 0| / 2
  let C₀ := 2 ^ j * Ch * Real.exp c₀
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ ^ p * Ce, by positivity, ?_⟩
  intro v hv hvV Ω _ P _ ξ hξ s t hτ hτ₁ a b z α hα
  have ht : s < t := sub_pos.mp (hτ₀.trans_le hτ)
  let c := pairPotential η d v 0 * (volume (Icc s t)).toReal / 2
  have hc : -c ≤ c₀ := by
    dsimp only [c, c₀, pairPotential]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le), ← neg_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ = v * (-rescale d η.autocorr 0) * (t - s) := by ring
      _ ≤ v * |rescale d η.autocorr 0| * (t - s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs _) hv) (sub_nonneg.mpr ht.le)
      _ ≤ v * |rescale d η.autocorr 0| := mul_le_of_le_one_right (by positivity) hτ₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (hvV.trans (le_max_left _ _)) (abs_nonneg _)
  let g := liftedProfile η d v l s t a b
  let H (z : Fin 4 → ℝ) := heatKernel (t - s) (endpointDiff z - a)
  have hg := contDiff_liftedProfile η hd hv hl s t a b
  have hmain : ∀ᵐ ω ∂P, |jetField (liftedIntegrand η d v ξ s t a) α (z, b, ω) /
      liftDecay a z| ≤ C₀ * expJetBound j g ξ z ω := by
    filter_upwards [h1 l Ω P ξ hξ 4 _ hg, ae_coordinateDeriv_noise hξ h1 hg] with ω hs hω
    let G (x : Fin 4 → ℝ) := ξ (g x) ω
    have he (x : Fin 4 → ℝ) : liftedIntegrand η d v ξ s t a (x, b, ω) =
        H x * (Real.exp (-c) • Real.exp (G x)) := by
      simp only [liftedIntegrand, sub_eq_add_neg, Real.exp_add, smul_eq_mul, H, G, g, c]
      ring
    have hH := contDiff_liftedHeat (t - s) a
    have hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => liftedIntegrand η d v ξ s t a (x, b, ω)) :=
      (show (fun x => liftedIntegrand η d v ξ s t a (x, b, ω)) =
        fun x => H x * (Real.exp (-c) • Real.exp (G x)) from funext he).symm ▸
          hH.mul (hs.1.exp.const_smul _)
    have hC (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i (fun x => Real.exp (-c) • Real.exp (G x)) z‖ ≤
          Real.exp c₀ * expJetBound j g ξ z ω := by
      rw [iteratedFDeriv_const_smul_apply' (hs.1.exp.of_le (by exact_mod_cast le_top)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.mpr hc)
        (norm_iteratedFDeriv_exp_noise_le j hs.1 ω z (fun α => hω α z) i hi)
        (norm_nonneg _) (Real.exp_pos _).le
    have hdecay : 0 < liftDecay a z := Real.exp_pos _
    rw [abs_div, abs_of_nonneg hdecay.le]
    apply (div_le_iff₀ hdecay).2
    rw [jetField_eq _ (b, ω) hF, ← Real.norm_eq_abs, coordinateDeriv_eq_iteratedFDeriv α hF,
      show (fun x => liftedIntegrand η d v ξ s t a (x, b, ω)) =
        fun x => H x * (Real.exp (-c) • Real.exp (G x)) from funext he]
    refine (ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ (b := fun _ => 1) (fun i => ?_)).trans ?_
    · simp only [Pi.norm_single, norm_one, le_refl]
    rw [Finset.prod_const_one, mul_one]
    refine (norm_iteratedFDeriv_mul_le_common hH (hs.1.exp.const_smul _) z
      (by unfold liftDecay; positivity) (hheat hτ hτ₁ a z) hC _ hα).trans_eq ?_
    dsimp only [C₀]
    ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (C₀ ^ p) * ENNReal.ofReal (expJetBound j g ξ z ω ^ p) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hmain] with ω hω
      rw [← ENNReal.ofReal_pow (abs_nonneg _) p, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hω _)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl (hnoise ξ hξ.toIsWhiteNoise g z fun α hα => hB hv hvV ht hτ₁ a b α hα z)

end KPZ.Foundations.KernelProof
