module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Noise.Bounds
public import Phi44Eps.Proofs.S16.Noise.Fixed
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Response.Conditional

/-!
# The inequality of Cauchy and Schwarz for one layer

Paper `paper/phi44eps.tex`, proof of Lemma 16.6 (lines 6430–6437). The three terms of `layerTerm` are integrated over `(h_ρ, h_{s'}, h_s)` with the weight `w(h_s)`. The mean squares of the noises are Gaussian and exact
(`lintegral_noise`), with the bounds `form_coarse` and `form_middle`. The result is `layer_estimate`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NoiseLayer

section General

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- The inequality of Cauchy and Schwarz for two variables. -/
theorem lintegral_two_le (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ] {F G : A → B → ℝ≥0∞} (hF : Measurable fun p : A × B => F p.1 p.2)
    (hG : Measurable fun p : A × B => G p.1 p.2) :
    ∫⁻ a, ∫⁻ b, F a b ^ (1 / 2 : ℝ) * G a b ^ (1 / 2 : ℝ) ∂κ a ∂μ ≤ (∫⁻ a, ∫⁻ b, F a b ∂κ a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, ∫⁻ b, G a b ∂κ a ∂μ) ^ (1 / 2 : ℝ) := by
  have key := ENNReal.lintegral_mul_norm_pow_le (μ := μ ⊗ₘ κ) hF.aemeasurable hG.aemeasurable (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hFG : Measurable fun p : A × B => F p.1 p.2 ^ (1 / 2 : ℝ) * G p.1 p.2 ^ (1 / 2 : ℝ) := (hF.pow_const _).mul (hG.pow_const _)
  rwa [Measure.lintegral_compProd hFG, Measure.lintegral_compProd hF, Measure.lintegral_compProd hG] at key

/-- The inequality of Cauchy and Schwarz for three variables, the third depending only on the second. -/
theorem lintegral_three_le (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ] (κ' : Kernel B C) [IsSFiniteKernel κ'] {F G : A → B → C → ℝ≥0∞}
    (hF : Measurable fun p : (A × B) × C => F p.1.1 p.1.2 p.2) (hG : Measurable fun p : (A × B) × C => G p.1.1 p.1.2 p.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, F a b c ^ (1 / 2 : ℝ) * G a b c ^ (1 / 2 : ℝ) ∂κ' b ∂κ a ∂μ ≤
      (∫⁻ a, ∫⁻ b, ∫⁻ c, F a b c ∂κ' b ∂κ a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, ∫⁻ b, ∫⁻ c, G a b c ∂κ' b ∂κ a ∂μ) ^ (1 / 2 : ℝ) := by
  have key := lintegral_two_le (μ ⊗ₘ κ) (Kernel.prodMkLeft A κ') (F := fun p c => F p.1 p.2 c) (G := fun p c => G p.1 p.2 c) hF hG
  have e {H : A → B → C → ℝ≥0∞} (hH : Measurable fun p : (A × B) × C => H p.1.1 p.1.2 p.2) :
      ∫⁻ p, ∫⁻ c, H p.1 p.2 c ∂Kernel.prodMkLeft A κ' p ∂(μ ⊗ₘ κ) = ∫⁻ a, ∫⁻ b, ∫⁻ c, H a b c ∂κ' b ∂κ a ∂μ :=
    Measure.lintegral_compProd (Measurable.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft A κ') hH)
  have hFG : Measurable fun p : (A × B) × C => F p.1.1 p.1.2 p.2 ^ (1 / 2 : ℝ) * G p.1.1 p.1.2 p.2 ^ (1 / 2 : ℝ) := (hF.pow_const _).mul (hG.pow_const _)
  rwa [e (H := fun a b c => F a b c ^ (1 / 2 : ℝ) * G a b c ^ (1 / 2 : ℝ)) hFG, e hF, e hG] at key

theorem ofReal_sqrt (x : ℝ) : ENNReal.ofReal √x = .ofReal x ^ (1 / 2 : ℝ) := by
  rcases le_total 0 x with hx | hx
  · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
  · rw [Real.sqrt_eq_zero_of_nonpos hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]

/-- `|xy| = (w x²)^{1/2} (w⁻¹y²)^{1/2}`. -/
theorem enorm_mul_eq {w : ℝ} (hw : 0 < w) (x y : ℝ) : ‖x‖ₑ * ‖y‖ₑ = .ofReal (w * x ^ 2) ^ (1 / 2 : ℝ) * .ofReal (w⁻¹ * y ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← ofReal_sqrt, ← ofReal_sqrt, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity), ← enorm_mul, Real.enorm_eq_ofReal_abs]
  congr 1
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  field_simp

end General

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

section Measurability

variable (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) {Y : M.Fld × M.Fld → ℝ} (hY : Measurable Y)

include hM hs hY

/-- The mean of `Y(k,·)` for the law of `η` given `h_s = q` is measurable in `(k,q)`. -/
theorem measurable_mean : Measurable fun p : M.Fld × M.Fld => ∫ η, Y (p.1, η) ∂M.etaLaw (.ofReal s) p.2 := by
  have hK := isMarkovKernel_obsKernel hM M.s₀ hs
  have h1 : StronglyMeasurable fun x : (M.Fld × M.Fld) × M.Fld => Y (x.1.1, x.2) := (hY.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have h2 := (h1.integral_kernel_prod_right' (κ := Kernel.prodMkLeft M.Fld (obsKernel M M.s₀ s))).measurable
  refine (congrArg Measurable (funext fun p => ?_)).mpr h2
  rw [Kernel.prodMkLeft_apply, obsKernel_apply hM M.s₀ hs]
  rfl

theorem measurable_var : Measurable fun p : M.Fld × M.Fld => Var[fun η => Y (p.1, η); M.etaLaw (.ofReal s) p.2] := by
  have hK := isMarkovKernel_obsKernel hM M.s₀ hs
  have hm := measurable_mean hM hs hY
  have h1 : StronglyMeasurable fun x : (M.Fld × M.Fld) × M.Fld => (Y (x.1.1, x.2) - ∫ η, Y (x.1.1, η) ∂M.etaLaw (.ofReal s) x.1.2) ^ 2 :=
    (((hY.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable
  have h2 := (h1.integral_kernel_prod_right' (κ := Kernel.prodMkLeft M.Fld (obsKernel M M.s₀ s))).measurable
  refine (congrArg Measurable (funext fun p => ?_)).mpr h2
  rw [Kernel.prodMkLeft_apply, obsKernel_apply hM M.s₀ hs, variance_eq_integral (X := fun η => Y (p.1, η)) (hY.comp measurable_prodMk_left).aemeasurable]
  rfl

end Measurability

theorem measurable_condGrad (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) {V : M.Fld → M.Fld} (hV : Measurable V) : Measurable (M.condGrad s V) := by
  have hK := isMarkovKernel_obsKernel hM M.s₀ hs
  refine Measurable.of_eval fun x => ?_
  have h1 : StronglyMeasurable fun η => V η x := ((measurable_pi_apply x).comp hV).stronglyMeasurable
  refine (congrArg Measurable (funext fun q => ?_)).mpr (h1.integral_kernel (κ := obsKernel M M.s₀ s)).measurable
  rw [obsKernel_apply hM M.s₀ hs]
  rfl

/-- The weighted square of the layer, for a function `Y` of `(h_ρ,η)`. -/
@[expose] noncomputable def sigmaSq (M : ObsModel) (s s' ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (Y : M.Fld × M.Fld → ℝ) (w : M.Fld → ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ k', ∫⁻ q, .ofReal (w q * ((∫ η, Y (k, η) ∂M.etaLaw (.ofReal s) q - ∫ η, Y (k, η) ∂M.etaLaw (.ofReal s') k') ^ 2 + (s / ρ) ^ M.α * Var[fun η => Y (k, η); M.etaLaw (.ofReal s) q]))
    ∂M.obsLaw s (.ofReal s') k' ∂M.obsLaw s' (.ofReal ρ) k ∂M.obsLaw ρ R h

/-- The integral of a function of the last variable, or of the last two, over a chain of observations. -/
private theorem lintegral_chain (hM : M.IsAdmissible) {s t ρ : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ ρ) (hb : IsChainBase R h) (hR : .ofReal ρ < R) {F : M.Fld → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ k, ∫⁻ q, F q ∂M.obsLaw t (.ofReal ρ) k ∂M.obsLaw ρ R h = ∫⁻ q, F q ∂M.obsLaw t R h := by
  have ht0 := hs.trans_le hst
  have hρ := ht0.trans_le ht
  have hK := isMarkovKernel_obsKernel hM t hρ
  rw [obsLaw_eq_comp hM hb ht0 ht hR.le, Measure.lintegral_bind (obsKernel M t ρ).measurable.aemeasurable hF.aemeasurable]
  simp only [obsKernel_apply hM t hρ]

/-- **The bound of one layer** (lines 6430–6437). -/
theorem layer_estimate (hM : M.IsAdmissible) {s s' ρ : ℝ} (H : Lengths M s s' ρ R) (hb : IsChainBase R h) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : 2 * (M.s₀ / ρ) ^ M.α + M.d ρ * M.chi (.ofReal s) ≤ K * (s / ρ) ^ M.α) {Y : M.Fld × M.Fld → ℝ} (hY : Measurable Y) {V : M.Fld → M.Fld} (hV : Measurable V)
    {w : M.Fld → ℝ} (hw : Measurable w) (hw0 : ∀ q, 0 < w q) :
    ∫⁻ k, ∫⁻ k', ∫⁻ q, layerTerm M s s' ρ R h (fun η => Y (k, η)) V k k' q ∂M.obsLaw s (.ofReal s') k' ∂M.obsLaw s' (.ofReal ρ) k ∂M.obsLaw ρ R h ≤
      .ofReal ((3 + √K) * √(M.d ρ)) * (sigmaSq M s s' ρ R h Y w ^ (1 / 2 : ℝ) * M.weightedGradSq s R h w V ^ (1 / 2 : ℝ)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  have hd := d_nonneg hM h5
  have hP := isProbabilityMeasure_obsLaw hM ρ R h
  have hκ := isMarkovKernel_obsKernel hM s' h5
  have hκ' := isMarkovKernel_obsKernel hM s h4
  have eκ (k : M.Fld) : M.obsLaw s' (.ofReal ρ) k = obsKernel M s' ρ k := (obsKernel_apply hM s' h5 k).symm
  have eκ' (k : M.Fld) : M.obsLaw s (.ofReal s') k = obsKernel M s s' k := (obsKernel_apply hM s h4 k).symm
  have hsr : 0 ≤ (s / ρ) ^ M.α := Real.rpow_nonneg (div_pos h3 h5).le _
  have hwi : Measurable fun q => (w q)⁻¹ := hw.inv
  -- the functions
  let b : M.Fld → M.Fld := M.condGrad s V
  let Δ (k k' q : M.Fld) : ℝ := ∫ η, Y (k, η) ∂M.etaLaw (.ofReal s) q - ∫ η, Y (k, η) ∂M.etaLaw (.ofReal s') k'
  let ϑ (k q : M.Fld) : ℝ := Var[fun η => Y (k, η); M.etaLaw (.ofReal s) q]
  let N₁ (k q : M.Fld) : ℝ := ((M.mobility R * (M.mobility (.ofReal ρ))⁻¹) *ᵥ noiseAt M s ρ R h k q) ⬝ᵥ b q
  let N₂ (k' q : M.Fld) : ℝ := (midMat M s s' ρ R *ᵥ noiseAt M s s' R h k' q) ⬝ᵥ b q
  let g (q : M.Fld) : ℝ := sqNorm (M.smooth s *ᵥ b q)
  have mb : Measurable b := measurable_condGrad hM h3 hV
  have mΔ : Measurable fun p : (M.Fld × M.Fld) × M.Fld => Δ p.1.1 p.1.2 p.2 :=
    ((measurable_mean hM h3 hY).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub ((measurable_mean hM h4 hY).comp measurable_fst)
  have mϑ : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ϑ p.1.1 p.2 := (measurable_var hM h3 hY).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have mN {t : ℝ} (L : M.Mat) : Measurable fun p : M.Fld × M.Fld => (L *ᵥ noiseAt M s t R h p.1 p.2) ⬝ᵥ b p.2 :=
    measurable_dotProduct_pair ((Continuous.matrix_mulVec (A := fun _ => L) continuous_const continuous_id).measurable.comp (measurable_noiseAt M s t R h)) (mb.comp measurable_snd)
  have mw : Measurable fun p : (M.Fld × M.Fld) × M.Fld => w p.2 := hw.comp measurable_snd
  have mg : Measurable g := by
    have : Continuous fun v : M.Fld => sqNorm (M.smooth s *ᵥ v) := by
      unfold sqNorm
      fun_prop
    exact this.measurable.comp mb
  have hg0 (q : M.Fld) : 0 ≤ g q := sqNorm_nonneg _
  have hϑ0 (k q : M.Fld) : 0 ≤ ϑ k q := variance_nonneg _ _
  have mwg : Measurable fun q => ENNReal.ofReal ((w q)⁻¹ * g q) := (hwi.mul mg).ennreal_ofReal
  set S := sigmaSq M s s' ρ R h Y w with hS
  set W := M.weightedGradSq s R h w V with hW
  -- the first factors
  have a1 : ∫⁻ k, ∫⁻ k', ∫⁻ q, .ofReal (w q * Δ k k' q ^ 2) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h ≤ S := by
    simp only [← eκ, ← eκ']
    exact lintegral_mono fun k => lintegral_mono fun k' => lintegral_mono fun q =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hsr (hϑ0 k q))) (hw0 q).le)
  have a2 : ∫⁻ k, ∫⁻ k', ∫⁻ q, .ofReal (w q * ((s / ρ) ^ M.α * ϑ k q)) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h ≤ S := by
    simp only [← eκ, ← eκ']
    exact lintegral_mono fun k => lintegral_mono fun k' => lintegral_mono fun q =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hw0 q).le)
  -- the second factors
  have hform {t : ℝ} (hst : s < t) (ht : .ofReal t ≤ R) (L : M.Mat) {c : ℝ} (hc : 0 ≤ c) (hL : ∀ v : M.Fld, v ⬝ᵥ ((L * backCov M s t R * Lᵀ) *ᵥ v) ≤ c * sqNorm (M.smooth s *ᵥ v)) :
      ∫⁻ k, ∫⁻ q, .ofReal ((w q)⁻¹ * ((L *ᵥ noiseAt M s t R h k q) ⬝ᵥ b q) ^ 2) ∂obsKernel M s t k ∂M.obsLaw t R h ≤ .ofReal c * W := by
    rw [lintegral_noise hM hb h3 hst ht L mb hwi fun q => (inv_pos.2 (hw0 q)).le, hW, ObsModel.weightedGradSq, ← lintegral_const_mul _ mwg]
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (w q)⁻¹ * (c * g q) := mul_le_mul_of_nonneg_left (hL (b q)) (inv_pos.2 (hw0 q)).le
      _ = _ := by ring
  have b1 : ∫⁻ k, ∫⁻ k', ∫⁻ q, .ofReal ((w q)⁻¹ * N₁ k q ^ 2) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h ≤ .ofReal (4 * M.d ρ) * W := by
    refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) (hform (h2.trans_le H.hρ) H.hR.le _ (by positivity) (form_coarse hM H))
    have hm : Measurable fun q => ENNReal.ofReal ((w q)⁻¹ * N₁ k q ^ 2) := (hwi.mul (((mN _).comp measurable_prodMk_left).pow_const 2)).ennreal_ofReal
    have e := obsLaw_eq_comp hM (isChainBase_ofReal h5 k) h3 h2.le (ENNReal.ofReal_le_ofReal H.hρ)
    rw [obsKernel_apply hM s h5, e, Measure.lintegral_bind (obsKernel M s s').measurable.aemeasurable hm.aemeasurable, ← eκ]
  have b2 : ∫⁻ k, ∫⁻ k', ∫⁻ q, .ofReal ((w q)⁻¹ * N₂ k' q ^ 2) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h ≤ .ofReal (M.d ρ) * W := by
    have hm : Measurable fun p : M.Fld × M.Fld => ENNReal.ofReal ((w p.2)⁻¹ * N₂ p.1 p.2 ^ 2) := ((hwi.comp measurable_snd).mul ((mN _).pow_const 2)).ennreal_ofReal
    have e := lintegral_chain hM h3 h2.le H.hρ hb H.hR (Measurable.lintegral_kernel_prod_right' (κ := obsKernel M s s') hm)
    simp only [eκ] at e
    rw [e]
    exact hform h2 ((ENNReal.ofReal_le_ofReal H.hρ).trans H.hR.le) _ hd (form_middle hM H)
  have b3 : ∫⁻ k, ∫⁻ k', ∫⁻ q, .ofReal ((w q)⁻¹ * (K * M.d ρ * g q)) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h ≤ .ofReal (K * M.d ρ) * W := by
    have hm : Measurable fun q => ENNReal.ofReal ((w q)⁻¹ * (K * M.d ρ * g q)) := (hwi.mul (mg.const_mul _)).ennreal_ofReal
    have e (k : M.Fld) : ∫⁻ k', ∫⁻ q, .ofReal ((w q)⁻¹ * (K * M.d ρ * g q)) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k = ∫⁻ q, .ofReal ((w q)⁻¹ * (K * M.d ρ * g q)) ∂M.obsLaw s (.ofReal ρ) k := by
      rw [obsLaw_eq_comp hM (isChainBase_ofReal h5 k) h3 h2.le (ENNReal.ofReal_le_ofReal H.hρ), Measure.lintegral_bind (obsKernel M s s').measurable.aemeasurable hm.aemeasurable, ← eκ]
    simp only [e]
    rw [lintegral_chain hM h3 le_rfl (h2.le.trans H.hρ) hb H.hR hm, hW, ObsModel.weightedGradSq, ← lintegral_const_mul _ mwg]
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hK0 hd)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the three products
  have m1 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ENNReal.ofReal (w p.2 * Δ p.1.1 p.1.2 p.2 ^ 2) := (mw.mul (mΔ.pow_const 2)).ennreal_ofReal
  have m2 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ENNReal.ofReal (w p.2 * ((s / ρ) ^ M.α * ϑ p.1.1 p.2)) := (mw.mul (mϑ.const_mul _)).ennreal_ofReal
  have n1 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ENNReal.ofReal ((w p.2)⁻¹ * N₁ p.1.1 p.2 ^ 2) :=
    ((hwi.comp measurable_snd).mul (((mN _).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).pow_const 2)).ennreal_ofReal
  have n2 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ENNReal.ofReal ((w p.2)⁻¹ * N₂ p.1.2 p.2 ^ 2) :=
    ((hwi.comp measurable_snd).mul (((mN _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).pow_const 2)).ennreal_ofReal
  have n3 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ENNReal.ofReal ((w p.2)⁻¹ * (K * M.d ρ * g p.2)) := ((hwi.comp measurable_snd).mul ((mg.comp measurable_snd).const_mul _)).ennreal_ofReal
  have half (x : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c) : (.ofReal c * x) ^ (1 / 2 : ℝ) = .ofReal √c * x ^ (1 / 2 : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt]
  have c1 := (lintegral_three_le (M.obsLaw ρ R h) (obsKernel M s' ρ) (obsKernel M s s') m1 n1).trans (mul_le_mul' (ENNReal.rpow_le_rpow a1 (by norm_num)) (ENNReal.rpow_le_rpow b1 (by norm_num)))
  have c2 := (lintegral_three_le (M.obsLaw ρ R h) (obsKernel M s' ρ) (obsKernel M s s') m1 n2).trans (mul_le_mul' (ENNReal.rpow_le_rpow a1 (by norm_num)) (ENNReal.rpow_le_rpow b2 (by norm_num)))
  have c3 := (lintegral_three_le (M.obsLaw ρ R h) (obsKernel M s' ρ) (obsKernel M s s') m2 n3).trans (mul_le_mul' (ENNReal.rpow_le_rpow a2 (by norm_num)) (ENNReal.rpow_le_rpow b3 (by norm_num)))
  rw [half _ (by positivity)] at c1
  rw [half _ hd] at c2
  rw [half _ (mul_nonneg hK0 hd)] at c3
  -- the pointwise bound
  have pt (k k' q : M.Fld) : layerTerm M s s' ρ R h (fun η => Y (k, η)) V k k' q ≤
      .ofReal (w q * Δ k k' q ^ 2) ^ (1 / 2 : ℝ) * .ofReal ((w q)⁻¹ * N₁ k q ^ 2) ^ (1 / 2 : ℝ) + .ofReal (w q * Δ k k' q ^ 2) ^ (1 / 2 : ℝ) * .ofReal ((w q)⁻¹ * N₂ k' q ^ 2) ^ (1 / 2 : ℝ) +
        .ofReal (w q * ((s / ρ) ^ M.α * ϑ k q)) ^ (1 / 2 : ℝ) * .ofReal ((w q)⁻¹ * (K * M.d ρ * g q)) ^ (1 / 2 : ℝ) := by
    rw [← enorm_mul_eq (hw0 q), ← enorm_mul_eq (hw0 q)]
    refine add_le_add le_rfl ?_
    rw [← ofReal_sqrt, ← ofReal_sqrt, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (mul_nonneg (hw0 q).le (mul_nonneg hsr (hϑ0 k q)))]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    calc _ ≤ K * (s / ρ) ^ M.α * M.d ρ * g q * ϑ k q := by
          have := hg0 q
          have := hϑ0 k q
          gcongr
      _ = w q * (w q)⁻¹ * (K * (s / ρ) ^ M.α * M.d ρ * g q * ϑ k q) := by rw [mul_inv_cancel₀ (hw0 q).ne', one_mul]
      _ = _ := by ring
  have P1 := (m1.pow_const (1 / 2 : ℝ)).mul (n1.pow_const (1 / 2 : ℝ))
  have P2 := (m1.pow_const (1 / 2 : ℝ)).mul (n2.pow_const (1 / 2 : ℝ))
  -- the sum of three triple integrals
  have hadd {F G : M.Fld → M.Fld → M.Fld → ℝ≥0∞} (hF : Measurable fun p : (M.Fld × M.Fld) × M.Fld => F p.1.1 p.1.2 p.2) :
      ∫⁻ k, ∫⁻ k', ∫⁻ q, (F k k' q + G k k' q) ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h =
        ∫⁻ k, ∫⁻ k', ∫⁻ q, F k k' q ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h + ∫⁻ k, ∫⁻ k', ∫⁻ q, G k k' q ∂obsKernel M s s' k' ∂obsKernel M s' ρ k ∂M.obsLaw ρ R h := by
    have q1 : Measurable fun p : M.Fld × M.Fld => ∫⁻ q, F p.1 p.2 q ∂obsKernel M s s' p.2 := Measurable.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft M.Fld (obsKernel M s s')) hF
    have q2 : Measurable fun k => ∫⁻ k', ∫⁻ q, F k k' q ∂obsKernel M s s' k' ∂obsKernel M s' ρ k := Measurable.lintegral_kernel_prod_right' (κ := obsKernel M s' ρ) q1
    rw [← lintegral_add_left q2]
    refine lintegral_congr fun k => ?_
    have q3 : Measurable fun k' => ∫⁻ q, F k k' q ∂obsKernel M s s' k' := q1.comp measurable_prodMk_left
    rw [← lintegral_add_left q3]
    refine lintegral_congr fun k' => ?_
    have q4 : Measurable fun q => F k k' q := hF.comp (measurable_prodMk_left (x := (k, k')))
    exact lintegral_add_left q4 _
  simp only [eκ, eκ']
  refine (lintegral_mono fun k => lintegral_mono fun k' => lintegral_mono fun q => pt k k' q).trans ?_
  rw [hadd (P1.add P2), hadd P1]
  refine (add_le_add (add_le_add c1 c2) c3).trans (le_of_eq ?_)
  have e4 : √(4 * M.d ρ) = 2 * √(M.d ρ) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e5 : ENNReal.ofReal ((3 + √K) * √(M.d ρ)) = .ofReal √(4 * M.d ρ) + .ofReal √(M.d ρ) + .ofReal √(K * M.d ρ) := by
    rw [e4, Real.sqrt_mul hK0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [e5]
  ring

/-- The fast part `Y'_v` for the base `(ρ,h_ρ)`: a version `Y₀` for every `h_ρ`, and a measurable version `Y` for almost every `h_ρ`. -/
theorem exists_measurable_fast (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) {κ' : ℝ} (hκ' : 0 < κ') {v : M.Fld → M.Fld} (hv : M.IsTestVector ρ R h v) [IsMarkovKernel (obsKernel M M.s₀ ρ)] :
    ∃ Y₀ Y : M.Fld × M.Fld → ℝ, MemLp Y₀ 2 (M.obsLaw ρ R h ⊗ₘ obsKernel M M.s₀ ρ) ∧ (∀ k, M.fast (.ofReal ρ) k κ' (v k) =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => Y₀ (k, η)) ∧ Measurable Y ∧
      ∀ᵐ k ∂M.obsLaw ρ R h, ∀ s : ℝ, M.s₀ < s → ∀ q, M.fast (.ofReal ρ) k κ' (v k) =ᵐ[M.etaLaw (.ofReal s) q] fun η => Y (k, η) := by
  have h0 := hM.s₀_pos
  have hP := isProbabilityMeasure_obsLaw hM ρ R h
  have hν (k : M.Fld) : obsKernel M M.s₀ ρ k = M.etaLaw (.ofReal ρ) k := obsKernel_apply hM M.s₀ (by linarith) k
  obtain ⟨Y₀, -, hY₀, -, eY₀, -⟩ := TwoScale.exists_joint hM hρ hκ' hv.measurable hν hv.integrable
  refine ⟨Y₀, _, hY₀, eY₀, hY₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd hY₀.aestronglyMeasurable.ae_eq_mk] with k h1 s hs q
  rw [hν] at h1
  exact (ObsResponse.etaLaw_ac hM (ObsResponse.isBase_ofReal hM hs q) (ObsResponse.isBase_ofReal hM (by linarith) k)).ae_eq ((eY₀ k).trans h1)

/-- The integral of `layerTerm` over the two finer observations is measurable in `h_ρ = k`. -/
theorem measurable_lintegral_layerTerm (hM : M.IsAdmissible) {s s' ρ : ℝ} (H : Lengths M s s' ρ R) {Y : M.Fld × M.Fld → ℝ} (hY : Measurable Y) {V : M.Fld → M.Fld} (hV : Measurable V) :
    Measurable fun k => ∫⁻ k', ∫⁻ q, layerTerm M s s' ρ R h (fun η => Y (k, η)) V k k' q ∂M.obsLaw s (.ofReal s') k' ∂M.obsLaw s' (.ofReal ρ) k := by
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := H.basic hM
  have hκ := isMarkovKernel_obsKernel hM s' h5
  have hκ' := isMarkovKernel_obsKernel hM s h4
  have mb : Measurable (M.condGrad s V) := measurable_condGrad hM h3 hV
  have mk1 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => (p.1.1, p.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have mk2 : Measurable fun p : (M.Fld × M.Fld) × M.Fld => (p.1.2, p.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have mΔ : Measurable fun p : (M.Fld × M.Fld) × M.Fld => ∫ η, Y (p.1.1, η) ∂M.etaLaw (.ofReal s) p.2 - ∫ η, Y (p.1.1, η) ∂M.etaLaw (.ofReal s') p.1.2 :=
    ((measurable_mean hM h3 hY).comp mk1).sub ((measurable_mean hM h4 hY).comp measurable_fst)
  have mϑ : Measurable fun p : (M.Fld × M.Fld) × M.Fld => Var[fun η => Y (p.1.1, η); M.etaLaw (.ofReal s) p.2] := (measurable_var hM h3 hY).comp mk1
  have mN {t : ℝ} (L : M.Mat) : Measurable fun p : M.Fld × M.Fld => (L *ᵥ noiseAt M s t R h p.1 p.2) ⬝ᵥ M.condGrad s V p.2 :=
    measurable_dotProduct_pair ((Continuous.matrix_mulVec (A := fun _ => L) continuous_const continuous_id).measurable.comp (measurable_noiseAt M s t R h)) (mb.comp measurable_snd)
  have mg : Measurable fun p : (M.Fld × M.Fld) × M.Fld => sqNorm (M.smooth s *ᵥ M.condGrad s V p.2) := by
    have : Continuous fun v : M.Fld => sqNorm (M.smooth s *ᵥ v) := by
      unfold sqNorm
      fun_prop
    exact this.measurable.comp (mb.comp measurable_snd)
  have key : Measurable fun p : (M.Fld × M.Fld) × M.Fld => layerTerm M s s' ρ R h (fun η => Y (p.1.1, η)) V p.1.1 p.1.2 p.2 :=
    ((mΔ.enorm.mul ((mN _).comp mk1).enorm).add (mΔ.enorm.mul ((mN _).comp mk2).enorm)).add ((mg.const_mul _).mul mϑ).sqrt.ennreal_ofReal
  have q1 : Measurable fun p : M.Fld × M.Fld => ∫⁻ q, layerTerm M s s' ρ R h (fun η => Y (p.1, η)) V p.1 p.2 q ∂obsKernel M s s' p.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft M.Fld (obsKernel M s s')) key
  have q2 : Measurable fun k => ∫⁻ k', ∫⁻ q, layerTerm M s s' ρ R h (fun η => Y (k, η)) V k k' q ∂obsKernel M s s' k' ∂obsKernel M s' ρ k :=
    Measurable.lintegral_kernel_prod_right' (κ := obsKernel M s' ρ) q1
  simpa only [obsKernel_apply hM s' h5, obsKernel_apply hM s h4] using q2

/-- `⟨ζ̂,V⟩` is a measurable function of `(h_ρ,η)`. -/
theorem measurable_hatNoise_dot {ρ : ℝ} {V : M.Fld → M.Fld} (hV : Measurable V) : Measurable fun p : M.Fld × M.Fld => M.hatNoise ρ R h p.1 p.2 ⬝ᵥ V p.2 := by
  refine measurable_dotProduct_pair ?_ (hV.comp measurable_snd)
  unfold ObsModel.hatNoise ObsModel.noise
  exact Continuous.measurable (by fun_prop)

/-- **The covariance at the last length** (line 6409): the inequality of Cauchy and Schwarz over `(h_ρ, h_s)`, with a bound `B` of the second moment of `⟨ζ̂,V⟩`. -/
theorem rest_estimate (hM : M.IsAdmissible) {s ρ : ℝ} (hs : M.s₀ ≤ s) (hsρ : s ≤ ρ) [IsMarkovKernel (obsKernel M M.s₀ ρ)] {Y Z : M.Fld × M.Fld → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hZ₂ : MemLp Z 2 (M.obsLaw ρ R h ⊗ₘ obsKernel M M.s₀ ρ)) {B : ℝ} (hB : ∫ p, Z p ^ 2 ∂(M.obsLaw ρ R h ⊗ₘ obsKernel M M.s₀ ρ) ≤ B) :
    ∫⁻ k, ∫⁻ q, .ofReal (√(Var[fun η => Y (k, η); M.etaLaw (.ofReal s) q]) * √(∫ η, Z (k, η) ^ 2 ∂M.etaLaw (.ofReal s) q)) ∂M.obsLaw s (.ofReal ρ) k ∂M.obsLaw ρ R h ≤
      (∫⁻ k, ∫⁻ q, .ofReal (Var[fun η => Y (k, η); M.etaLaw (.ofReal s) q]) ∂M.obsLaw s (.ofReal ρ) k ∂M.obsLaw ρ R h) ^ (1 / 2 : ℝ) * .ofReal B ^ (1 / 2 : ℝ) := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans_le hs
  have hρ := hs0.trans_le hsρ
  have hP := isProbabilityMeasure_obsLaw hM ρ R h
  have hκ := isMarkovKernel_obsKernel hM s hρ
  have hν := isMarkovKernel_obsKernel hM M.s₀ hs0
  have hZ2 : Measurable fun p => Z p ^ 2 := hZ.pow_const 2
  have mZ : Measurable fun p : M.Fld × M.Fld => ∫ η, Z (p.1, η) ^ 2 ∂M.etaLaw (.ofReal s) p.2 := measurable_mean hM hs0 hZ2
  have mE : Measurable fun p => ENNReal.ofReal (Z p ^ 2) := hZ2.ennreal_ofReal
  simp only [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_sqrt]
  simp only [← obsKernel_apply hM s hρ]
  refine (lintegral_two_le (M.obsLaw ρ R h) (obsKernel M s ρ) (measurable_var hM hs0 hY).ennreal_ofReal mZ.ennreal_ofReal).trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
  have e1 (k q : M.Fld) : ENNReal.ofReal (∫ η, Z (k, η) ^ 2 ∂M.etaLaw (.ofReal s) q) ≤ ∫⁻ η, .ofReal (Z (k, η) ^ 2) ∂obsKernel M M.s₀ s q := by
    rw [obsKernel_apply hM M.s₀ hs0]
    refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun η => ?_)))
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  have e2 (k : M.Fld) : ∫⁻ q, ∫⁻ η, .ofReal (Z (k, η) ^ 2) ∂obsKernel M M.s₀ s q ∂obsKernel M s ρ k = ∫⁻ η, .ofReal (Z (k, η) ^ 2) ∂obsKernel M M.s₀ ρ k := by
    have m1 : Measurable fun η => ENNReal.ofReal (Z (k, η) ^ 2) := mE.comp measurable_prodMk_left
    rw [obsKernel_apply hM M.s₀ hρ, obsLaw_eq_comp hM (isChainBase_ofReal hρ k) h0 hs (ENNReal.ofReal_le_ofReal hsρ), Measure.lintegral_bind (obsKernel M M.s₀ s).measurable.aemeasurable m1.aemeasurable,
      obsKernel_apply hM s hρ]
  refine (lintegral_mono fun k => (lintegral_mono fun q => e1 k q).trans_eq (e2 k)).trans ?_
  rw [← Measure.lintegral_compProd mE, ← ofReal_integral_eq_lintegral_ofReal hZ₂.integrable_sq (.of_forall fun p => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hB

end Phi44Eps.Proofs.NoiseLayer
