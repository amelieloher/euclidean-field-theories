module

public import Phi44Eps.Statements.S16.Noise
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Fourth
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Size.Main

/-!
# The numbers `σ_i` (Lemma 16.6, e.obs.sigma)

Paper `paper/phi44eps.tex`, lines 6397 and 6438–6445. For fixed `h_ρ = k` the estimate `fixed_weight` is used with the fourth moments of the weight and of `Y'_v`. The weight is `ς^m` with `0 ≤ m ≤ 1`, and
the constant must not depend on `m`: with `x = ς_ρ(k) ≥ 1`, `ς^{4m} ≤ x^{4m}(1 + (ς/x)⁴)`, so only the moment of the order `4` of Lemma 16.2(i) is needed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open NoiseLayer

variable {M : ObsModel}

private theorem measurable_size (M : ObsModel) (s : ℝ) (x : TorusSite M.N) : Measurable fun k : M.Fld => M.size s x k := by
  refine Measurable.const_add (Measurable.iSup fun z => ?_) 1
  have h1 : Measurable fun k : M.Fld => |k z| := (by fun_prop : Continuous fun k : M.Fld => |k z|).measurable
  exact (h1.const_mul _).div_const _

/-- `(a^m)⁴ ≤ (x^m)⁴ (1 + (a/x)⁴)` for `0 ≤ m ≤ 1`. -/
private theorem rpow_four_le {a x m : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hm : 0 ≤ m) (hm1 : m ≤ 1) : (a ^ m) ^ 4 ≤ (x ^ m) ^ 4 * (1 + (x ^ 4)⁻¹ * a ^ 4) := by
  have ht : 0 ≤ a / x := div_nonneg ha hx.le
  have e : a ^ m = x ^ m * (a / x) ^ m := by rw [← Real.mul_rpow hx.le ht, mul_div_cancel₀ _ hx.ne']
  have e' : (x ^ 4)⁻¹ * a ^ 4 = (a / x) ^ 4 := by
    field_simp
  rw [e, e', mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (a / x) 1 with h | h
  · have h1 := pow_le_one₀ (n := 4) (Real.rpow_nonneg ht m) (Real.rpow_le_one ht h hm)
    have h2 := pow_nonneg ht 4
    linarith
  · have h1 := pow_le_pow_left₀ (Real.rpow_nonneg ht m) (Real.rpow_le_rpow_of_exponent_le h hm1) 4
    rw [Real.rpow_one] at h1
    linarith

/-- The fourth moment of the weight `ς_s^m`, from the moment of the order `4` of the size, with a constant that does not depend on `m`. -/
private theorem weight_moment {P : Measure M.Fld} [IsProbabilityMeasure P] {s x m D : ℝ} (hs : 0 ≤ s) (hx : 1 ≤ x) (hm : 0 ≤ m) (hm1 : m ≤ 1) (hD : 0 < D) (z : TorusSite M.N)
    (hi : Integrable (fun k => M.size s z k ^ (4 : ℝ)) P) (hle : ∫ k, M.size s z k ^ (4 : ℝ) ∂P ≤ D * (2 * x) ^ (4 : ℝ)) :
    ∫⁻ k, .ofReal (M.size s z k ^ m) ^ 4 ∂P ≤ (.ofReal (1 + 16 * D) * .ofReal (x ^ m)) ^ 4 := by
  have hx0 : 0 < x := by linarith
  have h4 (y : ℝ) : y ^ (4 : ℝ) = y ^ 4 := by exact_mod_cast Real.rpow_natCast y 4
  simp only [h4] at hi hle
  have hsz (k : M.Fld) : 0 ≤ M.size s z k := zero_le_one.trans (one_le_obsSize hs z k)
  have hi' : Integrable (fun k => (x ^ m) ^ 4 * (1 + (x ^ 4)⁻¹ * M.size s z k ^ 4)) P := ((integrable_const _).add (hi.const_mul _)).const_mul _
  have hxm : 0 ≤ x ^ m := Real.rpow_nonneg hx0.le _
  calc _ ≤ ∫⁻ k, .ofReal ((x ^ m) ^ 4 * (1 + (x ^ 4)⁻¹ * M.size s z k ^ 4)) ∂P := by
        refine lintegral_mono fun k => ?_
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (hsz k) _)]
        exact ENNReal.ofReal_le_ofReal (rpow_four_le (hsz k) hx0 hm hm1)
    _ = .ofReal (∫ k, (x ^ m) ^ 4 * (1 + (x ^ 4)⁻¹ * M.size s z k ^ 4) ∂P) := (ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun k => by positivity)).symm
    _ ≤ .ofReal (((1 + 16 * D) * x ^ m) ^ 4) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
        have h5 : (x ^ 4)⁻¹ * ∫ k, M.size s z k ^ 4 ∂P ≤ 16 * D := by
          refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_)
          field_simp
          ring
        have h6 : 1 + 16 * D ≤ (1 + 16 * D) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        calc _ ≤ (x ^ m) ^ 4 * (1 + 16 * D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ (x ^ m) ^ 4 * (1 + 16 * D) ^ 4 := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = _ := by ring
    _ = _ := by rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- The fourth moment of the fast part. -/
private theorem fast_moment (hM : M.IsAdmissible) {ρ : ℝ} (hρ : M.s₀ < ρ) {κ' : ℝ} (hκ' : 0 < κ') (k v : M.Fld) {G : ℝ} (hG : 0 < G)
    (h : eLpNorm (M.centred (.ofReal ρ) k v) (.ofReal 4) (M.etaLaw (.ofReal ρ) k) ≤ .ofReal (G * ρ ^ (M.α / 2) * √(sqNorm v))) :
    16 * ∫⁻ η, ‖M.fast (.ofReal ρ) k κ' v η‖ₑ ^ 4 ∂M.etaLaw (.ofReal ρ) k ≤ (.ofReal (4 * G) * .ofReal (ρ ^ M.α * sqNorm v) ^ (1 / 2 : ℝ)) ^ 4 := by
  have hρ0 : 0 < ρ := hM.s₀_pos.trans hρ
  have hbk := ObsResponse.isBase_ofReal hM hρ k
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  rw [h4] at h
  obtain ⟨-, b1, -⟩ := slowPartMoments M hM _ k hbk κ' hκ' v 4 (by norm_num) (by norm_num)
  have e1 : ∫⁻ η, ‖M.fast (.ofReal ρ) k κ' v η‖ₑ ^ 4 ∂M.etaLaw (.ofReal ρ) k = eLpNorm (M.fast (.ofReal ρ) k κ' v) 4 (M.etaLaw (.ofReal ρ) k) ^ 4 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (ObsResponse.memLp_fast hM hbk κ' v).aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have e2 : √(ρ ^ M.α * sqNorm v) = ρ ^ (M.α / 2) * √(sqNorm v) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hρ0.le _), Real.sqrt_eq_rpow (ρ ^ M.α), ← Real.rpow_mul hρ0.le]
    congr 2
    ring
  have e3 : (.ofReal (4 * G) * .ofReal (ρ ^ M.α * sqNorm v) ^ (1 / 2 : ℝ) : ℝ≥0∞) = 2 * (2 * .ofReal (G * ρ ^ (M.α / 2) * √(sqNorm v))) := by
    have e4 (y : ℝ≥0∞) : 2 * (2 * y) = .ofReal 4 * y := by
      rw [← mul_assoc, h4]
      norm_num
    rw [← ofReal_sqrt, e2, ← ENNReal.ofReal_mul (by positivity), e4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [e1, e3, show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, ← mul_pow]
  gcongr
  exact b1.trans (by gcongr)

/-- A statement for all moments gives the statement for the moment of the order `4`. -/
private theorem at_four {P : (c₁ : ℝ) → (C : ℝ → ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} (h : ForObsSettingsMoments P) :
    ForObsSettings fun c₁ D M gbar Rmax => ∃ C : ℝ → ℝ, C 4 = D ∧ P c₁ C M gbar Rmax := fun K => by
  filter_upwards [h K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
  exact ⟨C 4, hC 4, g₀, hg₀, H.mono fun Rs ⟨ε₀, hε₀, H'⟩ => ⟨ε₀, hε₀, fun M gb Rm h1 h2 => ⟨C, rfl, H' M gb Rm h1 h2⟩⟩⟩

/-- **Lemma 16.6, the numbers `σ_i`** (`Phi44Eps.NoiseTermWeights.Stmt`, e.obs.sigma, line 6397). -/
theorem noiseTermWeights : Phi44Eps.NoiseTermWeights.Stmt := by
  refine MobilityBounds.forObsSettings_of (at_four obsNaturalSizeMoments) (at_four obsNaturalSizeLinearBounds) fun c₁ D G _ _ hD hG =>
    ⟨4 * G * (1 + 16 * D), by positivity, fun M _ Rmax hM _ _ ⟨C, hC, hmom⟩ ⟨C', hC', hlin⟩ => ?_⟩
  intro R h hR ρ hρ hρR hρm κ' hκ' v hv i₀ hi₀ x₀ m hm hm1 i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hρ' : M.s₀ < ρ := by linarith
  have H : Lengths M (layerLength ρ (j + 1)) (layerLength ρ j) ρ R := lengths_succ hρ0 hρR (hi₀.trans (layerLength_le hρ0 hi2))
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := H.basic hM
  have h5 : layerLength ρ (j + 1) < ρ := h2.trans_le H.hρ
  have hP := isProbabilityMeasure_obsLaw hM ρ R h
  have hνM := isMarkovKernel_obsKernel hM M.s₀ hρ0
  have hα : M.α = (3 + M.ε) / 2 := rfl
  let X (k : M.Fld) : ℝ≥0∞ := .ofReal (M.size ρ x₀ k ^ m)
  let A (k : M.Fld) : ℝ≥0∞ := ∫⁻ k', .ofReal (M.layerVar ρ κ' v j k k') ∂M.obsLaw (layerLength ρ j) (.ofReal ρ) k
  let B (k : M.Fld) : ℝ≥0∞ := .ofReal (ρ ^ M.α * sqNorm (v k))
  -- the bound for fixed `h_ρ = k`
  have hk (k : M.Fld) : ∫⁻ k', ∫⁻ q, .ofReal (M.size (layerLength ρ (j + 1)) x₀ q ^ m * ((M.layerMean ρ κ' v (j + 1) k q - M.layerMean ρ κ' v j k k') ^ 2 +
      (layerLength ρ (j + 1) / ρ) ^ M.α * M.layerVar ρ κ' v (j + 1) k q)) ∂M.obsLaw (layerLength ρ (j + 1)) (.ofReal (layerLength ρ j)) k' ∂M.obsLaw (layerLength ρ j) (.ofReal ρ) k ≤
      .ofReal (4 * G * (1 + 16 * D)) * ((X k * A k) ^ (1 / 2 : ℝ) * (X k * B k) ^ (1 / 2 : ℝ)) := by
    have hbk := ObsResponse.isBase_ofReal hM hρ' k
    have hPk := isProbabilityMeasure_obsLaw hM (layerLength ρ (j + 1)) (.ofReal ρ) k
    have mY : Measurable (M.fast (.ofReal ρ) k κ' (v k)) := (TwoScale.measurable_centred _ _ _).sub (TwoScale.measurable_slow _ _ _ _)
    have key := fixed_weight hM h1 h2 H.hρ k mY (ObsResponse.memLp_fast hM hbk κ' (v k)) ((measurable_size M (layerLength ρ (j + 1)) x₀).pow_const m)
      (fun q => Real.rpow_nonneg (zero_le_one.trans (one_le_obsSize h3.le x₀ q)) m) (r := (layerLength ρ (j + 1) / ρ) ^ M.α)
      (Real.rpow_le_one (div_pos h3 hρ0).le ((div_le_one hρ0).2 h5.le) (by linarith [hM.ε_nonneg]))
    refine key.trans ?_
    have hx : 1 ≤ M.size ρ x₀ k := one_le_obsSize hρ0.le x₀ k
    obtain ⟨g1, g2⟩ := hmom (.ofReal ρ) k ⟨⟨hbk, ENNReal.ofReal_le_ofReal hρ⟩, Or.inl (ENNReal.ofReal_le_ofReal hρm)⟩ (layerLength ρ (j + 1)) h1.le (ENNReal.ofReal_le_ofReal h5.le)
      (h5.le.trans hρm) x₀ 4 (by norm_num)
    rw [hC, ENNReal.toReal_ofReal hρ0.le] at g2
    have g3 : D * (1 + (layerLength ρ (j + 1) / ρ) ^ ((3 - M.α) / 2) * M.size ρ x₀ k) ^ (4 : ℝ) ≤ D * (2 * M.size ρ x₀ k) ^ (4 : ℝ) := by
      have g4 : (layerLength ρ (j + 1) / ρ) ^ ((3 - M.α) / 2) ≤ 1 := Real.rpow_le_one (div_pos h3 hρ0).le ((div_le_one hρ0).2 h5.le) (by linarith [hM.ε_le])
      have g5 : 0 ≤ (layerLength ρ (j + 1) / ρ) ^ ((3 - M.α) / 2) := Real.rpow_nonneg (div_pos h3 hρ0).le _
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hD.le
      have := mul_le_of_le_one_left (zero_le_one.trans hx) g4
      linarith
    have w1 := weight_moment h3.le hx hm hm1 hD x₀ g1 (g2.trans g3)
    have hl := ((hlin ρ k hρ hρm 4 (by norm_num)).1 (v k)).2
    rw [hC'] at hl
    have w2 := fast_moment hM hρ' hκ' k (v k) hG hl
    have e4 (a : ℝ≥0∞) : (a ^ 4) ^ (1 / 2 : ℝ) = a ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, sq_half]
    have w3 := mul_le_mul' (ENNReal.rpow_le_rpow w1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)) (ENNReal.rpow_le_rpow w2 (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    rw [e4, e4, ← mul_pow] at w3
    have w4 := ENNReal.rpow_le_rpow w3 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [sq_half] at w4
    refine (mul_le_mul_right w4 _).trans (le_of_eq ?_)
    have e5 : X k = X k ^ (1 / 2 : ℝ) * X k ^ (1 / 2 : ℝ) := by rw [← sq, half_sq]
    change A k ^ (1 / 2 : ℝ) * (.ofReal (1 + 16 * D) * X k * (.ofReal (4 * G) * B k ^ (1 / 2 : ℝ))) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_mul (p := 4 * G) (q := 1 + 16 * D) (by positivity)]
    generalize ENNReal.ofReal (4 * G) = y₁, ENNReal.ofReal (1 + 16 * D) = y₂
    calc _ = y₁ * y₂ * (X k * (A k ^ (1 / 2 : ℝ) * B k ^ (1 / 2 : ℝ))) := by ring
      _ = _ := by
        conv_lhs => rw [e5]
        ring
  -- the inequality of Cauchy and Schwarz over `h_ρ`
  have mX : Measurable X := ((measurable_size M ρ x₀).pow_const m).ennreal_ofReal
  have mB : Measurable B := by
    have : Continuous fun u : M.Fld => ρ ^ M.α * sqNorm u := by
      unfold sqNorm
      fun_prop
    exact (this.measurable.comp hv.measurable).ennreal_ofReal
  have mA : AEMeasurable A (M.obsLaw ρ R h) := by
    obtain ⟨-, Y, -, -, mY, eY⟩ := exists_measurable_fast hM hρ hκ' hv
    have hκj := isMarkovKernel_obsKernel hM (layerLength ρ j) hρ0
    have m1 : Measurable fun k => ∫⁻ q, .ofReal (Var[fun η => Y (k, η); M.etaLaw (.ofReal (layerLength ρ j)) q]) ∂obsKernel M (layerLength ρ j) ρ k :=
      Measurable.lintegral_kernel_prod_right' (κ := obsKernel M (layerLength ρ j) ρ) (measurable_var hM h4 mY).ennreal_ofReal
    refine ⟨_, m1, eY.mono fun k h6 => ?_⟩
    simp only [A, obsKernel_apply hM (layerLength ρ j) hρ0]
    refine lintegral_congr fun q => ?_
    rw [ObsModel.layerVar, variance_congr (h6 _ (h1.trans h2) q)]
  refine (lintegral_mono hk).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have cs : ∫⁻ k, (X k * A k) ^ (1 / 2 : ℝ) * (X k * B k) ^ (1 / 2 : ℝ) ∂M.obsLaw ρ R h ≤ (∫⁻ k, X k * A k ∂M.obsLaw ρ R h) ^ (1 / 2 : ℝ) * (∫⁻ k, X k * B k ∂M.obsLaw ρ R h) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_mul_norm_pow_le (p := 1 / 2) (q := 1 / 2) (mX.aemeasurable.mul mA) (mX.mul mB).aemeasurable (by norm_num) (by norm_num) (by norm_num)
  have e6 : ∫⁻ k, X k * B k ∂M.obsLaw ρ R h = ∫⁻ k, .ofReal (M.size ρ x₀ k ^ m * (ρ ^ M.α * sqNorm (v k))) ∂M.obsLaw ρ R h :=
    lintegral_congr fun k => (ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans (one_le_obsSize hρ0.le x₀ k)) m)).symm
  rw [e6] at cs
  exact (mul_le_mul_right cs _).trans_eq (mul_assoc _ _ _).symm

end Phi44Eps.Proofs
