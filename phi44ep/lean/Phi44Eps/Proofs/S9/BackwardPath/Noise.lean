module

public import Phi44Eps.Proofs.S9.BackwardPath.NoiseScale
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Systems
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The noise of the backward path at all lengths

For `r ∈ [R₀,R]` and `b ∈ ℝ³` there is one random variable `T`, with moments bounded by absolute constants, such that `|M_v(x)| ≤ 16 T r^{-κ} v^{-s+κ} (1 + |x - rb|/v)`, `s = (3+α)/2`, `κ = 1/100`, simultaneously for all `v ∈ [r,R]`
and all `x`, and such that the derivatives of order at most two of `z ↦ r^s M_r(rz)` are at most `T(1+|z-b|)`: take the bounds at the lengths `2^k r` with the weights `2^{-κk}` (`exists_noiseBound`). This replaces the moment bounds for
`M_r` at single lengths in the paper's Lemma 9.11 (`paper/phi44eps.tex`, line 3232).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Phi44Eps.Proofs.BackPath

/-- The bound of the noise on `[r,R]`, with the extension `E` to functions on `ℝ³` and the centre `b`. -/
@[expose] def NoiseBound {X Ω : Type} [MeasurableSpace Ω] (pos : X → Space) (E : (X → ℝ) → Space → ℝ) (ε R : ℝ) (C : ℕ → ℝ) (M : Ω → ℝ → X → ℝ) (P : Measure Ω) (r : ℝ) (b : Space) : Prop :=
  ∃ T : Ω → ℝ≥0∞, Measurable T ∧ (∀ p, 4 ≤ p → ∫⁻ ω, T ω ^ p ∂P ≤ ENNReal.ofReal (C p)) ∧ ∀ᵐ ω ∂P,
    (∀ v ∈ Icc r R, ∀ x, ENNReal.ofReal |M ω v x| ≤ T ω * ENNReal.ofReal (16 * r ^ (-(1 / 100) : ℝ) * (v ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * (1 + ‖pos x - r • b‖ / v)))) ∧
    ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => r ^ ((3 + alphaExp ε) / 2) * E (M ω r) (r • z)) z‖ ≤ T ω * ENNReal.ofReal (1 + ‖z - b‖)

private noncomputable def dyadic : ℝ := 2 ^ (-(1 / 100) : ℝ)

private theorem dyadic_pos : 0 < dyadic := Real.rpow_pos_of_pos two_pos _

private theorem dyadic_lt_one : dyadic < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

private theorem real_bound {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {r v : ℝ} (hr : 0 < r) {k : ℕ} (h1 : 2 ^ k * r ≤ v) (h2 : v < 2 ^ (k + 1) * r) {d : ℝ} (hd : 0 ≤ d) :
    ((2 ^ k * r) ^ ((3 + alphaExp ε) / 2))⁻¹ * ((dyadic ^ k)⁻¹ * (1 + d / (2 ^ k * r))) ≤ 16 * r ^ (-(1 / 100) : ℝ) * (v ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * (1 + d / v)) := by
  set s := (3 + alphaExp ε) / 2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; unfold alphaExp; linarith [hε.1]
  have hs3 : s ≤ 3 := by rw [hs]; unfold alphaExp; linarith [hε.2]
  have hh : 0 < 2 ^ k * r := by positivity
  have hv : 0 < v := hh.trans_le h1
  have hhv : v / 2 ≤ 2 ^ k * r := by rw [pow_succ] at h2; linarith
  have e1 : ((2 ^ k * r) ^ s)⁻¹ ≤ 8 * v ^ (-s) := by
    calc ((2 ^ k * r) ^ s)⁻¹ ≤ ((v / 2) ^ s)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hhv hs0)
      _ = 2 ^ s * v ^ (-s) := by rw [Real.div_rpow hv.le two_pos.le, inv_div, Real.rpow_neg hv.le, div_eq_mul_inv]
      _ ≤ 2 ^ (3 : ℝ) * v ^ (-s) := by gcongr; norm_num
      _ = _ := by norm_num
  have e2 : (dyadic ^ k)⁻¹ ≤ r ^ (-(1 / 100) : ℝ) * v ^ (1 / 100 : ℝ) := by
    calc (dyadic ^ k)⁻¹ = (2 ^ k) ^ (1 / 100 : ℝ) := by
          rw [dyadic, Real.rpow_neg two_pos.le, inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm]
      _ ≤ (v / r) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hr).2 h1) (by norm_num)
      _ = _ := by rw [Real.div_rpow hv.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv, mul_comm]
  have e3 : 1 + d / (2 ^ k * r) ≤ 2 * (1 + d / v) := by
    have : d / (2 ^ k * r) ≤ d / (v / 2) := div_le_div_of_nonneg_left hd (by positivity) hhv
    have e : d / (v / 2) = 2 * (d / v) := by field_simp
    linarith
  have e4 : v ^ (-s) * v ^ (1 / 100 : ℝ) = v ^ (-(s - 1 / 100)) := by
    rw [← Real.rpow_add hv]
    congr 1
    ring
  have hq := dyadic_pos
  calc _ ≤ 8 * v ^ (-s) * (r ^ (-(1 / 100) : ℝ) * v ^ (1 / 100 : ℝ) * (2 * (1 + d / v))) := by gcongr
    _ = 16 * r ^ (-(1 / 100) : ℝ) * (v ^ (-s) * v ^ (1 / 100 : ℝ) * (1 + d / v)) := by ring
    _ = _ := by rw [e4]

/-- **The noise at all lengths.** -/
theorem exists_noiseBound (C : ℕ → ℝ) : ∃ C' : ℕ → ℝ, ∀ {X Ω : Type} [MeasurableSpace Ω] {pos : X → Space} {E : (X → ℝ) → Space → ℝ} (_ : ∀ g x, E g (pos x) = g x) {ε : ℝ} (_ : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ} {M : Ω → ℝ → X → ℝ} {P : Measure Ω}
    {r : ℝ}, 0 < r → r ≤ R → (∀ h, r ≤ h → h ≤ R → ∀ b', ScaleBound E ε R C M P h b') → ∀ b, NoiseBound pos E ε R C' M P r b := by
  refine ⟨fun p => (1 - dyadic)⁻¹ * |C p|, fun {X Ω} _ {pos E} hE {ε} hε {R M P r} hr hrR hS b => ?_⟩
  have hh (k : ℕ) : r ≤ 2 ^ k * r := le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)
  have hex (k : ℕ) : ∃ T : Ω → ℝ≥0∞, Measurable T ∧ (∀ p, 4 ≤ p → ∫⁻ ω, T ω ^ p ∂P ≤ ENNReal.ofReal |C p|) ∧ ∀ᵐ ω ∂P, 2 ^ k * r ≤ R → ∀ v ∈ Icc (2 ^ k * r) R, ∀ j ≤ 2, ∀ z,
      ENNReal.ofReal ‖iteratedFDeriv ℝ j (fun z => (2 ^ k * r) ^ ((3 + alphaExp ε) / 2) * E (M ω v) ((2 ^ k * r) • z)) z‖ ≤ T ω * ENNReal.ofReal (1 + ‖z - (r / (2 ^ k * r)) • b‖) := by
    by_cases hk : 2 ^ k * r ≤ R
    · obtain ⟨T, h1, h2, h3⟩ := hS _ (hh k) hk ((r / (2 ^ k * r)) • b)
      exact ⟨T, h1, fun p hp => (h2 p hp).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)), h3.mono fun ω h _ => h⟩
    · exact ⟨fun _ => 0, measurable_const, fun p hp => by simp [show p ≠ 0 by omega], .of_forall fun ω h => absurd h hk⟩
  choose T hTm hTp hT using hex
  have hq := dyadic_pos
  have hq1 := dyadic_lt_one
  have hle (k : ℕ) (ω : Ω) : T k ω ≤ ENNReal.ofReal ((dyadic ^ k)⁻¹) * ⨆ k, ENNReal.ofReal (dyadic ^ k) * T k ω := by
    have h1 := le_iSup (fun k => ENNReal.ofReal (dyadic ^ k) * T k ω) k
    calc T k ω = ENNReal.ofReal ((dyadic ^ k)⁻¹) * (ENNReal.ofReal (dyadic ^ k) * T k ω) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right h1 _
  refine ⟨fun ω => ⨆ k, ENNReal.ofReal (dyadic ^ k) * T k ω, Measurable.iSup fun k => (hTm k).const_mul _, fun p hp => ?_, ?_⟩
  · have hp0 : p ≠ 0 := by omega
    calc _ ≤ ∫⁻ ω, ∑' k, (ENNReal.ofReal (dyadic ^ k) * T k ω) ^ p ∂P := lintegral_mono fun ω => iSup_pow_le_tsum _ hp0
      _ = ∑' k, ENNReal.ofReal (dyadic ^ k) ^ p * ∫⁻ ω, T k ω ^ p ∂P := by
          rw [lintegral_tsum fun k => (((hTm k).const_mul _).pow_const p).aemeasurable]
          refine tsum_congr fun k => ?_
          simp only [mul_pow]
          exact lintegral_const_mul _ ((hTm k).pow_const p)
      _ ≤ ∑' k, ENNReal.ofReal (dyadic ^ k) * ENNReal.ofReal |C p| := by
          refine ENNReal.tsum_le_tsum fun k => mul_le_mul' ?_ (hTp k p hp)
          exact pow_le_of_le_one zero_le (ENNReal.ofReal_le_one.2 (pow_le_one₀ hq.le hq1.le)) hp0
      _ = _ := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_of_lt_one hq.le hq1), tsum_geometric_of_lt_one hq.le hq1, ENNReal.ofReal_mul (inv_nonneg.2 (by linarith))]
  · filter_upwards [ae_all_iff.2 hT] with ω hω
    refine ⟨fun v hv x => ?_, fun j hj z => ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hr).2 hv.1) one_lt_two
      rw [le_div_iff₀ hr] at hk1
      rw [div_lt_iff₀ hr] at hk2
      set h := 2 ^ k * r with hhdef
      have hh0 : 0 < h := by positivity
      have h1 := hω k (hk1.trans hv.2) v ⟨hk1, hv.2⟩ 0 (by norm_num) (h⁻¹ • pos x)
      have hhs : 0 < h ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hh0 _
      have e1 : ‖h⁻¹ • pos x - (r / h) • b‖ = ‖pos x - r • b‖ / h := by
        have : h⁻¹ • pos x - (r / h) • b = h⁻¹ • (pos x - r • b) := by rw [smul_sub, smul_smul, inv_mul_eq_div]
        rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh0.le), inv_mul_eq_div]
      rw [norm_iteratedFDeriv_zero, smul_inv_smul₀ hh0.ne', hE, Real.norm_eq_abs, abs_mul, abs_of_pos hhs, e1] at h1
      calc ENNReal.ofReal |M ω v x| = ENNReal.ofReal ((h ^ ((3 + alphaExp ε) / 2))⁻¹) * ENNReal.ofReal (h ^ ((3 + alphaExp ε) / 2) * |M ω v x|) := by
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hhs.ne']
        _ ≤ ENNReal.ofReal ((h ^ ((3 + alphaExp ε) / 2))⁻¹) * (ENNReal.ofReal ((dyadic ^ k)⁻¹) * (⨆ k, ENNReal.ofReal (dyadic ^ k) * T k ω) * ENNReal.ofReal (1 + ‖pos x - r • b‖ / h)) := by
            gcongr
            exact h1.trans (mul_le_mul_left (hle k ω) _)
        _ = (⨆ k, ENNReal.ofReal (dyadic ^ k) * T k ω) * ENNReal.ofReal ((h ^ ((3 + alphaExp ε) / 2))⁻¹ * ((dyadic ^ k)⁻¹ * (1 + ‖pos x - r • b‖ / h))) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal (real_bound hε hr hk1 hk2 (norm_nonneg _))) _
    · have h1 := hω 0 (by simpa using hrR) r ⟨by simp, hrR⟩ j hj z
      simp only [pow_zero, one_mul, div_self hr.ne', one_smul] at h1
      refine h1.trans (mul_le_mul_left ((hle 0 ω).trans_eq ?_) _)
      simp

/-! ### The kernels of the two systems -/

private theorem isSpectral_space {ε : ℝ} {a R : ℝ} (ha : 0 < a) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) :
    IsSpectral (fun x => x) (fun u x y => (twoLawBackwardSystem ε N g lam O).kernel u x y / u) ε a R (fun p => ‖p‖ ^ 2) univ := by
  refine ⟨by fun_prop, MeasurableSet.univ, fun p _ => by linarith [sq_nonneg ‖p‖], fun u hu x y => ?_, fun x y => ?_⟩
  · have hu0 : 0 < u := ha.trans_le hu.1
    change cutDensity ε u (x - y) / u = _
    rw [FreeField.cutDensity_eq ε hu0]
    simp only [cutDensityFourier, specAmp, mul_assoc, integral_const_mul, indicator_univ, Pi.one_apply, one_mul]
    ring
  · refine ((PathPosed.continuousOn_cutDensity ε ha (x - y)).const_mul 2).congr fun u hu => ?_
    change cutDensity ε u (x - y) / u = _
    ring

private theorem lower_lapSymbol {p : Space} (hp : p ∈ brillouinZone) : ‖p‖ ^ 2 / 4 ≤ lapSymbol p := by
  have h (k : Fin 3) : p k ^ 2 / 4 ≤ 2 * (1 - Real.cos (p k)) := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq (x := p k) (abs_le.2 (hp k))
    have h2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
    have h3 : 1 / 16 * p k ^ 2 ≤ 1 / Real.pi ^ 2 * p k ^ 2 := by gcongr
    have h4 : 2 / Real.pi ^ 2 * p k ^ 2 = 2 * (1 / Real.pi ^ 2 * p k ^ 2) := by ring
    linarith
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by simpa only [Real.norm_eq_abs, sq_abs] using h k

private theorem momentumDot_eq_inner (p : Space) (x : Site) : momentumDot p x = ⟪p, siteToSpace x⟫ := by
  simp only [momentumDot, PiLp.inner_apply, siteToSpace, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem isSpectral_site {ε : ℝ} {a R : ℝ} (ha : 0 < a) (g : ℝ≥0∞) (lam : ℝ) :
    IsSpectral siteToSpace (fun u x y => (latticeBackwardSystem ε g lam).kernel u x y / u) ε a R lapSymbol brillouinZone := by
  have hmeas : MeasurableSet brillouinZone := Fourier.isCompact_brillouinZone.measurableSet
  refine ⟨Fourier.continuous_lapSymbol.measurable, hmeas, fun p hp => lower_lapSymbol hp, fun u hu x y => ?_, fun x y => ?_⟩
  · have hu0 : 0 < u := ha.trans_le hu.1
    change flowKernel ε u (x - y) / u = _
    have hxy : siteToSpace x - siteToSpace y = siteToSpace (x - y) := by
      ext k
      simp [siteToSpace]
    have e (p : Space) : specAmp ε u * (brillouinZone.indicator 1 p * Real.exp (-(u ^ 2 * lapSymbol p))) * Real.cos ⟪p, siteToSpace x - siteToSpace y⟫ =
        brillouinZone.indicator (fun p => specAmp ε u * (Real.exp (-(u ^ 2 * lapSymbol p)) * Real.cos ⟪p, siteToSpace x - siteToSpace y⟫)) p := by
      by_cases hp : p ∈ brillouinZone
      · simp only [indicator_of_mem hp, Pi.one_apply, one_mul, mul_assoc]
      · simp only [indicator_of_notMem hp, zero_mul, mul_zero]
    simp only [e]
    rw [integral_indicator hmeas, integral_const_mul]
    simp only [hxy, flowKernel, smoothingKernel, heatKernel, laplaceKernel, specAmp, momentumDot_eq_inner, neg_mul]
    ring
  · exact PathPosed.continuousOn_flowKernel ε ha (x - y)

/-- **The noise of the two systems.** -/
theorem exists_noise : ∃ C : ℕ → ℝ, ∀ {ε : ℝ}, ε ∈ Icc (0 : ℝ) (1 / 5) → ∀ {R₀ R : ℝ}, 0 < R₀ →
    (∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → Space → ℝ}, (twoLawBackwardSystem ε N g lam O).IsNoise R₀ R M P →
      ∀ r ∈ Icc R₀ R, ∀ b, NoiseBound (fun x => x) (fun g => g) ε R C M P r b) ∧
    (1 ≤ R₀ → ∀ (g : ℝ≥0∞) (lam : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → Site → ℝ}, (latticeBackwardSystem ε g lam).IsNoise R₀ R M P →
      ∀ r ∈ Icc R₀ R, ∀ b, NoiseBound siteToSpace (blend 0) ε R C M P r b) := by
  obtain ⟨C₁, h₁⟩ := scaleBound_space
  obtain ⟨C₂, h₂⟩ := scaleBound_site
  obtain ⟨C₁', h₁'⟩ := exists_noiseBound C₁
  obtain ⟨C₂', h₂'⟩ := exists_noiseBound C₂
  have hmono {X Ω : Type} [MeasurableSpace Ω] {pos : X → Space} {E : (X → ℝ) → Space → ℝ} {ε R r : ℝ} {M : Ω → ℝ → X → ℝ} {P : Measure Ω} {b : Space} {C C' : ℕ → ℝ} (hC : ∀ p, C p ≤ C' p) (h : NoiseBound pos E ε R C M P r b) : NoiseBound pos E ε R C' M P r b := by
    obtain ⟨T, h1, h2, h3⟩ := h
    exact ⟨T, h1, fun p hp => (h2 p hp).trans (ENNReal.ofReal_le_ofReal (hC p)), h3⟩
  refine ⟨fun p => max (C₁' p) (C₂' p), fun {ε} hε {R₀ R} hR₀ => ⟨fun N g lam O Ω _ P M hM r hr b => ?_, fun hR1 g lam Ω _ P M hM r hr b => ?_⟩⟩
  · have hr0 := hR₀.trans_le hr.1
    refine hmono (fun p => le_max_left _ _) (h₁' (fun _ _ => rfl) hε hr0 hr.2 (fun h hrh hhR b' => ?_) b)
    refine h₁ (isSpectral_space hR₀ N g lam O) hε hM.gaussian ?_ h (hr0.trans_le hrh) (hr.1.trans hrh) hhR b'
    filter_upwards [hM.tame] with ω hω
    obtain ⟨m, hm1, hm2, -⟩ := hω
    have h3 := hm2 0 (by norm_num) (fun i => i.elim0)
    refine h3.congr fun p hp => ?_
    rw [(hm1 p.1 hp.1).2 p.2]
    simp only [coordDeriv, iteratedFDeriv_zero_apply]
    rfl
  · have hr0 := hR₀.trans_le hr.1
    refine hmono (fun p => le_max_right _ _) (h₂' (fun g x => blend_site g x) hε hr0 hr.2 (fun h hrh hhR b' => ?_) b)
    exact h₂ (isSpectral_site hR₀ g lam) hε hM.gaussian h (hR1.trans (hr.1.trans hrh)) (hr.1.trans hrh) hhR b'

end Phi44Eps.Proofs.BackPath
