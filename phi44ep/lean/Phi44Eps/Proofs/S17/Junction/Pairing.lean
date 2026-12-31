module

public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Proofs.S17.Junction.Linear
public import Phi44Eps.Proofs.S17.Junction.Superpose
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Main
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S17.Junction.Derivative
import Phi44Eps.Proofs.S17.Junction.Scales
import Phi44Eps.Proofs.S17.Junction.Static
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S20.Kernels.Weight

/-!
# The pairing of the derivative with a function of the form domain

Paper `paper/phi44eps.tex`, lines 7385–7426, for `u ≥ 0` that lives at sites where `h` is not large. The covariance of the remainder with `ψ` is bounded by its value at the scale `4s₀` (`start_term_sq_le`)
and by the integral over the scales. `PairingInputs` lists the numbers that are used.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

/-- `|C_R v|² ≤ χ_R² |v|²`. -/
theorem sqNorm_cov_le (hM : M.IsAdmissible) {R : ℝ} (hR : 0 < R) (v : M.Fld) : sqNorm (M.cov (.ofReal R) *ᵥ v) ≤ M.chi (.ofReal R) ^ 2 * sqNorm v := by
  have hn (x y : TorusSite M.N) : 0 ≤ M.cov (.ofReal R) x y := (SmoothGrad.covAt_bounds hM hR 0 x y).1.trans (SmoothGrad.covAt_bounds hM hR 0 x y).2
  have hs (x y : TorusSite M.N) : M.cov (.ofReal R) x y = M.cov (.ofReal R) y x := covariance_comm _ _
  have h4 (x : TorusSite M.N) : ∑ y, M.cov (.ofReal R) y x = M.chi (.ofReal R) := by
    rw [ObsModel.chi, ← Equiv.sum_comp (Equiv.addRight x)]
    exact Finset.sum_congr rfl fun y _ => by rw [MobilityBounds.isConv_cov M _, Equiv.coe_addRight, add_sub_cancel_right]
  refine Sharp.sqNorm_mulVec_le (SmoothGrad.chi_nonneg hM hR) (fun x => ?_) (fun y => ?_) v
  · simp only [abs_of_nonneg (hn _ _), hs x]
    exact (h4 x).le
  · simp only [abs_of_nonneg (hn _ _)]
    exact (h4 y).le

/-- `|b|² ≤ χ_R²|u|²` for the wave `b` of `u`. -/
theorem sqNorm_wave_le (hM : M.IsAdmissible) (J : JunctionConstants) (T κ : ℝ) (hR : 0 < M.farLength J T κ) (u : M.Fld) :
    sqNorm (wave M J T κ u) ≤ M.chi (.ofReal (M.farLength J T κ)) ^ 2 * sqNorm u :=
  (Sharp.sqNorm_smooth_le M _ _).trans ((Sharp.sqNorm_smooth_le M _ _).trans ((sqNorm_cov_le hM hR _).trans (mul_le_mul_of_nonneg_left (Sharp.sqNorm_smooth_le M _ _) (sq_nonneg _))))

theorem cov_comp_snd {R : ℝ≥0∞} {h : M.Fld} {f g : M.Fld → ℝ} (hf : MemLp f 2 (M.etaLaw R h)) (hg : MemLp g 2 (M.etaLaw R h)) :
    cov[fun p => f p.2, fun p => g p.2; M.fieldEtaLaw R h] = cov[f, g; M.etaLaw R h] := by
  rw [← MeanDeriv.map_snd_fieldEtaLaw] at hf hg ⊢
  exact (covariance_map hf.aestronglyMeasurable hg.aestronglyMeasurable measurable_snd.aemeasurable).symm

/-- **The start of the scales** (line 7424): `E[cov_{4s₀,h_{4s₀}}(F,ψ)]² ≤ 10θ⁻¹ var(F) 𝒟(ψ)`. -/
theorem start_term_sq_le (hM : M.IsAdmissible) {R : ℝ} (hR : 4 * M.s₀ ≤ R) (h : M.Fld) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal R) h ψ V)
    (hd : ∀ t : ℝ, 0 < t → 0 ≤ M.d t) (hstart : ∀ q : M.Fld, M.HasGradient (.ofReal (4 * M.s₀)) q ψ V → Var[ψ; M.etaLaw (.ofReal (4 * M.s₀)) q] ≤ 10 * M.θ⁻¹ * M.energy (.ofReal (4 * M.s₀)) q V V)
    {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal R) h)) :
    (∫ k, cov[F, fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂M.obsLaw (4 * M.s₀) (.ofReal R) h) ^ 2 ≤ Var[F; M.fieldEtaLaw (.ofReal R) h] * (10 * M.θ⁻¹ * M.energy (.ofReal R) h V V) := by
  have h0 := hM.s₀_pos
  have hr : M.s₀ < 4 * M.s₀ := by linarith
  have hb := MeanDeriv.isBase_ofReal hM (hr.trans_le hR) h
  have hθ := inv_pos.2 (ObsForm.θ_pos hM)
  have hR' : ENNReal.ofReal (4 * M.s₀) ≤ .ofReal R := ENNReal.ofReal_le_ofReal hR
  have hψ2 := MeanDeriv.memLp_comp_snd (CostDual.memLp_of_hasGradient hM hb hψ)
  have hα := ObsSlopes.α_pos hM
  obtain ⟨a1, -, -, a4⟩ := varianceAlongObservations M hM _ h hb _ hr hR' F hF
  have a5 : 0 ≤ ∫ t in coarseLengths (4 * M.s₀) (.ofReal R), M.α * M.d t * (∫ k, sqNorm (M.smooth t *ᵥ M.meanGradPair (.ofReal t) F k) ∂M.obsLaw t (.ofReal R) h) / t := by
    have es : coarseLengths (4 * M.s₀) (.ofReal R) = Set.Icc (4 * M.s₀) R := by
      ext t
      simp only [coarseLengths, Set.mem_ofPred_eq, Set.mem_Icc, ENNReal.ofReal_le_ofReal_iff (show 0 ≤ R by linarith)]
    rw [es]
    refine setIntegral_nonneg measurableSet_Icc fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    exact div_nonneg (mul_nonneg (mul_nonneg hα.le (hd t ht0)) (integral_nonneg fun k => Sharp.sqNorm_nonneg _)) ht0.le
  have b1 := (ObsVariance.variance_eq hM hb.chain hr.le hR' hψ2).1
  have c1 := ObsVariance.covariance_eq hM hb.chain hr.le hR' hF hψ2
  obtain ⟨f1, f2, f3⟩ := ObsResponse.energy_freezing hM hb hr hR' hψ
  set μ := M.obsLaw (4 * M.s₀) (.ofReal R) h
  have b2 : ∫ k, Var[fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ ≤ 10 * M.θ⁻¹ * M.energy (.ofReal R) h V V := by
    refine (integral_mono_ae b1 (f2.const_mul (10 * M.θ⁻¹)) (f1.mono fun k hk => ?_)).trans ?_
    · have hk2 := CostDual.memLp_of_hasGradient hM (MeanDeriv.isBase_ofReal hM hr k) hk
      have e := cov_comp_snd hk2 hk2
      rw [covariance_self hk2.aestronglyMeasurable.aemeasurable, covariance_self (MeanDeriv.memLp_comp_snd hk2).aestronglyMeasurable.aemeasurable] at e
      exact e.trans_le (hstart k hk)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left f3 (by positivity)
  have hq (c : ℝ) : 0 ≤ (∫ k, Var[F; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ) * (c * c) + 2 * (∫ k, cov[F, fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ) * c +
      ∫ k, Var[fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ := by
    have e : ∫ k, (Var[F; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] * (c * c) + 2 * cov[F, fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] * c +
        Var[fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k]) ∂μ = _ := (integral_add ((a1.mul_const _).add ((c1.const_mul 2).mul_const c)) b1).trans
          (congrArg (· + _) (integral_add (a1.mul_const _) ((c1.const_mul 2).mul_const c)))
    rw [integral_mul_const, integral_mul_const, integral_const_mul] at e
    rw [← e]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ObsVariance.ae_memLp_fieldEtaLaw hM hb.chain hr.le hR' hF, ObsVariance.ae_memLp_fieldEtaLaw hM hb.chain hr.le hR' hψ2] with k k1 k2
    have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal (4 * M.s₀)) k
    have h1 := variance_nonneg (c • F + fun p => ψ p.2) (M.fieldEtaLaw (.ofReal (4 * M.s₀)) k)
    rw [variance_add (k1.const_smul c) k2, covariance_smul_left, variance_smul] at h1
    simp only [Pi.zero_apply]
    linarith
  have hdisc := discrim_le_zero hq
  rw [discrim] at hdisc
  have hE : 0 ≤ ∫ k, Var[fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ := integral_nonneg fun k => variance_nonneg _ _
  have hA : ∫ k, Var[F; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ ≤ Var[F; M.fieldEtaLaw (.ofReal R) h] := by linarith only [a4, a5]
  calc _ ≤ (∫ k, Var[F; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ) * ∫ k, Var[fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂μ := by linarith only [hdisc]
    _ ≤ _ := mul_le_mul hA b2 hE (variance_nonneg _ _)

/-- **The numbers of the pairing estimate**, for `R = Λ^k ℓ` and `ℓ = ℓ_T(κ)`. `D` is absolute, `S` bounds `N_t` for `4s₀ ≤ t ≤ R`, and `L ≥ log(1 + (R/r_*)^{1/4})`. -/
structure PairingInputs (M : ObsModel) (J : JunctionConstants) (T κ D S X L : ℝ) : Prop where
  adm : M.IsAdmissible
  rate_pos : 0 < κ
  D_ge : 1 ≤ D
  S_nonneg : 0 ≤ S
  X_nonneg : 0 ≤ X
  start_le : 4 * M.s₀ ≤ M.farLength J T κ
  two_le : 2 ≤ M.farLength J T κ
  side : M.farLength J T κ ≤ M.N
  slow_pos : 0 < M.slowLength J T κ
  length_pos : 0 < M.length (.ofReal T) κ
  invMob_eq : M.invMob (.ofReal T) κ = (κ * M.length (.ofReal T) κ ^ M.α)⁻¹
  d_le : ∀ t : ℝ, 0 < t → 0 ≤ M.d t ∧ M.d t ≤ D * t ^ (-M.α)
  θ_le : M.θ⁻¹ ≤ D * M.farLength J T κ ^ M.α
  θ_start : M.θ⁻¹ * ((M.farLength J T κ / M.length (.ofReal T) κ) ^ M.α) ^ 2 ≤ D * M.farLength J T κ ^ M.α
  chi_le : M.chi (.ofReal (M.farLength J T κ)) ≤ D * M.farLength J T κ ^ M.α
  one_le : 1 ≤ (M.farLength J T κ / M.length (.ofReal T) κ) ^ M.α * M.invMob (.ofReal T) κ
  ratio_ge : 1 ≤ (M.farLength J T κ / M.length (.ofReal T) κ) ^ M.α
  log_le : Real.log (1 + (M.farLength J T κ / M.slowLength J T κ) ^ (1 / 4 : ℝ)) ≤ L
  cost_le : ∀ t ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ), M.cost t ≤ .ofReal S
  start : ∀ (q : M.Fld) (ψ : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient (.ofReal (4 * M.s₀)) q ψ V →
    Var[ψ; M.etaLaw (.ofReal (4 * M.s₀)) q] ≤ 10 * M.θ⁻¹ * M.energy (.ofReal (4 * M.s₀)) q V V
  cell : ∀ (h v : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ v → (∀ x, v x ≠ 0 → torusNorm (x - x₀) ≤ M.farLength J T κ) →
    ∀ s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ), M.weightedSq (M.farLength J T κ) h x₀ s (remGrad M J T κ s h v) ≤
      .ofReal (X * min 1 (s / M.slowLength J T κ) ^ (1 / 2 : ℝ) * M.farLength J T κ ^ (2 * M.α) * sqNorm v)

/-- `∂E_{t,q}[ψ]` for the pair law. -/
theorem meanGradPair_comp_snd (hM : M.IsAdmissible) {R t : ℝ} (hR : M.s₀ < R) (ht : M.s₀ < t) (h : M.Fld) {ψ : M.Fld → ℝ} (hψ : MemLp ψ 2 (M.etaLaw (.ofReal R) h)) (q : M.Fld) :
    M.meanGradPair (.ofReal t) (fun p => ψ p.2) q = M.meanGrad (.ofReal t) ψ q := by
  have e : (fun k => ∫ p, ψ p.2 ∂M.fieldEtaLaw (.ofReal t) k) = fun k => ∫ η, ψ η ∂M.etaLaw (.ofReal t) k := by
    funext k
    have h1 := hψ.aestronglyMeasurable.mono_ac (ObsResponse.etaLaw_ac hM (MeanDeriv.isBase_ofReal hM ht k) (MeanDeriv.isBase_ofReal hM hR h))
    rw [← MeanDeriv.map_snd_fieldEtaLaw] at h1 ⊢
    exact (integral_map measurable_snd.aemeasurable h1).symm
  exact congrArg (fun f => spinGradient f q) e

private theorem variance_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ] ≤ 2 * Var[X; μ] + 2 * Var[Y; μ] := by
  have h1 := variance_nonneg (X + Y) μ
  rw [variance_add hX hY] at h1
  rw [variance_sub hX hY]
  linarith

private theorem sq_add_four (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- **The pairing for `u ≥ 0` at sites where `h` is not large** (lines 7385–7426). -/
theorem pairing_sq_le {J : JunctionConstants} {T κ D S X L : ℝ} (I : PairingInputs M J T κ D S X L) (h : M.Fld) {u : M.Fld} (hu : 0 ≤ u)
    (hsupp : ∀ x, u x ≠ 0 → M.size (M.farLength J T κ) x h ≤ J.Λ / 2) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal (M.farLength J T κ)) h ψ V) :
    ((M.smooth (M.farLength J T κ) *ᵥ u) ⬝ᵥ M.meanGrad (.ofReal (M.farLength J T κ)) ψ h) ^ 2 ≤
      (300 * D ^ 4 * ((M.farLength J T κ / M.length (.ofReal T) κ) ^ M.α * M.invMob (.ofReal T) κ) + 524288 * D ^ 2 * L ^ 2 * X * S) *
        (M.farLength J T κ ^ (2 * M.α) * sqNorm u * M.energy (.ofReal (M.farLength J T κ)) h V V) := by
  have hM := I.adm
  have hκ := I.rate_pos
  have hD := I.D_ge
  have hSn := I.S_nonneg
  have hXn := I.X_nonneg
  have hs := I.start_le
  have hℓ := I.length_pos
  have hlog := I.log_le
  have hq := I.θ_start
  have hθ1 := I.θ_le
  have hχ1 := I.chi_le
  have hp1 := I.ratio_ge
  have hpa := I.one_le
  have ha := I.invMob_eq
  have h0 := hM.s₀_pos
  have hRpos : 0 < M.farLength J T κ := by linarith
  have hw := sqNorm_wave_le hM J T κ hRpos u
  have hmg := fun (s : ℝ) (h1 : M.s₀ < s) (h2 : s ≤ M.farLength J T κ) q => meanGradPair_eq hM J T hκ h1 h2 h u q
  have hrem := fun (s : ℝ) (h1 : s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ)) => lintegral_remGrad_le hM J T hκ (show M.s₀ < s by linarith [h1.1]) h1.2 I.two_le I.side h
    (X := X * min 1 (s / M.slowLength J T κ) ^ (1 / 2 : ℝ) * M.farLength J T κ ^ (2 * M.α))
    (mul_nonneg (mul_nonneg hXn (Real.rpow_nonneg (le_min zero_le_one (div_pos (by linarith [h1.1]) I.slow_pos).le) _)) (Real.rpow_nonneg hRpos.le _))
    (fun v x₀ a1 a2 a3 => I.cell h v x₀ a1 a2 a3 s h1) hu hsupp
  have hcost := I.cost_le
  have hslow := I.slow_pos
  have hstart := I.start
  have hd := I.d_le
  clear I
  set R := M.farLength J T κ
  set ℓ := M.length (.ofReal T) κ
  set b := wave M J T κ u
  set c := ℓ ^ (-M.α) with hc
  set p := (R / ℓ) ^ M.α with hp
  set Q := R ^ M.α with hQ
  set a := M.invMob (.ofReal T) κ
  set E := M.energy (.ofReal R) h V V
  set N := sqNorm u
  set A := M.smooth R *ᵥ u
  set Y := M.fast (.ofReal R) h κ b
  have hR1 : M.s₀ < R := by linarith
  have hb := MeanDeriv.isBase_ofReal hM hR1 h
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal R) h
  have hα := ObsSlopes.α_pos hM
  have hα2 : M.α ≤ 2 := by
    have := hM.ε_le
    unfold ObsModel.α alphaExp
    linarith
  have hθ := inv_pos.2 (ObsForm.θ_pos hM)
  have hN : 0 ≤ N := Sharp.sqNorm_nonneg u
  have hE : 0 ≤ E := CostDual.energy_nonneg hM hb V
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hRpos _
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  have hc0 : 0 < c := Real.rpow_pos_of_pos hℓ _
  have hcQ : c * Q = p := by rw [hc, hp, hQ, Real.div_rpow hRpos.le hℓ.le, Real.rpow_neg hℓ.le]; ring
  have hcκ : c * κ⁻¹ = a := by rw [ha, hc, Real.rpow_neg hℓ.le, mul_inv, mul_comm]
  have hQ2 : R ^ (2 * M.α) = Q ^ 2 := by rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hRpos.le, mul_comm]; norm_num
  have hχ0 : 0 ≤ M.chi (.ofReal R) := SmoothGrad.chi_nonneg hM hRpos
  have hD0 : 0 < D := by linarith
  have hwN : sqNorm b ≤ D ^ 2 * Q ^ 2 * N := hw.trans (by rw [← mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hχ0 hχ1 2) hN)
  have hVb : Var[M.obs b; M.etaLaw (.ofReal R) h] ≤ 2 * D ^ 3 * Q ^ 3 * N := by
    refine (variance_obs_le hM hR1 h b).trans ?_
    calc _ ≤ (2 * D * Q) * (D ^ 2 * Q ^ 2 * N) := mul_le_mul (by linarith) hwN (Sharp.sqNorm_nonneg _) (by positivity)
      _ = _ := by ring
  have hψ2 := CostDual.memLp_of_hasGradient hM hb hψ
  have hψ3 := MeanDeriv.memLp_comp_snd hψ2
  have hY : MemLp Y 2 (M.etaLaw (.ofReal R) h) := fast_memLp hM hR1 le_rfl h h hκ b
  have hY3 := (MeanDeriv.memLp_comp_snd hY).const_mul c
  have hA3 := memLp_linear hM (.ofReal R) h A
  obtain ⟨g1, g2⟩ := fast_term_sq_le hM hR1 h b hκ hψ
  -- the function `F` and its variance
  let F : M.Fld × M.Fld → ℝ := fun p => A ⬝ᵥ p.1 - c * Y p.2
  have hF : MemLp F 2 (M.fieldEtaLaw (.ofReal R) h) := hA3.sub hY3
  have hVY : Var[fun p => c * Y p.2; M.fieldEtaLaw (.ofReal R) h] = c ^ 2 * Var[Y; M.etaLaw (.ofReal R) h] := by
    rw [variance_const_mul]
    congr 1
    have e := cov_comp_snd hY hY
    rwa [covariance_self hY.aestronglyMeasurable.aemeasurable, covariance_self (MeanDeriv.memLp_comp_snd hY).aestronglyMeasurable.aemeasurable] at e
  have hVF : Var[F; M.fieldEtaLaw (.ofReal R) h] ≤ 6 * D ^ 3 * p ^ 2 * Q * N := by
    have h1 : Var[F; M.fieldEtaLaw (.ofReal R) h] ≤ _ := variance_sub_le hA3 hY3
    rw [hVY] at h1
    have h2 : Var[fun p => A ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal R) h] ≤ D * Q * N :=
      (variance_linear_le hM hRpos h A).trans (mul_le_mul hχ1 (Sharp.sqNorm_smooth_le M R u) (Sharp.sqNorm_nonneg _) (by positivity))
    have h3 : c ^ 2 * Var[Y; M.etaLaw (.ofReal R) h] ≤ 2 * D ^ 3 * p ^ 2 * Q * N :=
      (mul_le_mul_of_nonneg_left (g2.trans hVb) (sq_nonneg c)).trans_eq (by rw [← hcQ]; ring)
    have h4 : D * Q * N ≤ D ^ 3 * p ^ 2 * Q * N := by
      have h5 : D * 1 ≤ D ^ 3 * p ^ 2 := mul_le_mul (le_self_pow₀ hD (by norm_num)) (one_le_pow₀ hp1) zero_le_one (by positivity)
      rw [mul_one] at h5
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hQ0.le) hN
    linarith
  -- the four terms
  have t1 := start_term_sq_le hM hs h hψ (fun t ht => (hd t ht).1) (fun q => hstart q ψ V) hF
  have t2 := abs_scale_integral_le hM hD0 hd (A := 512 * X * Q ^ 2 * N) (S := S) (E := E) hs hslow (by positivity) hSn hE h
    (a := fun t => remGrad M J T κ t h u) (b := fun t q => M.smooth t *ᵥ M.meanGrad (.ofReal t) ψ q) (fun t => measurable_remGrad J T κ t h u) (fun t => measurable_smooth_meanGrad t ψ)
    (fun t ht => (hrem t ht).trans_eq (by rw [hQ2]; congr 1; ring)) fun t ht => lintegral_dual_le hM ht.1 ht.2 h hψ hSn (hcost t ht)
  have t3 := gradient_term_sq_le hM (by linarith) h hu hψ
  have key := pairing_split hM hR1 h A hψ fun x => integrable_gradient hM hR1 h hψ x
  have e1 : cov[fun p => A ⬝ᵥ p.1, fun p => ψ p.2; M.fieldEtaLaw (.ofReal R) h] = cov[F, fun p => ψ p.2; M.fieldEtaLaw (.ofReal R) h] + c * cov[Y, ψ; M.etaLaw (.ofReal R) h] := by
    have h1 : cov[F, fun p => ψ p.2; M.fieldEtaLaw (.ofReal R) h] = _ := covariance_sub_left hA3 hY3 hψ3
    rw [h1, covariance_const_mul_left, cov_comp_snd hY hψ2, sub_add_cancel]
  have e2 := (covarianceAlongObservations M hM _ h hb (4 * M.s₀) (by linarith) (ENNReal.ofReal_le_ofReal hs) F _ hF hψ3).2.2.2
  have e3 : ∫ t in coarseLengths (4 * M.s₀) (.ofReal R), M.α * M.d t *
        (∫ k, (M.smooth t *ᵥ M.meanGradPair (.ofReal t) F k) ⬝ᵥ (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (fun p => ψ p.2) k) ∂M.obsLaw t (.ofReal R) h) / t =
      ∫ t in coarseLengths (4 * M.s₀) (.ofReal R), M.α * M.d t * (∫ k, remGrad M J T κ t h u k ⬝ᵥ (M.smooth t *ᵥ M.meanGrad (.ofReal t) ψ k) ∂M.obsLaw t (.ofReal R) h) / t := by
    have es : coarseLengths (4 * M.s₀) (.ofReal R) = Set.Icc (4 * M.s₀) R := by
      ext t
      simp only [coarseLengths, Set.mem_ofPred_eq, Set.mem_Icc, ENNReal.ofReal_le_ofReal_iff hRpos.le]
    rw [es]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have ht1 : M.s₀ < t := by linarith [ht.1]
    have h1 (k : M.Fld) : M.meanGradPair (.ofReal t) F k = M.meanGrad (.ofReal t) (M.cellRemainder J T κ h u) k := hmg t ht1 ht.2 k
    simp only [h1, meanGradPair_comp_snd hM hR1 ht1 h hψ2, remGrad]
  rw [e3] at e2
  rw [key, e1, e2]
  set I1 := ∫ k, cov[F, fun p => ψ p.2; M.fieldEtaLaw (.ofReal (4 * M.s₀)) k] ∂M.obsLaw (4 * M.s₀) (.ofReal R) h
  set I2 := ∫ t in coarseLengths (4 * M.s₀) (.ofReal R), M.α * M.d t * (∫ k, remGrad M J T κ t h u k ⬝ᵥ (M.smooth t *ᵥ M.meanGrad (.ofReal t) ψ k) ∂M.obsLaw t (.ofReal R) h) / t
  set I3 := cov[Y, ψ; M.etaLaw (.ofReal R) h]
  set I4 := M.θ⁻¹ * ∫ η, A ⬝ᵥ V η ∂M.etaLaw (.ofReal R) h
  have hNE : 0 ≤ Q ^ 2 * N * E := by positivity
  have b1 : I1 ^ 2 ≤ 60 * D ^ 4 * (Q ^ 2 * N * E) := by
    refine t1.trans ((mul_le_mul_of_nonneg_right hVF (by positivity)).trans ?_)
    calc _ = 60 * D ^ 3 * Q * N * E * (M.θ⁻¹ * p ^ 2) := by ring
      _ ≤ 60 * D ^ 3 * Q * N * E * (D * Q) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring
  have b2 : I2 ^ 2 ≤ 131072 * D ^ 2 * L ^ 2 * X * S * (Q ^ 2 * N * E) := by
    have hl0 : 0 ≤ Real.log (1 + (R / M.slowLength J T κ) ^ (1 / 4 : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (Real.rpow_nonneg (div_pos hRpos hslow).le _))
    have h1 : |I2| ≤ 2 * D * √(512 * X * Q ^ 2 * N * S * E) * (8 * L) := t2.trans (by gcongr)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    exact h2.trans_eq (by ring)
  have b3 : (c * I3) ^ 2 ≤ 2 * D ^ 3 * (p * a) * (Q ^ 2 * N * E) := by
    rw [mul_pow]
    calc c ^ 2 * I3 ^ 2 ≤ c ^ 2 * (κ⁻¹ * (2 * D ^ 3 * Q ^ 3 * N) * E) :=
          mul_le_mul_of_nonneg_left (g1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVb (inv_pos.2 hκ).le) hE)) (sq_nonneg c)
      _ = 2 * D ^ 3 * ((c * Q) * (c * κ⁻¹)) * (Q ^ 2 * N * E) := by ring
      _ = _ := by rw [hcQ, hcκ]
  have b4 : I4 ^ 2 ≤ 3 * D ^ 2 * (Q ^ 2 * N * E) := by
    refine t3.trans ?_
    calc _ ≤ (D * Q) * (3 * (D * Q)) * N * E := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hθ1 (by linarith) (by positivity) (by positivity)) hN) hE
      _ = _ := by ring
  have hD3 : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have hD2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have hD4 : D ^ 4 ≤ D ^ 4 * (p * a) := le_mul_of_one_le_right (by positivity) hpa
  have hD5 : D ^ 3 * (p * a) ≤ D ^ 4 * (p * a) := mul_le_mul_of_nonneg_right hD3 (by linarith)
  rw [hQ2]
  have h9 : 240 * D ^ 4 + 8 * D ^ 3 * (p * a) + 12 * D ^ 2 ≤ 300 * D ^ 4 * (p * a) := by linarith only [hD2, hD4, hD5, show 0 ≤ D ^ 4 by positivity]
  calc (I1 + I2 + c * I3 + I4) ^ 2 ≤ 4 * (I1 ^ 2 + I2 ^ 2 + (c * I3) ^ 2 + I4 ^ 2) := sq_add_four _ _ _ _
    _ ≤ (240 * D ^ 4 + 8 * D ^ 3 * (p * a) + 12 * D ^ 2 + 524288 * D ^ 2 * L ^ 2 * X * S) * (Q ^ 2 * N * E) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hNE

end Phi44Eps.Proofs.Junction
