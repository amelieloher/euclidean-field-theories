module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Moments.Kernel
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S1112.Moments.Weighted
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.LatticeChain.Growth
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.LatticeChain.Main

/-!
# Lemma 11.1: removing the cutoff

Paper `paper/phi44eps.tex`, lines 3772–3821. Let `r = ℓR` and `δ = ℓ^{-(3-α)/2} ≤ 1`. Given the observation `h_r` the field has the law `E_{r,h_r}`, and
`|log E_{r,h}[e^{Φ_R(f)}] - log E_r[e^{Φ_R(f)}]| ≤ ⟨|f^R|, G_r|h|⟩` (e.scal.source). At `h = h_r` the right side is `δ Z` with `Z = ∑_x v(x)|h_r(x)|` and `∑_x v(x) ≤ C_a r^{(3+α)/2}`, so
`E[e^Z] ≤ K_a` by (e.scal.obs) and Jensen's inequality.

The end of the proof is shorter than in the paper: since `δ ≤ 1`, convexity gives `E[e^{δZ}] ≤ 1 + δ K_a`, and `E[e^{-δZ}] ≥ e^{-δ E[Z]} ≥ e^{-δ K_a}`. So the difference of the logarithms is at
most `K_a δ`, without the second moment of `Z`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ScalingMoments

/-- The end of the proof (lines 3812–3820): `L(ω) ∈ [e^{-δZ} L₀, e^{δZ} L₀]` and `E[e^Z] ≤ K` give `|log E[L] - log L₀| ≤ K δ`. -/
private theorem abs_log_integral_sub_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L Z : Ω → ℝ} {L₀ δ K : ℝ} (hL : Integrable L P)
    (hLpos : ∀ᵐ ω ∂P, 0 < L ω) (hL₀ : 0 < L₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hZm : AEStronglyMeasurable Z P) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZ : ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂P ≤ ENNReal.ofReal K) (hK : 0 ≤ K) (hLZ : ∀ᵐ ω ∂P, |Real.log (L ω) - Real.log L₀| ≤ δ * Z ω) :
    |Real.log (∫ ω, L ω ∂P) - Real.log L₀| ≤ K * δ := by
  have h0 : 0 ≤ᵐ[P] fun ω => Real.exp (Z ω) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hem : AEStronglyMeasurable (fun ω => Real.exp (Z ω)) P := Real.continuous_exp.comp_aestronglyMeasurable hZm
  have hei : Integrable (fun ω => Real.exp (Z ω)) P := ⟨hem, (hasFiniteIntegral_iff_ofReal h0).2 (hZ.trans_lt ENNReal.ofReal_lt_top)⟩
  have heK : ∫ ω, Real.exp (Z ω) ∂P ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae h0 hem]
    exact ENNReal.toReal_le_of_le_ofReal hK hZ
  have hZle (ω : Ω) : Z ω ≤ Real.exp (Z ω) := by linarith [Real.add_one_le_exp (Z ω)]
  have hZi : Integrable Z P := hei.mono' hZm (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hZ0 ω)]; exact hZle ω)
  have hZK : ∫ ω, Z ω ∂P ≤ K := (integral_mono hZi hei hZle).trans heK
  have up : ∀ᵐ ω ∂P, L ω ≤ L₀ * (1 - δ + δ * Real.exp (Z ω)) := by
    filter_upwards [hLpos, hLZ] with ω h1 h2
    have h3 : Real.log (L ω) ≤ Real.log L₀ + δ * Z ω := by linarith [(abs_le.1 h2).2]
    have h4 := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Z ω)) (sub_nonneg.2 hδ1) hδ (sub_add_cancel 1 δ)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h4
    calc L ω = Real.exp (Real.log (L ω)) := (Real.exp_log h1).symm
      _ ≤ Real.exp (Real.log L₀ + δ * Z ω) := Real.exp_le_exp.2 h3
      _ = L₀ * Real.exp (δ * Z ω) := by rw [Real.exp_add, Real.exp_log hL₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hL₀.le
  have low : ∀ᵐ ω ∂P, L₀ * (Real.exp (-(K * δ)) * (1 + K * δ - δ * Z ω)) ≤ L ω := by
    filter_upwards [hLpos, hLZ] with ω h1 h2
    have h3 : Real.log L₀ - δ * Z ω ≤ Real.log (L ω) := by linarith [(abs_le.1 h2).1]
    have h4 : Real.exp (-(K * δ)) * (1 + K * δ - δ * Z ω) ≤ Real.exp (-(δ * Z ω)) := by
      have h5 : Real.exp (-(δ * Z ω)) = Real.exp (-(K * δ)) * Real.exp (K * δ - δ * Z ω) := by rw [← Real.exp_add]; congr 1; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (K * δ - δ * Z ω)]) (Real.exp_pos _).le
    calc _ ≤ L₀ * Real.exp (-(δ * Z ω)) := mul_le_mul_of_nonneg_left h4 hL₀.le
      _ = Real.exp (Real.log L₀ - δ * Z ω) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hL₀]
      _ ≤ Real.exp (Real.log (L ω)) := Real.exp_le_exp.2 h3
      _ = L ω := Real.exp_log h1
  have up' : ∫ ω, L ω ∂P ≤ L₀ * Real.exp (K * δ) := by
    have hi : Integrable (fun ω => 1 - δ + δ * Real.exp (Z ω)) P := (integrable_const _).add (hei.const_mul δ)
    refine (integral_mono_ae hL (hi.const_mul L₀) up).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (hei.const_mul δ), integral_const, probReal_univ, one_smul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hL₀.le
    have h1 := mul_le_mul_of_nonneg_left heK hδ
    linarith [Real.add_one_le_exp (K * δ)]
  have low' : L₀ * Real.exp (-(K * δ)) ≤ ∫ ω, L ω ∂P := by
    have hi : Integrable (fun ω => 1 + K * δ - δ * Z ω) P := (integrable_const _).sub (hZi.const_mul δ)
    refine le_trans ?_ (integral_mono_ae ((hi.const_mul _).const_mul L₀) hL low)
    rw [integral_const_mul, integral_const_mul, integral_sub (integrable_const _) (hZi.const_mul δ), integral_const, probReal_univ, one_smul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos _).le ?_) hL₀.le
    have h1 := mul_le_mul_of_nonneg_left hZK hδ
    linarith
  have hpos : 0 < ∫ ω, L ω ∂P := (mul_pos hL₀ (Real.exp_pos _)).trans_le low'
  have l1 := Real.log_le_log hpos up'
  have l2 := Real.log_le_log (mul_pos hL₀ (Real.exp_pos _)) low'
  rw [Real.log_mul hL₀.ne' (Real.exp_pos _).ne', Real.log_exp] at l1 l2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ScalingMoments

open Phi44Eps.Proofs.ScalingMoments

/-- **Lemma 11.1, Removing the cutoff** (`l.scal.remove`, line 3772). -/
theorem removeCutoff : Phi44Eps.RemoveCutoff.Stmt := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_lintegral_exp_obs_le
  obtain ⟨C₂, R₀, ε₀, hC₂, hR₀, hε₀, H₂⟩ := exists_cutSusceptibility_le
  let B : ℝ → ℝ := fun a => 27 * max a 1 ^ 3 * a * C₂ + 1
  refine ⟨fun a => 2 * Real.exp (C₁ * B a ^ 2), R₀, one_pos.trans_le hR₀, fun Rstar hRs => ⟨min ε₀ (1 / 5), by positivity,
    fun ε h0 h1 g hg a f ha hf hfa hM R ℓ hR hℓ hr => ?_⟩⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (h1.trans_le (min_le_right _ _)).le⟩
  have hα := alphaExp_mem hε
  set lam := criticalMass ε g with hlam
  have hgb : IsFerroParam g (-lam) := (susceptibilityThresholdDivergence ε hε g hg).1
  have hR0 : 0 < R := one_pos.trans_le hR
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  set r := ℓ * R with hrdef
  have hr1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le hℓ hR
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrS : r ∈ chainLengths ⊤ := mem_chainLengths_top.2 hr0
  set S := testBox a R
  set t := unitSource ε R f
  set J := interactionKernel ε lam (cutKernel ε r) with hJdef
  have hJ : IsInteractionKernel J := LatticeChain.isInteractionKernel_cut hε lam hr0
  have hex₀ : FreeStateExists g (-lam) J 0 := (freeStateLimit g (-lam) J hgb hJ).1
  have hE : HasExpMoments (criticalLaw ε g) := (absQuadratic_le hε hgb le_rfl ∅ 0).1
  have hE₀ : HasExpMoments (freeState g (-lam) J 0) := Sources.hasExpMoments_freeState hex₀
  have hloc := GrowingSource.isLocal_exp_linearSum S t
  have hi : Integrable (fun φ => Real.exp (linearSum S t φ)) (criticalLaw ε g) := hloc.integrable hE
  have hi₀ : Integrable (fun φ => Real.exp (linearSum S t φ)) (freeState g (-lam) J 0) := hloc.integrable hE₀
  simp only [rescaledField_eq hfa hR]
  refine ⟨hi, hi₀, ?_⟩
  change |Real.log (∫ φ, Real.exp (linearSum S t φ) ∂criticalLaw ε g) - Real.log (∫ φ, Real.exp (linearSum S t φ) ∂freeState g (-lam) J 0)| ≤ _
  -- the chain of observations
  have hexT : CutLawTopExists ε g lam ⊤ 0 := (freeStateLimit g (-lam) _ hgb (LatticeChain.isInteractionKernel_free hε lam)).1
  obtain ⟨Ω, mΩ, P, φ, H, ch⟩ := observationChainExists.2 ε g lam ⊤ 0 hε.1 hε.2 hgb ⟨ENNReal.zero_lt_top, fun _ => rfl⟩ hexT
  have hP := ch.isProbabilityMeasure
  have hmH : Measurable (H r) := ch.measurable_obs r hrS
  obtain ⟨hcond, hae⟩ := latticeObservationChain ε g lam hε.1 hε.2 hgb le_rfl Ω P φ H ch r hr0
  have hlaw : P.map φ = criticalLaw ε g := by rw [ch.field_law, cutLawTop_top, criticalLaw]
  -- the mean is the mean of the conditional means
  let L : Ω → ℝ := fun ω => ∫ ψ, Real.exp (linearSum S t ψ) ∂freeState g (-lam) J (H r ω)
  have hFm : Measurable fun ψ : Field => Real.exp (linearSum S t ψ) := hloc.continuous.measurable
  have hFi : Integrable (fun ω => Real.exp (linearSum S t (φ ω))) P := by
    rw [← hlaw] at hi
    exact hi.comp_measurable ch.measurable_field
  have hLc : P[fun ω => Real.exp (linearSum S t (φ ω)) | obsSigma H (coarseLengths r ⊤)] =ᵐ[P] L := hcond.field _ hFm hFi
  have hLi : Integrable L P := integrable_condExp.congr hLc
  have hsig : obsSigma H (coarseLengths r ⊤) ≤ mΩ := by
    refine Measurable.comap_le (Measurable.of_eval fun u => ?_)
    exact ch.measurable_obs u (mem_chainLengths_top.2 (hr0.trans_le u.2.1))
  have hLint : ∫ φ, Real.exp (linearSum S t φ) ∂criticalLaw ε g = ∫ ω, L ω ∂P := by
    rw [← integral_congr_ae hLc, integral_condExp hsig, ← hlaw, integral_map ch.measurable_field.aemeasurable hFm.aestronglyMeasurable]
  -- the weights
  have hG0 (x z : Site) : 0 ≤ pairMoment (freeState g (-lam) J 0) x z := Sources.pairMoment_freeState_nonneg hgb hJ x z
  have hGe (x z : Site) : pairMoment (freeState g (-lam) J 0) x z = twoPoint (freeState g (-lam) J 0) (z - x) := Sources.pairMoment_freeState_eq hgb hJ x z
  have hT0 (x : Site) : 0 ≤ twoPoint (freeState g (-lam) J 0) x := hG0 0 x
  have hρ : 0 ≤ C₂ * r ^ alphaExp ε := by positivity
  have hχ : ∑' x, ENNReal.ofReal (twoPoint (freeState g (-lam) J 0) x) ≤ ENNReal.ofReal (C₂ * r ^ alphaExp ε) :=
    H₂ ε h0 (h1.trans_le (min_le_left _ _)) g hg r (hRs.trans hr)
  have hTs : Summable (twoPoint (freeState g (-lam) J 0)) :=
    (ENNReal.summable_toReal (hχ.trans_lt ENNReal.ofReal_lt_top).ne).congr fun x => ENNReal.toReal_ofReal (hT0 x)
  have hTC : ∑' x, twoPoint (freeState g (-lam) J 0) x ≤ C₂ * r ^ alphaExp ε := by
    rwa [← ENNReal.ofReal_tsum_of_nonneg hT0 hTs, ENNReal.ofReal_le_ofReal_iff hρ] at hχ
  have hGs (z : Site) : HasSum (fun x => pairMoment (freeState g (-lam) J 0) x z) (∑' x, twoPoint (freeState g (-lam) J 0) x) := by
    simp only [hGe]
    exact (Equiv.subLeft z).hasSum_iff.2 hTs.hasSum
  set δ := ℓ ^ (-((3 - alphaExp ε) / 2)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓ (by linarith)
  let v : Site → ℝ := fun x => δ⁻¹ * ∑ z ∈ S, |t z| * pairMoment (freeState g (-lam) J 0) x z
  have hv (x : Site) : 0 ≤ v x := mul_nonneg (inv_pos.2 hδ).le (sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hG0 x z))
  have hvs : HasSum v (δ⁻¹ * ∑ z ∈ S, |t z| * ∑' x, twoPoint (freeState g (-lam) J 0) x) := (hasSum_sum fun z _ => (hGs z).mul_left |t z|).mul_left δ⁻¹
  have hB1 : 1 ≤ B a := by
    have : 0 ≤ 27 * max a 1 ^ 3 * a * C₂ := by positivity
    simp only [B]
    linarith
  set V := B a * r ^ ((3 + alphaExp ε) / 2) with hVdef
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le hB1 (Real.one_le_rpow hr1 (by linarith))
  have hvV : ∑' x, v x ≤ V := by
    have e1 : R ^ ((3 - alphaExp ε) / 2) = δ * r ^ ((3 - alphaExp ε) / 2) := by
      rw [hrdef, Real.mul_rpow hℓ0.le hR0.le, hδdef, ← mul_assoc, ← Real.rpow_add hℓ0, neg_add_cancel, Real.rpow_zero, one_mul]
    have e2 : r ^ ((3 - alphaExp ε) / 2) * r ^ alphaExp ε = r ^ ((3 + alphaExp ε) / 2) := by rw [← Real.rpow_add hr0]; congr 1; ring
    rw [hvs.tsum_eq, ← sum_mul]
    calc δ⁻¹ * ((∑ z ∈ S, |t z|) * ∑' x, twoPoint (freeState g (-lam) J 0) x)
        ≤ δ⁻¹ * ((27 * max a 1 ^ 3 * a * R ^ ((3 - alphaExp ε) / 2)) * (C₂ * r ^ alphaExp ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hδ).le
          exact mul_le_mul (sum_abs_unitSource_le hM hR) hTC (tsum_nonneg hT0) (by positivity)
      _ = (δ⁻¹ * δ) * (27 * max a 1 ^ 3 * a * C₂) * (r ^ ((3 - alphaExp ε) / 2) * r ^ alphaExp ε) := by rw [e1]; ring
      _ = 27 * max a 1 ^ 3 * a * C₂ * r ^ ((3 + alphaExp ε) / 2) := by rw [inv_mul_cancel₀ hδ.ne', one_mul, e2]
      _ ≤ V := mul_le_mul_of_nonneg_right (by simp only [B]; linarith) (by positivity)
  -- the exponential moments of the observation
  set K := 2 * Real.exp (C₁ * B a ^ 2) with hKdef
  have hK1 : 1 ≤ K := by
    have := Real.one_le_exp (by positivity : 0 ≤ C₁ * B a ^ 2)
    linarith
  have hVe : V ^ 2 * r ^ (-3 - alphaExp ε) = B a ^ 2 := by
    have e : (r ^ ((3 + alphaExp ε) / 2)) ^ 2 * r ^ (-3 - alphaExp ε) = 1 := by
      rw [← Real.rpow_natCast (r ^ ((3 + alphaExp ε) / 2)) 2, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0, ← Real.rpow_zero r]
      congr 1
      push_cast
      ring
    rw [hVdef, mul_pow, mul_assoc, e, mul_one]
  have hEV (x : Site) : ∫⁻ ω, ENNReal.ofReal (Real.exp (V * |H r ω x|)) ∂P ≤ ENNReal.ofReal K := by
    have hmx : Measurable fun ω => H r ω x := (measurable_pi_apply x).comp hmH
    have h2 (ω : Ω) : Real.exp (V * |H r ω x|) ≤ Real.exp (V * H r ω x) + Real.exp (-V * H r ω x) := by
      rcases abs_cases (H r ω x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have h3 := H₁ ε hε g lam hgb le_rfl Ω P φ H ch V x r hr1
    have h4 := H₁ ε hε g lam hgb le_rfl Ω P φ H ch (-V) x r hr1
    rw [neg_sq] at h4
    rw [mul_assoc, hVe] at h3 h4
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (V * |H r ω x|)) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (V * H r ω x)) + ENNReal.ofReal (Real.exp (-V * H r ω x))) ∂P :=
          lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (h2 ω)).trans_eq (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = _ := lintegral_add_left (hmx.const_mul V).exp.ennreal_ofReal _
      _ ≤ ENNReal.ofReal (Real.exp (C₁ * B a ^ 2)) + ENNReal.ofReal (Real.exp (C₁ * B a ^ 2)) := add_le_add h3 h4
      _ = ENNReal.ofReal K := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, hKdef, two_mul]
  -- the sums converge
  have hms : Measurable fun ω (x : Site) => |H r ω x| := Measurable.of_eval fun x => continuous_abs.measurable.comp ((measurable_pi_apply x).comp hmH)
  have hsumG : ∀ᵐ ω ∂P, ∀ z, Summable fun x => pairMoment (freeState g (-lam) J 0) x z * |H r ω x| := by
    simp only [hGe]
    refine LatticeChain.ae_summable hT0 hTs hms (A := ENNReal.ofReal K) ENNReal.ofReal_ne_top fun y => (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans (hEV y)
    rw [abs_abs]
    have h2 : |H r ω y| ≤ V * |H r ω y| := le_mul_of_one_le_left (abs_nonneg _) hV1
    linarith [Real.add_one_le_exp (V * |H r ω y|)]
  let Z : Ω → ℝ := fun ω => ∑' x, v x * |H r ω x|
  have hZe : ∀ᵐ ω ∂P, HasSum (fun x => v x * |H r ω x|) (δ⁻¹ * ∑ z ∈ S, |t z| * ∑' x, pairMoment (freeState g (-lam) J 0) x z * |H r ω x|) := by
    filter_upwards [hsumG] with ω hω
    refine ((hasSum_sum fun z (_ : z ∈ S) => (hω z).hasSum.mul_left |t z|).mul_left δ⁻¹).congr_fun fun x => ?_
    simp only [v, mul_assoc, sum_mul]
  have hZ := lintegral_exp_weighted_le hmH hv hvs.summable (one_pos.trans_le hV1) hvV hK1 hEV (hZe.mono fun ω h => h.summable)
  have hZm : Measurable Z := Measurable.tsum fun x => (continuous_abs.measurable.comp ((measurable_pi_apply x).comp hmH)).const_mul (v x)
  -- the influence of the source
  have hexH : ∀ᵐ ω ∂P, FreeStateExists g (-lam) J (H r ω) := hae.mono fun ω h => h.1
  have hLZ : ∀ᵐ ω ∂P, |Real.log (L ω) - Real.log (∫ φ, Real.exp (linearSum S t φ) ∂freeState g (-lam) J 0)| ≤ δ * Z ω := by
    filter_upwards [hexH, hsumG, hZe] with ω h2 h3 h4
    have h5 := GrowingSource.abs_log_laplace_sub_le hgb hJ h2 hex₀ (fun z => by simpa using h3 z) S t
    simp only [Pi.zero_apply, sub_zero] at h5
    simp only [Z]
    rwa [h4.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  have hLpos : ∀ᵐ ω ∂P, 0 < L ω := hexH.mono fun ω h => by
    have := h.1
    exact integral_exp_pos (hloc.integrable (Sources.hasExpMoments_freeState h))
  have := hE₀.1
  rw [hLint]
  exact abs_log_integral_sub_le hLi hLpos (integral_exp_pos hi₀) hδ.le hδ1 hZm.aestronglyMeasurable (fun ω => tsum_nonneg fun x => mul_nonneg (hv x) (abs_nonneg _)) hZ
    (zero_le_one.trans hK1) hLZ

end Phi44Eps.Proofs
