module

public import Phi44.Statements.S8b.OddObservables
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.S7b.Ord5.Setup
import Phi44.Proofs.S7b.Cumul.Rates
import Phi44.Proofs.S8b.OddStep.Taylor
import Phi44.Proofs.S8b.OddStep.Symmetry
import Phi44.Proofs.S8b.OddStep.Factors
import Phi44.Proofs.S8b.OddStep.Growth
import Phi44.Proofs.S8b.OddStep.Transfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lemma 8.21, the improvement of an odd observable under one step (paper lines 2527–2554). -/

open Filter MeasureTheory Finset
open scoped ContDiff Topology Matrix

namespace Phi44.Proofs

open OddStep

private theorem oddStep_even_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hd : Differentiable ℝ F) (he : ∀ x, F (-x) = F x) : fderiv ℝ F 0 = 0 := by
  ext v
  have ha := (hd (-0)).hasFDerivAt.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
  have hf : F ∘ (Neg.neg : E → E) = F := funext he
  rw [hf] at ha
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) (ha.unique (hd 0).hasFDerivAt)
  simp only [neg_zero, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hv
  simp only [zero_apply]
  linarith only [hv]

private theorem oddStep_power_small {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ (-ζ / 2) ≤ 1 / 200 := by
  have h := (tendsto_rpow_neg_atTop (show 0 < ζ / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 200 by norm_num))] with b hb
  simpa only [Function.comp_apply, neg_div] using hb.le

private theorem oddStep_spatial_scale {b N : ℕ} [NeZero b] [NeZero N] (K : ℝ) :
    K * (((b * N : ℕ) : ℝ) ^ 2)⁻¹ = K * ((b : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
  rw [Nat.cast_mul, mul_pow, mul_inv, mul_assoc]

/-- Lemma 8.21 from interpolation, cumulant estimates and the Gaussian contractions. -/
public theorem oddObservableStep_of (h1 : Phi44.InterpolatedStep.Stmt)
    (h2 : Phi44.PerturbationCumulants.Stmt) (h3 : Phi44.CumulantBounds.AbsoluteBase.Stmt)
    (h4 : Phi44.JointCumulant.DerivCoarse.Stmt) (h5 : Phi44.JContraction.partI.Stmt)
    (h6 : Phi44.JContraction.anyRate.Stmt) (_h7 : Phi44.GaussianReference.Stmt)
    (h8 : Phi44.TunedMass.Stmt) (h9 : Phi44.FlowDomain.Stmt) (_h10 : Phi44.ObservationPosterior.Stmt) :
    Phi44.OddObservableStep.Stmt := by
  classical
  obtain ⟨c, hc, hco⟩ := mixtureCoercivity
  unfold InterpolatedStep.Stmt at h1
  unfold PerturbationCumulants.Stmt at h2
  unfold CumulantBounds.AbsoluteBase.Stmt at h3
  unfold JContraction.partI.Stmt at h5
  unfold JContraction.anyRate.Stmt at h6
  unfold TunedMass.Stmt at h8
  unfold OddObservableStep.Stmt
  obtain ⟨c₀, ⟨hAbs, hCo⟩, hc₀⟩ :=
    ((h3.and hco).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨ϱ, hI, hP, hAbs, hCo, hTune⟩ := (h1.and (h2.and (hAbs.and (hCo.and h8)))).exists
  obtain ⟨κ, hI, hP, hAbs, hCo, hTune⟩ := (hI.and (hP.and (hAbs.and (hCo.and hTune)))).exists
  obtain ⟨δ, hI, hP, hAbs, hCo, hTune⟩ := (hI.and (hP.and (hAbs.and (hCo.and hTune)))).exists
  obtain ⟨Λ, hI, hP, hAbs, hCo, hTune⟩ := (hI.and (hP.and (hAbs.and (hCo.and hTune)))).exists
  obtain ⟨ζ, ⟨hAbs, hCo⟩, hζ⟩ := ((hAbs.and hCo).and
    (show ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ from self_mem_nhdsWithin)).exists
  clear h1 h2 h3 h8 hco
  have hρcut : 0 < min 1 (c₀ / 800) := lt_min zero_lt_one (div_pos hc₀.1 (by norm_num))
  filter_upwards [hI, hP, hAbs, hCo, hTune, h5, h6, Ioo_mem_nhdsGT hρcut] with
    ρ hI hP hAbs hCo hTune hCan hAny hρ
  have hρ1 : ρ ≤ 1 := hρ.2.le.trans (min_le_left _ _)
  have hρc : ρ ≤ c₀ / 800 := hρ.2.le.trans (min_le_right _ _)
  obtain ⟨J, hJ, hCan⟩ := hCan (ρ / 2) ⟨half_pos hρ.1, by linarith only [hρ.1]⟩
  refine ⟨2 * J 3, mul_pos (by norm_num) (hJ 3), ?_⟩
  filter_upwards [hI, hP, hAbs, hCo, hTune, hCan, hAny, oddStep_power_small hζ,
    eventually_ge_atTop (163840 : ℕ)] with b hI hP hAbs hCo hTune hCan hAny hpow hb
  intro _ hodd
  have hb₃ : 3 ≤ b := by omega
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hbbig : (163840 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨e, ⟨hAbs, hCo⟩, he⟩ := ((hAbs.and hCo).and
    (show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin)).exists
  filter_upwards [hI hodd, hP hodd, hTune hodd, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with
    θ hI hP hTune hθ
  have hθ' : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hθ.1, hθ.2.le⟩
  obtain ⟨Λ', hI, hP, hTune⟩ := (hI.and (hP.and hTune)).exists
  obtain ⟨ς, hI, hP, hTune⟩ := (hI.and (hP.and hTune)).exists
  intro Q _ hQ
  obtain ⟨K, hTune, hK⟩ := ((hTune Q hQ).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨_, _, L, hL, hTune⟩ := hTune
  obtain ⟨_, _, hP⟩ := hP Q hQ
  obtain ⟨U, hU, hP⟩ := hP 1 le_rfl
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune, eventually_gt_atTop (0 : ℝ)] with K' hTune hK'
  have hgsmall := Ioc_mem_nhdsGT (show 0 < (e / K) ^ 2 / 2 by positivity)
  obtain ⟨g₀, hg₀, hAll⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp
    (hTune.and ((hI Q hQ K hK 1 le_rfl (L * K') (mul_pos hL hK')).and
      ((hP K hK (L * K') (mul_pos hL hK')).and hgsmall)))
  refine ⟨g₀, hg₀, ?_⟩
  intro r hr a ha
  obtain ⟨D, hD, hAny⟩ := hAny hodd r hr a ha
  have hr' : r / 4 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith only [hr.1], by linarith only [hr.2, hρ1]⟩
  obtain ⟨S, hS, hAbs⟩ := hAbs 5 3 (by decide) (by decide) (a + 2) (by linarith only [ha]) (r / 4) hr'
  let T := 2 * coerciveExpMass (r / 2) * (1 + 2 * coerciveExpMass (r / 2 / 2))
  have hT : 0 < T := by
    have := coerciveExpMass_pos (show 0 < r / 2 by linarith only [hr.1])
    have := coerciveExpMass_pos (show 0 < r / 2 / 2 by linarith only [hr.1])
    dsimp [T]
    positivity
  let B := S * T * U
  have hB : 0 < B := by dsimp [B]; positivity
  let R := min (2 * r) (ρ / 2)
  let A := max (a / 2) 1
  have hrate : R ≤ cumulantRateAt c₀ 5 3 b (r / 4) := by
    have h₁ : ρ / 2 ≤ c₀ / 80 := by linarith only [hρc, hc₀.1]
    have h₂ : 2 * r ≤ (b : ℝ) * (r / 4) / 20480 := by
      calc
        _ = (163840 : ℝ) * (r / 4) / 20480 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbbig (div_nonneg hr.1.le (by norm_num))) (by norm_num)
    exact le_min ((min_le_right _ _).trans (by norm_num [cumulantRate] at h₁ ⊢; exact h₁))
      ((min_le_left _ _).trans (by norm_num at h₂ ⊢; exact h₂))
  have hgrow : cumulantGrowth ζ 5 b (a + 2) ≤ A := by
    have h : 25 * (a + 2 + 1) * (b : ℝ) ^ (-ζ / 2) ≤ a / 2 :=
      (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 25 * (a + 2 + 1) by linarith only [ha])).trans
        (by linarith only [ha])
    norm_num [cumulantGrowth]
    exact ⟨le_max_right _ _, h.trans (le_max_left _ _)⟩
  let C := 2 * (D + B * (1 + (e / K) ^ 2)) + 2 * B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hg M stop mass hmass m hm j KF F hF hlinear
  obtain ⟨hTune, hI, hP, hg⟩ := hAll hg
  have hmM : m + 1 ≤ M := (Nat.succ_le_of_lt hm).trans stop.n_le
  let N := levelSide Q b M (m + 1)
  have hN : Even N := hQ.2.2.1.mul_right _
  let H := stepEnergy b Q M mass g m
  let t := stop.sched m
  let cst : AdmConstants := ⟨ϱ, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩
  obtain ⟨α, β, hα, hβ, huniq, hwin⟩ := (hTune M stop).2 mass hmass
  obtain ⟨nu, rr, gm, hcoords⟩ := huniq.exists_isFlowCoords
  have hmass' : mass ∈ Set.Ioo α β := ⟨hα, hβ⟩
  let v := nu m mass
  let w := rr m mass
  let u := gm m mass
  have hw : InWindow b m (b * N) cst t K (L * K') g 0 H v w u := by
    have hf := (hwin nu rr gm hcoords).1 m hm.le |>.2.2.2 mass hmass'
    rw [show H = stepEnergy b Q M mass g m from rfl, stepEnergy_eq b Q M mass g m hmM]
    exact (transportEnergy_iff (levelSide_succ Q b M m hmM)
      (fun N E => ∀ [NeZero N], InWindow b m N cst t K (L * K') g 0 E v w u) _).mp hf
  have hu := hw.2.2.2.2.1
  have hu₂ := hw.2.2.2.2.2.1
  have hv := hw.2.2.1.2.1
  have hH := hw.2.1.2.1
  have hεsmall : K * Real.sqrt u ≤ e := by
    have hs : Real.sqrt u ≤ e / K := (Real.sqrt_le_iff).mpr ⟨by positivity, by linarith only [hg.2, hu₂]⟩
    simpa only [mul_comm] using (le_div_iff₀ hK).mp hs
  have huBd : u ≤ (e / K) ^ 2 := by linarith only [hg.2, hu₂]
  have ht : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
    refine ⟨stop.sched_pos m, ?_⟩
    have hnext : stop.sched (m + 1) ≤ θ := by
      rw [Stop.sched]
      have hp : (b : ℝ) ^ (2 * (((m + 1 : ℕ) : ℤ) - stop.n)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by omega)
      exact (mul_le_of_le_one_right stop.θ'_pos.le hp).trans stop.upper
    rw [stop.sched_succ (NeZero.ne b)] at hnext
    rw [← one_div, le_div_iff₀ (show 0 < (b : ℝ) ^ 2 by positivity)]
    rw [mul_comm]
    exact hnext.trans (hθ'.2.trans (by norm_num))
  have htN : 1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 := hw.2.2.1.1.2.1
  have hInterp := hI M stop m hm H v w u 0 le_rfl (by positivity) hw
  have hPert := (hP M stop m hm H v w u 0 le_rfl (by positivity) hw).2
  let V := stepV b m (b * N) v t H
  let W := interpEnergy b m (b * N) v t H
  let μ (s : ℝ) (p : TorusField N) := conditionalLaw b (W s) p
  let I (f : TorusField (b * N) → ℝ) (p : TorusField N) := ∫ φ, f φ ∂μ 1 p
  let I₀ (f : TorusField (b * N) → ℝ) (p : TorusField N) := ∫ φ, f φ ∂μ 0 p
  have hMix (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) := cumulant_mixture_mono hεsmall (hInterp.2.1.2 s hs)
  have hCoW (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
    hCo θ hθ' Λ' ς hodd N hN m (W s) (hMix s hs)
  have hc' : 0 < c * ((b : ℝ) ^ 2)⁻¹ := by positivity
  have hHess (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (p : TorusField N) := (ordFive_coercive_potential (hCoW s hs).1.1 hc.le
    (ordFive_unweighted_coercivity hc₀.1.le hζ.le (hCoW s hs).2) p).2
  have hzero (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : fderiv ℝ (W s) 0 = 0 := by
    apply oddStep_even_deriv ((hCoW s hs).1.1.differentiable (by simp))
    intro φ
    simp only [W, interpEnergy, stepV, refQuad, hH.2.1, Matrix.mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg]
  have hVsm : ContDiff ℝ ∞ V := by
    have hEq : V = W 1 - W 0 := by
      funext φ
      simp only [V, W, interpEnergy, Pi.sub_apply, zero_mul, one_mul, add_zero, add_sub_cancel_left]
    rw [hEq]
    exact (hCoW 1 (by simp)).1.1.sub (hCoW 0 (by simp)).1.1
  have hVu : ∀ k ∈ ({1, 2} : Finset ℕ), DerivBound ρ k V (U * u) :=
    fun k hk => (hPert k hk).2.2.2.2
  have hVexp := exp_growth_from_entry (A := U * u) (a := 1) hρ.1.le
    (mul_nonneg hU.le hu.le) zero_le_one (hVsm.differentiable (by simp))
    (fun φ xs => by simpa only [one_smul] using hVu 1 (by simp) φ xs)
  let ε := KF * (((b * N : ℕ) : ℝ) ^ 2)⁻¹
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF.2.2.2 0 (fun _ => 0)))
    (envelope_pos r (fun _ : Fin 3 => (0 : TorusSite (b * N))) (a • (0 : TorusField (b * N))))
  obtain ⟨hF₁, hF₂⟩ := oddStep_lower_entries hr.1 ha hε hF.1 hF.2.1 hlinear hF.2.2.2
  let isComponent := ({Complex.reCLM, Complex.imCLM} : Set (ℂ →L[ℝ] ℝ))
  have hLnorm L (hL : L ∈ isComponent) (z : ℂ) : |L z| ≤ ‖z‖ := by
    change L = Complex.reCLM ∨ L ∈ ({Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)) at hL
    rcases hL with rfl | rfl
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have parts L (hL : L ∈ isComponent) :
      let f := L ∘ F
      (∀ p : TorusField N, Integrable f (conditionalLaw b H p)) ∧ ContDiff ℝ ∞ (I f) ∧
      (∀ p (ys : Fin 3 → TorusSite N),
        |derivEntry 3 (I f) p ys| ≤ (D * ε + B * u * ε) * envGrowth R 1 ys (A • p)) ∧
      (r = ρ / 2 → a = 1 → ∀ p (ys : Fin 3 → TorusSite N),
        |derivEntry 3 (I f) p ys| ≤ (J 3 * b * ε + B * u * ε) * envGrowth (ρ / 2) 1 ys p) := by
    intro f
    have hfs : ContDiff ℝ ∞ f := L.contDiff.comp hF.1
    have hf₁ (φ : TorusField (b * N)) (xs : Fin 1 → TorusSite (b * N)) := (hLnorm L hL _).trans (hF₁ φ xs)
    have hf₂ (φ : TorusField (b * N)) (xs : Fin 2 → TorusSite (b * N)) := (hLnorm L hL _).trans (hF₂ φ xs)
    have hf₃ (φ : TorusField (b * N)) (xs : Fin 3 → TorusSite (b * N)) := (hLnorm L hL _).trans (hF.2.2.2 φ xs)
    simp only [← component_entry hF.1] at hf₁ hf₂ hf₃
    have hexp : HasExpGrowth f :=
      exp_growth_from_entry (by linarith only [hr.1] : 0 ≤ r / 4) (by positivity) (by linarith only [ha])
        (hfs.differentiable (by simp)) hf₁
    have hexp3 : HasExpGrowthDerivsThrough 3 f := by
      refine exp_growth_through_three hr'.1.le (show 0 ≤ a + 2 by linarith only [ha])
        (show 0 ≤ (1 + T) * ε by positivity) hfs fun k hk hk' φ xs => ?_
      have hcT : T * ε ≤ (1 + T) * ε :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hε
      interval_cases k
      · exact (hf₁ φ xs).trans (mul_le_mul_of_nonneg_right hcT (envelope_pos _ _ _).le)
      · exact (hf₂ φ xs).trans (mul_le_mul_of_nonneg_right hcT (envelope_pos _ _ _).le)
      · refine (hf₃ φ xs).trans (mul_le_mul ?_ ?_ (envelope_pos _ _ _).le (by positivity))
        · calc
            ε = 1 * ε := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT.le) hε
        · exact ((envGrowth_antitone_rate (show r / 4 ≤ r by linarith only [hr.1])
            (w := 1) (fun _ => zero_le_one) xs _).trans
            (envelope_growth (show 0 ≤ a by linarith only [ha]) (by linarith only [ha]) _ xs φ))
    obtain ⟨hfInt, hfSmooth⟩ := conditional_real_smooth h4 hc' (hCoW 1 (by simp)).1 (hHess 1 (by simp)) hexp
    have hI₀ := hInterp.2.2.2 3 f hexp3
    have hI₁ := hInterp.2.2.1.2.2 f
      (⟨hfs.of_le (by simp), fun k hk => hexp3.2 k (hk.trans (by decide))⟩)
    let cov (s : ℝ) (p : TorusField N) := jointCumulant (μ s p) ![f, V]
    let err := I₀ f - I f
    have herr : ∀ p, err p = ∫ s in (0 : ℝ)..1, cov s p := fun p => by
      change I₀ f p - I f p = _
      rw [show I f p = I₀ f p - ∫ s in (0 : ℝ)..1, cov s p from (hI₁ p).2.2.1]
      ring
    let size : Fin 2 → ℝ := ![T * ε, U * u]
    have hregular i : Differentiable ℝ (![f, V] i) ∧ Differentiable ℝ (fderiv ℝ (![f, V] i)) := by
      fin_cases i
      · exact ⟨hfs.differentiable (by simp), (hfs.fderiv_right (m := 1) (by simp)).differentiable (by simp)⟩
      · exact ⟨hVsm.differentiable (by simp), (hVsm.fderiv_right (m := 1) (by simp)).differentiable (by simp)⟩
    have hlower k (hk : k = 1 ∨ k = 2) i φ (xs : Fin k → TorusSite (b * N)) :
        |derivEntry k (![f, V] i) φ xs| ≤ size i * envGrowth (r / 4) 1 xs ((a + 2) • φ) := by
      fin_cases i
      · rcases hk with rfl | rfl
        · exact hf₁ φ xs
        · exact hf₂ φ xs
      · refine (hVu k (by rcases hk with rfl | rfl <;> simp) φ xs).trans
          (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hU.le hu.le))
        exact (envGrowth_antitone_rate (show r / 4 ≤ ρ by linarith only [hr.2, hρ.1])
          (w := 1) (fun _ => zero_le_one) xs φ).trans
          (by simpa only [one_smul] using (envelope_growth (N := b * N)
            (show (0 : ℝ) ≤ 1 by norm_num) (show 1 ≤ a + 2 by linarith only [ha]) (r / 4) xs φ))
    obtain ⟨n, e', fac, hfac, hcontract⟩ := local_family (k := 3)
      (show 1 ≤ a + 2 by linarith only [ha]) ![f, V] size hregular
      (hlower 1 (Or.inl rfl)) (hlower 2 (Or.inr rfl))
    have hCovDiff (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) := h4 b N (W s) _ hc' (hCoW s hs).1 (hHess s hs) 2 (by decide) ![f, V]
      (by intro i; fin_cases i; exacts [hexp, hVexp])
    have hCov (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (p : TorusField N) (ys : Fin 3 → TorusSite N) : |derivEntry 3 (cov s) p ys| ≤ B * u * ε * envGrowth R 1 ys (A • p) := by
      have hh := (hAbs θ hθ' Λ' ς hodd N hN m (W s) (hMix s hs) (hzero s hs)
        n e' (Fin.append size (fun _ : Fin 3 => 1)) fac (fun _ => (blockAvg b N)ᵀ)
        hfac (fun _ x y => ordFive_block_bound hb₃ hc₀.2.le x y) p ys).2.2
      have hprod : (∏ i : Fin (2 + 3), Fin.append size (fun _ : Fin 3 => (1 : ℝ)) i) =
          (T * ε) * (U * u) := by
        rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right, prod_const_one, mul_one, Fin.prod_univ_two]
        rfl
      rw [hcontract, hprod] at hh
      rw [(hCovDiff s hs).2.2 3 p ys |>.2]
      refine hh.trans (mul_le_mul ?_ ?_ (envelope_pos _ _ _).le (by positivity))
      · change S * ((T * ε) * (U * u)) ≤ B * u * ε
        dsimp [B]
        ring_nf
        exact le_rfl
      · exact (envGrowth_antitone_rate hrate (w := 1) (fun _ => zero_le_one) _ _).trans
          (envelope_growth (le_trans zero_le_one (le_max_left _ _)) hgrow _ _ _)
    have hErr := covariance_integral_bound (fun s hs => (hCovDiff s hs).2.1)
      (hI₀.2.1.sub hfSmooth) (fun p => (hI₁ p).2.1) herr hCov
    have hTriangle (p : TorusField N) (ys : Fin 3 → TorusSite N) :
        |derivEntry 3 (I f) p ys| ≤ |derivEntry 3 (I₀ f) p ys| + |derivEntry 3 err p ys| := by
      have hd : derivEntry 3 err p ys = derivEntry 3 (I₀ f) p ys - derivEntry 3 (I f) p ys := by
        unfold derivEntry err
        rw [iteratedFDeriv_sub_apply (hI₀.2.1.of_le (by simp)).contDiffAt
          (hfSmooth.of_le (by simp)).contDiffAt, sub_apply]
      rw [hd, ← abs_neg (_ - _), neg_sub]
      simpa only [add_sub_cancel] using abs_add_le (derivEntry 3 (I₀ f) p ys)
        (derivEntry 3 (I f) p ys - derivEntry 3 (I₀ f) p ys)
    have hjets (xs : Fin 3 → TorusSite (b * N)) : Measurable fun φ => derivEntry 3 f φ xs :=
      ((hfs.continuous_iteratedFDeriv (by simp)).eval continuous_const).measurable
    have hGaussian p ys : derivEntry 3 (I₀ f) p ys =
        ∫ φ, contractJ b m N v t (derivEntry 3 f φ) ys ∂conditionalLaw b (refQuad b m (b * N) v t) p := by
      have hh := (hI₀.2.2.2 ys).1 p |>.2
      simpa only [I₀, μ, W, N, t, law_interp_zero] using hh
    refine ⟨fun p => by simpa only [μ, W, law_interp_one] using hfInt p, hfSmooth, ?_, ?_⟩
    · intro p ys
      have hh := (hAny N hN m v hv t ht htN ε hε (derivEntry 3 f) hjets hf₃ p).2 ys |>.2
      rw [← hGaussian] at hh
      exact (hTriangle p ys).trans (by rw [add_mul]; exact add_le_add hh (hErr p ys))
    · intro hrEq haEq p ys
      have hinput φ xs : |derivEntry 3 f φ xs| ≤ ε * envGrowth (ρ / 2) 1 xs φ := by
        simpa only [hrEq, haEq, one_smul] using hf₃ φ xs
      have hh := ((hCan hodd N hN m v hv t ht htN).2.1 3 le_rfl ε hε).1
        (derivEntry 3 f) hjets hinput p ys |>.2
      rw [← hGaussian] at hh
      norm_num at hh
      have hE := hErr p ys
      simp only [R, A, hrEq, haEq, show (1 : ℝ) / 2 ≤ 1 by norm_num, max_eq_right, one_smul,
        min_eq_right (show ρ / 2 ≤ 2 * (ρ / 2) by linarith only [hρ.1])] at hE
      refine (hTriangle p ys).trans ?_
      rw [add_mul]
      exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left (envGrowth_antitone_rate
        (show ρ / 2 ≤ 2 * ρ by linarith only [hρ.1]) (w := 1) (fun _ => zero_le_one) _ _)
        (mul_nonneg (mul_nonneg (hJ 3).le hbR.le) hε))) hE
  obtain ⟨hInt, hsmooth, hsplit⟩ := complex_conditional_from_parts I
    (fun L hL => ⟨(parts L hL).1, (parts L hL).2.1⟩)
    (fun L _ p => by dsimp only [I, μ, W]; rw [law_interp_one]; rfl)
  have hRe : Complex.reCLM ∈ isComponent := by simp [isComponent]
  have hIm : Complex.imCLM ∈ isComponent := by simp [isComponent]
  obtain ⟨ho, htr⟩ := oddStep_symmetries hH j hF.2.1 hF.2.2.1
  have hDom := (h9 b Q M mass g hg.1).2.2.2 m hmM
  refine ⟨hDom, hInt, ⟨hsmooth, ho, htr, ?_⟩, ?_⟩
  · intro p ys
    refine (hsplit p ys).trans ((add_le_add ((parts _ hRe).2.2.1 p ys)
      ((parts _ hIm).2.2.1 p ys)).trans ?_)
    have hcoef : 2 * (D + B * u) * ((b : ℝ) ^ 2)⁻¹ ≤ C := by
      have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have hi : ((b : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
      have hsum : u ≤ 1 + (e / K) ^ 2 := huBd.trans (le_add_of_nonneg_left zero_le_one)
      have hmain := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl D) (mul_le_mul_of_nonneg_left hsum hB.le)) (by norm_num : (0 : ℝ) ≤ 2)
      exact (mul_le_of_le_one_right (by positivity) hi).trans (hmain.trans
        ((le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB.le)).trans
          (le_add_of_nonneg_right zero_le_one)))

    have hKF : 0 ≤ KF := nonneg_of_mul_nonneg_left hε
      (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) 2))
    dsimp [ε]
    rw [oddStep_spatial_scale]
    calc
      _ = (2 * (D + B * u) * ((b : ℝ) ^ 2)⁻¹) * KF * ((N : ℝ) ^ 2)⁻¹ *
          envGrowth R 1 ys (A • p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef hKF) (by positivity)) (envelope_pos _ _ _).le
  · intro hrEq haEq nu' rr' gm' hcoords'
    have hgm : gm' m mass = u := by
      have hea : (nu m mass, rr m mass, gm m mass) = (nu' m mass, rr' m mass, gm' m mass) :=
        (huniq m hm.le mass hmass').unique
          (hcoords m hm.le mass hmass') (hcoords' m hm.le mass (by simp))
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hea).symm
    refine ⟨hsmooth, ho, htr, fun p ys => ?_⟩
    rw [hgm, one_smul]
    refine (hsplit p ys).trans ((add_le_add ((parts _ hRe).2.2.2 hrEq haEq p ys)
      ((parts _ hIm).2.2.2 hrEq haEq p ys)).trans ?_)
    have hKF : 0 ≤ KF := nonneg_of_mul_nonneg_left hε
      (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) 2))
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hi : ((b : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
    have hcoef : 2 * B * ((b : ℝ) ^ 2)⁻¹ ≤ C :=
      (mul_le_of_le_one_right (by positivity) hi).trans (by dsimp [C]; linarith only [show 0 < D + B * (1 + (e / K) ^ 2) by positivity])
    dsimp [ε]
    rw [oddStep_spatial_scale]
    calc
      _ = (2 * J 3 / b + (2 * B * ((b : ℝ) ^ 2)⁻¹) * u) * KF *
          ((N : ℝ) ^ 2)⁻¹ * envGrowth (ρ / 2) 1 ys p := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right hcoef hu.le) _)
          hKF) (by positivity)) (envelope_pos _ _ _).le

end Phi44.Proofs
