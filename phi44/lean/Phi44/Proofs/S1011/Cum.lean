module

public import Phi44.Statements.S1011.TwoTori
public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.Foundations.S1011.GaussianChain
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S1011.Cum.TunedWindow
import Phi44.Proofs.S1011.Cum.TunedChains
import Phi44.Proofs.S1011.Cum.EarlyLevels
import Phi44.Proofs.S1011.Cum.H3OnWindow
import Phi44.Proofs.S1011.Cum.MatchedReference
import Phi44.Proofs.S1011.Cum.ScheduledMoments
import Phi44.Proofs.S1011.Cum.ScheduledForcing
import Phi44.Proofs.S1011.Cum.ScheduledRecursion
import Phi44.Proofs.S1011.Cum.LinkEstimates
import Phi44.Proofs.S1011.Cum.LinkScale
import Phi44.Proofs.S1011.Cum.WindowReadout
import Phi44.Proofs.S1011.Cum.RoughComparison
import Phi44.Proofs.S1011.Chains.Iteration
import Phi44.Proofs.S7b.Shift.LinkPrep
import Phi44.Proofs.S12.Metric.TunedNativeData
import Phi44.Proofs.S12.Metric.TunedMoments
import Phi44.Proofs.S8a.StepA.Bounds

/-!
# Cumulants at two consecutive levels

Lemma 11.7, paper lines 3677–3755. The two terminal-stop flows
are compared on the common levels from m to 2m. The fourth Wick
recursion is evaluated at its diagonal and read in the two native laws.
-/

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal Topology ContDiff

namespace Phi44.Proofs

open Cum

/-- Lemma 11.7, conditional on its stated inputs. -/
public theorem consecutiveCumulants_of (h1 : TwoToriSameLevels.Stmt) (h2 : QuarticDifference.Stmt) (_h3 : TunedEnergies.partProfile.Stmt)
    (h4 : TunedEnergies.partHdiff.Stmt) (h5 : TwoChains.Stmt) (h6 : GaussianChainComparison.Stmt)
    (h7 : WickMoments.Stmt) (_h8 : GaussianChainIsChain.Stmt) (h9 : EnergyExpansion.Stmt)
    (h10 : ConsecutiveLevels.Stmt) (h11 : GaussianReference.Stmt) (h12 : ReferenceTotals.partRef.Stmt)
    (h13 : ReferenceChain.Stmt) (h14 : ReferenceChain.compose.Stmt) (h15 : TunedMass.Stmt)
    (h16 : FlowExports.Stmt) (h17 : MixtureCoercivity.Stmt) (_h18 : JointCumulant.DerivParameter.Stmt)
    (h19 : ObservationPosterior.Stmt) (h20 : GibbsLaw.quadratic.Stmt) (_h21 : FlowDomain.Stmt) :
    ConsecutiveCumulants.Stmt := by
  unfold ConsecutiveCumulants.Stmt
  let h9 := matched_window_derivBounds h9 h11 h10 h12
  let hMom := metric_tuned_site_moments h16
  obtain ⟨a, ha, h17⟩ := h17
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  have hsmall : ∀ᶠ z : ℝ in 𝓝[>] 0, z ≤ 1 / 2 :=
    (show ∀ᶠ z : ℝ in 𝓝[>] 0, z < 1 / 2 from
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))).mono fun _ hz => hz.le
  unfold TwoToriSameLevels.Stmt at h1
  unfold QuarticDifference.Stmt at h2
  unfold TunedEnergies.partHdiff.Stmt at h4
  unfold TwoChains.Stmt at h5
  unfold TunedMass.Stmt at h15
  have h6' := h6
  have h7' := h7
  unfold GaussianChainComparison.Stmt at h6'
  unfold WickMoments.Stmt at h7'
  obtain ⟨c₀, hc₀, h5, h17⟩ := (hp.and (h5.and h17)).exists
  obtain ⟨r, h5, h15, h17⟩ := (h5.and (h15.and h17)).exists
  obtain ⟨κ, h5, h15, h17⟩ := (h5.and (h15.and h17)).exists
  obtain ⟨δ, h5, h15, h17⟩ := (h5.and (h15.and h17)).exists
  obtain ⟨Λ, h5, h15, h17⟩ := (h5.and (h15.and h17)).exists
  obtain ⟨ζ, hζ, h5, h17⟩ := (hp.and (h5.and h17)).exists
  obtain ⟨ρ, hρ, h1, h2, h4, h5, h9, h15, h17⟩ :=
    (hp.and (h1.and (h2.and (h4.and (h5.and (h9.and (h15.and h17))))))).exists
  unfold TunedSetup.Eventually at h1 h2 h4 h6' h7' hMom ⊢
  filter_upwards [h1, h2, h4, h6', h7', hMom] with kap h1 h2 h4 h6 h7 hMom
  filter_upwards [h1, h2, h4, h5, h6, h7, h15, h17, hMom, eventually_ge_atTop (3 : ℕ)] with
    b h1 h2 h4 h5 h6 h7 h15 h17 hMom hb
  intro bpos ho
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨ε, hε, hε₁, h5, h17⟩ := (hp.and (hsmall.and (h5.and h17))).exists
  have hθF : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioc 0 (1 / 2) :=
    (hp.and hsmall).mono fun _ h => h
  filter_upwards [h1 bpos ho, h2 bpos ho, h4 bpos ho, h6 bpos ho, h7 bpos ho,
    h15 ho, hMom bpos ho, hθF] with θ h1 h2 h4 h6 h7 h15 hMom hθ
  intro Q Qpos hQ
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hΛ', h15⟩ := ((eventually_ge_atTop (0 : ℝ)).and h15).exists
  obtain ⟨ς, hς, h15⟩ := (hp.and h15).exists
  obtain ⟨K, hK, c, hc, Ct, hCt, h15⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h15 Q hQ)).exists
  filter_upwards [h1 Q Qpos hQ, h2 Q Qpos hQ, h4 Q Qpos hQ, h6 Q Qpos hQ, h7 Q Qpos hQ, h15,
    hMom Q Qpos hQ] with Cbar h1 h2 h4 h6 h7 h15 hMom
  filter_upwards [h1, h2, h4, h6, h7, h15, hMom, eventually_ge_atTop (0 : ℝ)] with
    W h1 h2 h4 h6 h7 h15 hMom hW
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, W, bpos, Qpos⟩
  let a₀ : AdmConstants := ⟨r, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := h1
  obtain ⟨c₂, hc₂, C₂, hC₂, h2⟩ := h2
  obtain ⟨C₄, hC₄, h4⟩ := h4
  obtain ⟨C₆, hC₆, h6⟩ := h6
  obtain ⟨C₇, hC₇, h7⟩ := h7
  obtain ⟨c₉, hc₉, hWinDiff⟩ := h9 b hb ho
  obtain ⟨C₉, hC₉, hWinDiff⟩ := hWinDiff (Ct * W) (mul_nonneg hCt.le hW)
  obtain ⟨Cmom, hCmom, hMom⟩ := hMom
  obtain ⟨Mexp, hMexp, hExp⟩ := tuned_chains_exponential hCmom
  obtain ⟨Cgauss, hCgauss, hGauss⟩ := scheduled_gaussian_forcing h11 h20 h13 h14 b hb ho
  have hRefFull := h11
  obtain ⟨_, _, _, _, hCovFull⟩ := hRefFull
  obtain ⟨Ccov, hCcov, Cwick, hCwick, hCov⟩ := reference_wick_star_bound h11
  let CH := Mexp + Ccov
  have hCH : 0 < CH := add_pos hMexp hCcov
  obtain ⟨C₅, hC₅, hStep, hPair⟩ := h5 θ hθ Λ' ς ho CH hCH
  have hCoer := h17 θ hθ Λ' ς ho
  let cFinal := min c₁ (min c₂ c₉)
  have hcFinal : 0 < cFinal := lt_min hc₁ (lt_min hc₂ hc₉)
  have hcF₁ : cFinal ≤ c₁ := min_le_left _ _
  have hcF₂ : cFinal ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcF₉ : cFinal ≤ c₉ := (min_le_right _ _).trans (min_le_right _ _)
  let B := C₁ + 1
  let R₀ := B * (B ^ 2 + 1)
  let Da := C₉ * (B ^ 2 + (B + R₀) ^ 2 + R₀ + B + 1)
  let Eg := 2 * C₄ * (B + R₀) + B
  let Cr := C₅ * (2 * Da + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : 1 ≤ B := le_add_of_nonneg_left hC₁.le
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hDa : 0 < Da := by dsimp only [Da]; positivity
  have hEg : 0 < Eg := by dsimp only [Eg]; positivity
  have hCr : 0 < Cr := by dsimp only [Cr]; positivity
  let Lforce := 4 * C₅ * Da * (Da + Eg) + 6 * Cr * C₅ * Eg + 2 * C₆ * C₅ * Da + Cgauss * C₂
  have hLforce : 0 < Lforce := by dsimp only [Lforce]; positivity
  -- The admissibility cutoff is uniform in the bare coupling.
  obtain ⟨m₁, hCut⟩ := admissibility_cutoff (show 1 < b by omega) hcFinal hK.le
    (B := 2) (C := B) hε
  obtain ⟨Cearly, hCearly, hEarly⟩ := early_tuned_cumulants h11 Cmom hCmom B hB m₁
  obtain ⟨Cwindow, hCwindow, hWindow⟩ :=
    tuned_window_readout h11 h14 hB hLforce hCr hCwick hC₇ hCmom
  let Cfinal := Cearly + Cwindow
  refine ⟨cFinal, hcFinal, Cfinal, add_pos hCearly hCwindow, ?_⟩
  filter_upwards [h1, h2, h4, h6, h7, h15, hMom, hp, hsmall, hCut] with
    g h1 h2 h4 h6 h7 h15 hMom hg hg₁ hCut
  clear * - a a₀ hCmom hε h1 h2 h4 h6 h7 h15 hMom hg hg₁ hCut hEarly hWindow hExp hCov hCovFull hGauss
    h19 h20 h13 h14 hθ hQ hb ho bpos Qpos D hCoer hStep hPair hWinDiff
    hc hK hρ hΛ' hς hε₁ hc₀ hζ ha hcFinal hcF₁ hcF₂ hcF₉ hC₁ hC₂ hC₄ hC₅ hC₆ hC₉ hCcov
    hMexp hCH hB hB₁ hR₀ hDa hEg hCr hCearly hCwindow hLforce hCgauss
  intro T m hm
  obtain ⟨M₁, h1⟩ := h1 T m hm
  obtain ⟨M₂, h2⟩ := h2 T m hm
  obtain ⟨M₇, h7⟩ := h7 T m
  obtain ⟨Md, hd⟩ := depth_cutoff_from_coupling hc hg m
  refine ⟨max (max M₁ M₂) (max M₇ Md), fun M hM => ?_⟩
  have hM12 := (le_max_left (max M₁ M₂) (max M₇ Md)).trans hM
  have hM7d := (le_max_right (max M₁ M₂) (max M₇ Md)).trans hM
  have hMd : Md ≤ M := (le_max_right M₇ Md).trans hM7d
  have hdeep := (hd M hMd).1
  have hM₀ : 1 ≤ M := by clear * - hdeep; omega
  have hM₀' : 1 ≤ M - 1 := by clear * - hdeep; omega
  obtain ⟨_, hCoord, hFlow, hMat, hJ⟩ := h1 M ((le_max_left M₁ M₂).trans hM12)
  obtain ⟨_, hDomA, hDomB, hν, hQuartic⟩ := h2 M ((le_max_right M₁ M₂).trans hM12)
  obtain ⟨_, _, _, _, hWick⟩ := h7 M ((le_max_left M₇ Md).trans hM7d)
  obtain ⟨hprob, hS⟩ := hMom T M hM₀
  obtain ⟨hprob', hS'⟩ := hMom T (M - 1) hM₀'
  have native (L : ℕ) (hL : 1 ≤ L) := by
    let s := Stop.last b θ L hL hb ho hQ.1
    exact tuned_native_window (D := D) T hL s rfl rfl
      (c := c) (C := Ct) (K := K) (W := Ct * W) (a := a₀)
      (fun mass hm => by
        obtain ⟨α, β, hα, hβ, hUnique, hInfo⟩ := (h15 L s).2 mass hm
        refine ⟨α, β, hα, hβ, hUnique, fun ν rem gm hf => ?_⟩
        obtain ⟨hwin, _, _, _, hbounds⟩ := hInfo ν rem gm hf
        exact ⟨fun j hj => (hwin j hj).2.2.2, fun j hj =>
          ⟨(hbounds j hj).1, (hbounds j hj).2.2.2.1, (hbounds j hj).2.2.2.2.1⟩⟩)
  have hNativeA := native M hM₀
  have hNativeB := native (M - 1) hM₀'
  have hmass := level_mass_bounds hM₀ hb ho hQ (hθ.2.trans (by norm_num))
  let x := T.coup M m
  let s := D.ell m ^ (-cFinal)
  let w := (1 / 2 : ℝ) ^ m
  obtain ⟨_, hxwin, _, hxlo, _⟩ := hNativeA m (by omega)
  have hx : 0 ≤ x := hxwin.2.2.2.2.1.le
  have hx₁ : x ≤ 1 := by linarith only [hxwin.2.2.2.2.2.1, hg₁]
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast bpos
  have hs : 0 ≤ s := Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _
  have hs₁ : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb₁) (neg_nonpos.mpr hcFinal.le)
  have hpow (d : ℝ) (hd : cFinal ≤ d) (i : ℕ) (hmi : m ≤ i) : D.ell i ^ (-d) ≤ s := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb₁) (neg_le_neg hd)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_pow₀ hb₁))
      (pow_le_pow_right₀ hb₁ hmi) (neg_nonpos.mpr hcFinal.le)
  have hqabs (i : ℕ) (hmi : m ≤ i) (him : i ≤ 2 * m) : |twoToriQ T M i| ≤ B :=
    ((hFlow i hmi him).2.2.1.trans
      (mul_le_of_le_one_right hC₁.le (by simpa only [one_pow] using pow_le_pow_left₀ hx hx₁ 2))).trans
      (le_add_of_nonneg_right zero_le_one)
  have hExpBoth := hExp D g T M (2 * m) (by omega) hprob hprob' hS hS'
  have hNativeProps (i : ℕ) (hmi : m ≤ i) (him : i ≤ 2 * m) :
      ∃ (rA rB : ℝ),
      InWindow b i (D.levSide M i) a₀ (schedAt b M θ i) K (Ct * W) g 0
        (flowEnergy b Q M (T.lam M) g i) (T.nu M i) rA (T.coup M i) ∧
      AdmBase a₀ b i (D.levSide M i) (K * Real.sqrt (T.coup M i))
        (flowEnergy b Q M (T.lam M) g i) (T.nu M i) (schedAt b M θ i) ∧
      InWindow b (i - 1) (D.levSide (M - 1) (i - 1)) a₀ (schedAt b (M - 1) θ (i - 1)) K (Ct * W) g 0
        (flowEnergy b Q (M - 1) (T.lam (M - 1)) g (i - 1)) (primeNu T M i) rB (primeG T M i) ∧
      AdmBase a₀ b (i - 1) (D.levSide (M - 1) (i - 1)) (K * Real.sqrt (primeG T M i))
        (flowEnergy b Q (M - 1) (T.lam (M - 1)) g (i - 1)) (primeNu T M i) (schedAt b (M - 1) θ (i - 1)) := by
    obtain ⟨rA, hwA, hbA, _, _⟩ := hNativeA i (by omega)
    obtain ⟨rB, hwB, hbB, _, _⟩ := hNativeB (i - 1) (by omega)
    exact ⟨rA, rB, hwA, hbA, hwB, hbB⟩
  let HA := flowEnergy b Q M (T.lam M) g
  let HB := primeEnergy T M
  have hRegular (i : ℕ) (hmi : m ≤ i) (him : i ≤ 2 * m) :
      IsRegularEnergy (HA i) ∧ IsRegularEnergy (HB i) := by
    obtain ⟨rA, rB, hwA, _, hwB, _⟩ := hNativeProps i hmi him
    exact ⟨hwA.2.1.2.1, (prime_window T hM₀ (hm.trans hmi) hwB).2.1.2.1⟩
  -- Early levels use the site moments and the column bound.
  by_cases hm₁ : m < m₁
  · have hε₀ := hEarly T hb ho hQ.2.2.1 hm (by omega) hm₁ hν (hmass m (by omega)).1
      (hmass m (by omega)).2 (hprob m (by omega)) (hprob' (m - 1) (by omega)) hS hS'
      (hqabs m le_rfl (by omega)) (E := x ^ 3 + s) (by positivity)
    obtain ⟨h₄, h₄', hε₀⟩ := hε₀
    exact ⟨hdeep, hDomA, hDomB, hν, h₄, h₄',
      hε₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCwindow.le) (by positivity))⟩
  have hm₁ : m₁ ≤ m := Nat.le_of_not_gt hm₁
  -- Hypotheses (H1)–(H3) on the comparison window.
  have hAd (i : ℕ) (hmi : m ≤ i) (him : i < 2 * m) :
      IsChainEnergy a₀ b i (D.levSide M i) ε (HA i) ∧ IsChainEnergy a₀ b i (D.levSide M i) ε (HB i) := by
    obtain ⟨rA, rB, hwA, hbA, hwB, hbB⟩ := hNativeProps i hmi him.le
    let d := C₁ * D.ell i ^ (-c₁)
    have hds : d ≤ B * D.ell i ^ (-cFinal) := by
      refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ ?_ hB.le
      · exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb₁) (neg_le_neg hcF₁)
      · exact Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _
    have hsmall' := hCut i (hm₁.trans hmi) (T.coup M i) (primeG T M i)
      hwA.2.2.2.2.2.1 hwB.2.2.2.2.2.1
    have hMat' := hMat i (hm.trans hmi) him.le (primeNu T M i) hwB.2.2.1.2.1
    exact matched_step_admissible T hM₀ (hm.trans hmi) hwA hbA hwB hbB
      (metric_sched_small hθ.1 (by omega))
      (mul_nonneg hC₁.le (Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _))
      (hε₁.trans (by norm_num)) hΛ' hς.le hsmall'.1
      ((add_le_add_right hds _).trans hsmall'.2) hMat'
  let aH := fun _ : ℕ => Da * (x ^ 2 + s)
  have hDiff (i : ℕ) (hmi : m ≤ i) (him : i < 2 * m) :
      0 ≤ aH i ∧ DerivBound (ρ / 4) 1 (fun z => HA i z - HB i z) (aH i) ∧
      DerivBound (ρ / 4) 2 (fun z => HA i z - HB i z) (aH i) := by
    obtain ⟨rA, rB, hwA, _, hwB, _⟩ := hNativeProps i hmi him.le
    have hf := hFlow i hmi him.le
    have hc := hCoord i (hm.trans hmi) him.le
    have hv := hMat i (hm.trans hmi) him.le (primeNu T M i) hwB.2.2.1.2.1
    exact h3_coefficient_on_window T hM₀ (hm.trans hmi) hmi hwA hwB hcFinal hcF₁ hcF₉ hC₉.le hB₁ hx hx₁
      (hf.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx))
      (hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
      (fun p q => (hv p q).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _)) (Real.exp_nonneg _)))
      (hWinDiff (D.levSide M i) (hQ.2.2.1.mul_right _) m i (hm.trans hmi) hmi a₀ rfl
        ⟨hθ.1, hθ.2.trans (by norm_num)⟩ _ K g hg₁)
  have hChainA := tuned_flow_chain T (show m ≤ 2 * m by omega) (show 2 * m ≤ M by omega) hDomA
  have hChainB := prime_flow_chain T hm (show m ≤ 2 * m by omega) (show 2 * m ≤ M by omega) hDomB
    (fun i hmi hi => (hRegular i hmi hi.le).2.1.continuous.measurable)
  have hExpC (i : ℕ) (hmi : m ≤ i) (hi : i ≤ 2 * m) (z : TorusSite (D.levSide M i)) :=
    (hExpBoth i (hm.trans hmi) hi z).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hCcov.le))
  obtain ⟨hComparison, hPosteriorB, hTriple⟩ := hPair Q hQ.2.2.1 M m (2 * m) (by omega) HA HB aH
    hChainA hChainB hAd hExpC hDiff
  have hRough (i : ℕ) (hmi : m ≤ i) (hi : i ≤ 2 * m) (F : TorusField (D.levSide M i) → ℝ)
      (f : TorusSite (D.levSide M i) → TorusSite (D.levSide M i) → ℝ) (hf : IsStarBound F f) :
      Integrable F (gibbsLaw (HA i)) ∧ Integrable F (gibbsLaw (HB i)) ∧
      |(∫ z, F z ∂gibbsLaw (HA i)) - ∫ z, F z ∂gibbsLaw (HB i)| ≤
        Cr * (x ^ 2 + s + (1 / 2 : ℝ) ^ (2 * m - i)) * starSum f := by
    obtain ⟨hA, hB, h⟩ := hComparison i hmi hi F f hf
    have hcoef := rough_comparison_coefficient m i aH
      (B := Da * (x ^ 2 + s)) (by positivity) (fun j _ => le_rfl)
    have hsum : 0 ≤ starSum f :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hf.2.1 p q
    refine ⟨hA, hB, h.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hcoef hC₅.le).trans ?_) hsum)⟩
    unfold Cr
    rw [mul_assoc C₅]
    apply mul_le_mul_of_nonneg_left _ hC₅.le
    nlinarith only [show 0 ≤ x ^ 2 + s by positivity, show 0 ≤ 2 * Da * (1 / 2 : ℝ) ^ (2 * m - i) by positivity]
  let ν := T.nu M m
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hνtight : ν ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have hh := abs_le.mp hxwin.2.2.2.2.2.2.1
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  let C (i : ℕ) := refCov b i (levelSide Q b M i) ν (schedAt b M θ i)
  let F (i : ℕ) (y : Fin 4 → TorusSite (D.levSide M i)) := wickProduct (C i) 4 y
  let V (i : ℕ) := refQuad b i (D.levSide M i) ν (schedAt b M θ i)
  let d (i : ℕ) (y : Fin 4 → TorusSite (D.levSide M i)) :=
    (∫ z, F i y z ∂gibbsLaw (HA i)) - ∫ z, F i y z ∂gibbsLaw (HB i)
  let R (i : ℕ) (hi : i < M) (y : Fin 4 → TorusSite (D.levSide M i)) :=
    let PA := condExp b (toStep hi (HA i)) (toStep hi (F i y))
    let PB := condExp b (toStep hi (HB i)) (toStep hi (F i y))
    let P := condExp b (toStep hi (V i)) (toStep hi (F i y))
    (∫ z, PA z - PB z ∂gibbsLaw (HA (i + 1))) +
      ((∫ z, PB z - P z ∂gibbsLaw (HA (i + 1))) - ∫ z, PB z - P z ∂gibbsLaw (HB (i + 1)))
  have hWickStar (i : ℕ) (hi : i ≤ 2 * m) (k : ℕ) (hk : k ≤ 4) (y : Fin k → TorusSite (D.levSide M i)) :
      ∃ f, IsStarBound (wickProduct (C i) k y) f ∧ starSum f ≤ Cwick :=
    (hCov b (D.levSide M i) hb ho (hQ.2.2.1.mul_right _) i ν hν (schedAt b M θ i)
      (hmass i (by omega)).1 (hmass i (by omega)).2).2 k hk y
  have hWInt (i : ℕ) (hmi : m ≤ i) (hi : i ≤ 2 * m) (y : Fin 4 → TorusSite (D.levSide M i)) :
      Measurable (F i y) ∧ Integrable (F i y) (gibbsLaw (HA i)) ∧ Integrable (F i y) (gibbsLaw (HB i)) := by
    obtain ⟨f, hf, _⟩ := hWickStar i hi 4 le_rfl y
    obtain ⟨ha, hb, _⟩ := hRough i hmi hi (F i y) f hf
    exact ⟨hf.1.continuous.measurable, ha, hb⟩
  have hrefDif (i : ℕ) (hmi : m ≤ i) (hi : i < 2 * m) :
      let hiM : i < M := by omega
      let G := fun z => toStep hiM (HB i) z - toStep hiM (V i) z
      DerivBound (ρ / 4) 1 G (Eg * (x + s)) ∧ DerivBound (ρ / 4) 2 G (Eg * (x + s)) := by
    intro hiM G
    have hi₀ := hm.trans hmi
    have hf := hFlow i hmi hi.le
    have hk := hCoord i hi₀ hi.le
    have hx₂ : x ^ 2 ≤ x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx₁)]
    have hx₃ : x ^ 3 ≤ x ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₁)]
    have hgi : T.coup M i ≤ B * x := hf.1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx)
    have hgi₀ : 0 ≤ T.coup M i := by
      obtain ⟨_, hw, _, _, _⟩ := hNativeA i (by omega)
      exact hw.2.2.2.2.1.le
    have hgi₂ : T.coup M i ^ 2 ≤ B ^ 2 * x ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hgi₀ hgi 2
    have hc' : |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤ R₀ * x := calc
      _ ≤ C₁ * (T.coup M i ^ 2 + x ^ 3) := hk
      _ ≤ B * (B ^ 2 * x ^ 2 + x ^ 2) := mul_le_mul
        (le_add_of_nonneg_right zero_le_one) (add_le_add hgi₂ hx₃) (by positivity) hB.le
      _ = R₀ * x ^ 2 := by dsimp [R₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx₂ hR₀
    have hPrimed : primeG T M i ≤ (B + R₀) * x := by
      have hh := (le_add_of_nonneg_left (abs_nonneg (T.nu M i - primeNu T M i))).trans hc'
      nlinarith only [hgi, hh, neg_abs_le (T.coup M i - primeG T M i)]
    have hNu : |ν - primeNu T M i| ≤ (B + R₀) * x := by
      have h₁ := hf.2.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx)
      have h₂ := (le_add_of_nonneg_right (abs_nonneg (T.coup M i - primeG T M i))).trans hc'
      rw [abs_sub_comm] at h₁
      exact (abs_sub_le _ (T.nu M i) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
    let k := C₄ * (primeG T M i + |ν - primeNu T M i|)
    let δ₀ := C₁ * D.ell i ^ (-c₁)
    have hδ₀ : 0 ≤ δ₀ := mul_nonneg hC₁.le (Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _)
    have hSym : ((C i)⁻¹).IsSymm :=
      ((hCovFull b hb ho).1 (D.levSide M i) (hQ.2.2.1.mul_right _) i ν hν _ (hmass i hiM.le).1).1.inv.isHermitian.isSymm
    obtain ⟨h₁, h₂⟩ := matched_reference_derivBounds T hM₀ hi₀ hiM ν (a := k) (d := δ₀) hρ.le hδ₀
      (hRegular i hmi hi.le).2.1 hSym (hMat i hi₀ hi.le ν hν)
      ((h4 T (M - 1) (i - 1) hM₀' (by omega)).2 ν hνtight)
    have hcoef : k + δ₀ ≤ Eg * (x + s) := by
      have hδ := mul_le_mul (show C₁ ≤ B from le_add_of_nonneg_right zero_le_one)
        (hpow c₁ hcF₁ i hmi) (Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _) hB.le
      have hk := mul_le_mul_of_nonneg_left (add_le_add hPrimed hNu) hC₄.le
      dsimp only [k, δ₀, Eg] at *
      nlinarith only [hk, hδ, mul_nonneg hB.le hx, mul_nonneg (show 0 ≤ 2 * C₄ * (B + R₀) by positivity) hs]
    have hE : 0 ≤ Eg * (x + s) := by positivity
    exact ⟨stepA_derivBound_mono h₁ hcoef hE le_rfl, stepA_derivBound_mono h₂ hcoef hE le_rfl⟩
  -- The exact Wick recursion and its forcing bound at a common link.
  have hLink (i : ℕ) (hmi : m ≤ i) (hi : i < 2 * m) (y : Fin 4 → TorusSite (D.levSide M i)) :
      let hiM : i < M := by omega
      let J := scheduledMean b Q M i (i + 1) (Nat.le_succ _) hiM ν θ
      let P := quarticProfile b i (D.levSide M i) ν (schedAt b M θ i)
      let Θ := contract (fun _ => C i) P y - contract (fun _ => J * C (i + 1) * Jᵀ) P y
      d i y = contract (fun _ => Jᵀ) (d (i + 1)) y + R i hiM y ∧
      |R i hiM y + 6 * twoToriQ T M i * Θ| ≤ Lforce * (x ^ 3 + s + w + x * (1 / 2 : ℝ) ^ (2 * m - i)) := by
    clear * - i hmi hi y D T hb ho hQ hθ hm hdeep hν hmass hWickStar hWInt hAd hRough hRegular hDiff
      hrefDif hCov hCovFull hGauss hQuartic hpow hC₂ hcF₂ hCoer ha hc₀ hζ hρ
      hStep hTriple h6 hChainA hChainB hExpC h13 h14 h19 h20 hνpos hM₀ hx hx₁ hs hs₁ hxlo
      hd hMd hC₅ hC₆ hMexp hCH hDa hEg hCr hCgauss
    as_aux_lemma =>
      intro hiM J P Θ
      let N := D.levSide M (i + 1)
      let e : levelSide Q b M i = b * N := levelSide_succ Q b M i hiM
      let A₀ := toStep hiM (HA i)
      let B₀ := toStep hiM (HB i)
      let V₀ := toStep hiM (V i)
      let F₀ := toStep hiM (F i y)
      let μ := gibbsLaw (HA (i + 1))
      let η := gibbsLaw (HB (i + 1))
      let μref := refLaw b (i + 1) N ν (schedAt b M θ (i + 1))
      let y₀ := fun j => siteCast e (y j)
      let C₀ := refCov b i (b * N) ν (schedAt b M θ i)
      let u := (1 / 2 : ℝ) ^ (2 * m - i)
      let α := Cr * (x ^ 2 + s + 2 * u)
      let β := C₆ * (x + (1 / 2 : ℝ) ^ (M - (i + 1)))
      let E := Eg * (x + s)
      let H := fun z => HA i z - HB i z
      have hN : Even N := hQ.2.2.1.mul_right _
      have him : i + 1 ≤ 2 * m := by omega
      have hmi' : m ≤ i + 1 := by omega
      have hiM' : i + 1 ≤ M := by omega
      have hSize : 1 ≤ schedAt b M θ i * ((b * N : ℕ) : ℝ) ^ 2 := by
        have he : (((b * N : ℕ) : ℝ)) = (levelSide Q b M i : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) e.symm
        rw [he]
        exact (hmass i hiM.le).2
      have hCpos : C₀.PosDef :=
        ((hCovFull b hb ho).1 (b * N) (hN.mul_left _) i ν hν _ (hmass i hiM.le).1).1
      have hDpos : (C (i + 1)).PosDef :=
        ((hCovFull b hb ho).1 N hN (i + 1) ν hν _ (hmass (i + 1) hiM').1).1
      have hCv := (hCov b (b * N) hb ho (hN.mul_left _) i ν hν _ (hmass i hiM.le).1 hSize).1
      have hCvCH (p q : TorusSite (b * N)) : |C₀ p q| ≤ CH :=
        (hCv p q).trans (le_add_of_nonneg_left hMexp.le)
      have hF₀ : F₀ = wickProduct C₀ 4 y₀ := transport_reference_wick e i ν (schedAt b M θ i) y
      obtain ⟨f, hf, _⟩ := hWickStar i hi.le 4 le_rfl y
      obtain ⟨f₀, hf₀, _⟩ := chains_transport_star e hf
      obtain ⟨hAm, hAe⟩ := toStep_even_mixture hiM (hAd i hmi hi).1
      obtain ⟨hBm, hBe⟩ := toStep_even_mixture hiM (hAd i hmi hi).2
      obtain ⟨hVm, hVe⟩ := toStep_even_mixture hiM
        (reference_chain_energy (K := a₀) (ε := ε) (N := D.levSide M i) (i := i) hν
          ⟨(hmass i hiM.le).1.1, metric_sched_small hθ.1 hiM⟩)
      let cH := a * ((b : ℝ) ^ 2)⁻¹
      have hcH : 0 < cH := by dsimp [cH]; positivity
      have hco (U : TorusField (b * N) → ℝ) (hU : IsMixture a₀ b i (b * N) ε U) :
          HasBoundedHigherDerivs U ∧ ∀ z, HessianGE cH (conditionalPotential b U z) := by
        obtain ⟨hs, hc⟩ := hCoer N hN i U hU
        exact ⟨hs, shift_mixture_hessianGE ha hc₀.le hζ.le hs hc⟩
      have hH₀ : toStep hiM H = fun z => A₀ z - B₀ z :=
        transport_energy_difference e (HA i) (HB i)
      have hHs : HasExpGrowthDerivs (toStep hiM H) := by
        rw [hH₀]
        exact energy_difference_expGrowth (hco A₀ hAm).1 (hco B₀ hBm).1
      obtain ⟨_, hMain, _⟩ := hGauss Q M i hQ.2.2.1 hiM ν θ hν hθ.1 (hmass i hiM.le).1
        (hmass (i + 1) hiM').1.2 (hmass i hiM.le).2 H hHs (twoToriQ T M i) ρ hρ.le y
      rw [hH₀] at hMain
      have hRefError : |(∫ z, covariance F₀ (fun z => A₀ z - B₀ z) (conditionalLaw b V₀ z) ∂μref) -
          6 * twoToriQ T M i * Θ| ≤ Cgauss * C₂ * (x ^ 3 + s + w) := by
        refine hMain.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hQuartic i hmi hi.le).2.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add le_rfl (hpow c₂ hcF₂ m le_rfl)) le_rfl) hC₂.le)) hCgauss.le
      let : IsProbabilityMeasure μ := (hChainA.hasGibbsDensity (i + 1) hmi' him).isProbabilityMeasure
      let : IsProbabilityMeasure η := (hChainB.hasGibbsDensity (i + 1) hmi' him).isProbabilityMeasure
      have hMomSum := hExpC (i + 1) hmi' him
      have hμ (p : TorusSite N) : (∫⁻ z, ENNReal.ofReal (Real.exp (8 * |z p|)) ∂μ) ≤ ENNReal.ofReal CH :=
        le_self_add.trans (hMomSum p)
      have hη (p : TorusSite N) : (∫⁻ z, ENNReal.ofReal (Real.exp (8 * |z p|)) ∂η) ≤ ENNReal.ofReal CH :=
        le_add_self.trans (hMomSum p)
      obtain ⟨_, hH₁, hH₂⟩ := hDiff i hmi hi
      have hH₁' : DerivBound (ρ / 4) 1 (fun z => A₀ z - B₀ z) (aH i) :=
        hH₀ ▸ transport_deriv_bound e hH₁
      have hH₂' : DerivBound (ρ / 4) 2 (fun z => A₀ z - B₀ z) (aH i) :=
        hH₀ ▸ transport_deriv_bound e hH₂
      obtain ⟨hG₁, hG₂⟩ := hrefDif i hmi hi
      have hD₀ : 0 ≤ aH i := by dsimp only [aH]; positivity
      have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
      have hα₀ : 0 ≤ α := by dsimp only [α, u]; positivity
      have hβ₀ : 0 ≤ β := by dsimp only [β]; positivity
      obtain ⟨hPAm, hPBm, hPA, hPB, hPB', hErr⟩ := wick_link_star_estimates μ η μref A₀ B₀ V₀ F₀
        hAm hBm hVm hAe hBe hVe hf₀ hcH hco hD₀ hE₀ hCH.le hC₅.le hα₀ hβ₀
        hH₁' hH₂' hG₁ hG₂ hμ hη
        (fun U hU he => by
          obtain ⟨_, f₁, h, _⟩ := (hStep N hN i U hU he).2.1 F₀ f₀ hf₀
          exact ⟨f₁, h⟩)
        (fun U hU he K e₀ he₀ hKd hKd' hK₁ hK₂ => by
          rw [hF₀]
          exact ((hStep N hN i U hU he).2.2 C₀ hCvCH 4 le_rfl y₀ K e₀ he₀ hKd hKd' hK₁ hK₂).2)
        (fun U hU he K hKd hKd' hK₁ hK₂ => by
          rw [hF₀]
          have hHd := energy_difference_expGrowth (hco A₀ hAm).1 (hco B₀ hBm).1
          exact (hTriple i hmi hi U hU he C₀ hCvCH 4 le_rfl y₀ _ K _ _ hD₀
            (add_nonneg hE₀ hD₀) (hHd.1.differentiable (by simp))
            ((hHd.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero)
            hH₁' hH₂' hKd hKd' hK₁ hK₂).2)
        (fun U f₁ hf₁ => by
          obtain ⟨hU₁, hU₂, hcmp⟩ := hRough (i + 1) hmi' him U f₁ hf₁
          have hsum : 0 ≤ starSum f₁ :=
            Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hf₁.2.1 p q
          have hu : (1 / 2 : ℝ) ^ (2 * m - (i + 1)) = 2 * u := by
            unfold u
            rw [show 2 * m - i = 2 * m - (i + 1) + 1 by omega, pow_succ]
            ring
          rw [hu] at hcmp
          exact ⟨hU₁, hU₂, hcmp⟩)
        (fun U f₁ hf₁ => by
          obtain ⟨hU₁, _, hcmp⟩ := (h6 T M m (i + 1) hM₀ hmi' hiM').2.2 U f₁ hf₁
          exact ⟨hU₁, hcmp⟩)
        hRefError
      have hᵣ := scheduled_wick_recursion h20 h13 h14 h19 ho hChainA hChainB hmi hi ν θ hνpos hθ.1 hCpos hDpos y
        (hRegular i hmi hi.le).1.1.continuous.measurable (hRegular i hmi hi.le).2.1.continuous.measurable
        (hWInt i hmi hi.le y).1 (hWInt i hmi hi.le y).2.1 (hWInt i hmi hi.le y).2.2
        (fun z => (hWInt (i + 1) hmi' him z).2.1) (fun z => (hWInt (i + 1) hmi' him z).2.2)
        hPAm hPBm hPA hPB hPB'
      have hDepth : (1 / 2 : ℝ) ^ (M - (i + 1)) ≤ x :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show M - 2 * m ≤ M - (i + 1) by omega)).trans
          ((hd M hMd).2.trans hxlo)
      have hβ' : β ≤ 2 * C₆ * x := by
        unfold β
        rw [mul_comm (2 : ℝ) C₆, mul_assoc, two_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hDepth) hC₆.le
      have hRbound := forcing_combined_scale hx hx₁ hs hs₁ (u := u) (by dsimp [u]; positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) (w := w) (by dsimp [w]; positivity)
        hD₀ hE₀ hC₅.le hDa.le hEg.le hCr.le hC₆.le (mul_nonneg hCgauss.le hC₂.le)
        le_rfl le_rfl (show α ≤ Cr * (x ^ 2 + s + 2 * u) from le_rfl) hβ'
        (show Cgauss * C₂ * (x ^ 3 + s + w) ≤ _ from le_rfl)
      exact ⟨hᵣ, hErr.trans hRbound⟩
  have hsHalf : s ≤ 1 / 2 := by
    have hg₀ : 0 ≤ (2 : ℝ) * g := by positivity
    have hh := (hCut m hm₁ 0 0 hg₀ hg₀).2
    rw [Real.sqrt_zero, mul_zero, zero_add] at hh
    have hh' : B * s ≤ ε := hh
    exact (le_mul_of_one_le_left hs hB₁).trans (hh'.trans hε₁)
  have hQstep (i : ℕ) (hmi : m ≤ i) (hi : i < 2 * m) :
      |twoToriQ T M (i + 1) - twoToriQ T M i| ≤ B * (x ^ 3 + s) := by
    have hs₀ : 0 ≤ D.ell m ^ (-c₁) := Real.rpow_nonneg (zero_le_one.trans (one_le_pow₀ hb₁)) _
    have ht : 0 ≤ x ^ 3 + D.ell m ^ (-c₁) := add_nonneg (pow_nonneg hx _) hs₀
    exact ((hFlow i hmi hi.le).2.2.2).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (add_le_add le_rfl (hpow c₁ hcF₁ m le_rfl)) ht hB.le)
  clear * - D T hb ho hQ hθ hm hdeep hν hmass hprob hprob' hChainB hS hS' hs hsHalf hx hx₁
    hWickStar hRough hWick hqabs hQstep R hLink hWindow hDomA hDomB hCearly
  have hmM : m ≤ M := by clear * - hdeep; omega
  have hmM' : m - 1 ≤ M - 1 := Nat.sub_le_sub_right hmM 1
  have hm₂ : m ≤ 2 * m := by omega
  have hpA : IsProbabilityMeasure (T.law M m) := hprob m hmM
  have hpB : IsProbabilityMeasure (T.law (M - 1) (m - 1)) := hprob' (m - 1) hmM'
  have hpB' : IsProbabilityMeasure (gibbsLaw (primeEnergy T M m)) :=
    (hChainB.hasGibbsDensity m le_rfl hm₂).isProbabilityMeasure
  have hMassD (i : ℕ) (hi : i ≤ M) :
      schedAt D.b M D.θ i ∈ Ioc (0 : ℝ) 1 ∧
        1 ≤ schedAt D.b M D.θ i * (D.levSide M i : ℝ) ^ 2 := hmass i hi
  obtain ⟨hU₄, hV₄, hwin⟩ := hWindow D T hb ho hQ.2.2.1 hθ.1 hm hdeep hν hMassD hpA hpB hpB' hS hS'
    hs hsHalf hx hx₁ hWickStar (fun i hmi hi U f hf => (hRough i hmi hi U f hf).2.2)
    (hWick 2 (Or.inl rfl) (fun _ => 0)).2 hqabs hQstep R hLink
  exact ⟨hdeep, hDomA, hDomB, hν, hU₄, hV₄, hwin.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCearly.le) (by positivity))⟩

end Phi44.Proofs
