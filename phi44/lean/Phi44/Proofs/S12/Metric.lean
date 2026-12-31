module

public import Phi44.Statements.S12.TransferMeanSquare
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7b.TransportedFormVariation
public import Phi44.Proofs.S12.Metric.TunedHessian
public import Phi44.Proofs.S12.Metric.ConditionalMeanStep
public import Phi44.Proofs.S12.Metric.PreservedWeights
public import Phi44.Proofs.S12.Metric.TerminalTransfer
import Phi44.Proofs.S12.Metric.ReverseWindow
import Phi44.Proofs.S12.Metric.Smallness
import Phi44.Proofs.S12.Metric.ChainGrowth
import Phi44.Proofs.S12.Metric.SpinChain
import Phi44.Proofs.S12.Metric.ShiftScale
import Phi44.Proofs.S12.Metric.TunedMassFloor
import Phi44.Proofs.S12.Metric.TransportRecursion
import Phi44.Proofs.S12.Metric.ReferenceForms
import Phi44.Proofs.S12.Metric.ReferenceProfile
import Phi44.Proofs.S12.Metric.GaussianForms
import Phi44.Proofs.S12.Metric.TunedMoments
import Phi44.Proofs.S12.OneLink.Transport
import Phi44.Proofs.S7b.Shift.LinkPrep

/-!
# Lemma 12.2, the mean square of the transfer

Use the native induction for the mean and field derivative at each
level, then apply the transported-form variation at the final level.
The lower curvature bound makes both the field and the bare-coupling
comparisons use the same constant (paper lines 3916–4026).
-/

open Filter Topology MeasureTheory ProbabilityTheory Finset Matrix Real
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

private theorem metric_eventually_large (C : ℝ) :
    ∀ᶠ b : ℕ in atTop, C ≤ (b : ℝ) :=
  (eventually_ge_atTop ⌈C⌉₊).mono fun _ hb => (Nat.le_ceil C).trans (Nat.cast_le.mpr hb)

private theorem metric_env_antitone {N : ℕ} [NeZero N] {r r' : ℝ} (h : r ≤ r') {n : ℕ}
    (xs : Fin n → TorusSite N) : env r' 1 xs ≤ env r 1 xs := by
  refine sum_le_sum fun u _ => ?_
  simp only [Pi.one_apply, one_mul]
  apply exp_le_exp.mpr
  have hn := sum_nonneg (s := (univ : Finset (Fin n))) fun i _ => coercive_dist_nonneg u (xs i)
  nlinarith only [mul_le_mul_of_nonneg_right h hn]

/-- Lemma 12.2 (paper lines 3916–4026). -/
public theorem transferMeanSquare_of (h1 : Phi44.ConditionalLinkBounds.Stmt)
    (h2 : Phi44.BoundsAtEveryField.Stmt) (h3 : Phi44.FlowExports.Stmt)
    (_h4 : Phi44.BochnerIdentity.Stmt) (h5 : Phi44.TransportedFormVariation.Stmt)
    (h6 : Phi44.AdmissibilityPreserved.Stmt) (h7 : Phi44.TunedMass.Stmt)
    (h8 : Phi44.GaussianReference.Stmt) (h9 : Phi44.GaussianReference.alias.Stmt)
    (h10 : Phi44.SchurTest.Stmt) (h11 : Phi44.ConditionalLawBounds.Stmt)
    (h12 : Phi44.TransferMatrix.OneSitePotential.Stmt) (h13 : Phi44.SpinPotential.Regular.Stmt)
    (_h14 : Phi44.TransportedForm.Exists.Stmt) (h15 : Phi44.TransportedForm.Regular.Stmt)
    (h16 : Phi44.ConditionalExpectation.Gradient.Stmt) (h17 : Phi44.MixtureCoercivity.Stmt)
    (_h18 : Phi44.ChainDomination.Stmt) (h19 : Phi44.ChainConsistency.Stmt)
    (_h20 : Phi44.FlowDomain.Stmt) (h21 : Phi44.TransferMatrix.SmoothInParameters.Stmt) :
    Phi44.TransferMeanSquare.Stmt := by
  have hpositive : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨clink, hclink, hLink⟩ := h1
  obtain ⟨cref, hcref, Kref, hKref, hRef⟩ := metric_reference_profile h8
  obtain ⟨L, hL, hRefForms⟩ := metric_reference_forms h8 h9
  obtain ⟨cFloor, hcFloor, hBounds⟩ := h2
  obtain ⟨cMix, hcMix, hMix⟩ := h17
  have hMom := metric_tuned_site_moments h3
  have hHess := metric_tuned_mean_hessian h9 h3 h7
  have hWeights := metric_chain_weights_of_preserved h6
  obtain ⟨c₀, hc₀, hCond, hMix⟩ := (hpositive.and (h11.and hMix)).exists
  obtain ⟨ϱ, hBounds, hShift, hWeights, hTune, hCond, hMix⟩ :=
    (hBounds.and (h5.and (hWeights.and (h7.and (hCond.and hMix))))).exists
  obtain ⟨κ, hBounds, hShift, hWeights, hTune, hCond, hMix⟩ :=
    (hBounds.and (hShift.and (hWeights.and (hTune.and (hCond.and hMix))))).exists
  obtain ⟨δ, hBounds, hShift, hWeights, hTune, hCond, hMix⟩ :=
    (hBounds.and (hShift.and (hWeights.and (hTune.and (hCond.and hMix))))).exists
  obtain ⟨Λ, hBounds, hShift, hWeights, hTune, hCond, hMix⟩ :=
    (hBounds.and (hShift.and (hWeights.and (hTune.and (hCond.and hMix))))).exists
  obtain ⟨ζ, hζ, hCond, hMix⟩ := (hpositive.and (hCond.and hMix)).exists
  obtain ⟨ϱ', hϱ', hBounds, hShift, hWeights, hTune, hCond, hMix⟩ :=
    (hpositive.and
      (hBounds.and (hShift.and (hWeights.and (hTune.and (hCond.and hMix)))))).exists
  change 0 < c₀ at hc₀
  change 0 < ζ at hζ
  change 0 < ϱ' at hϱ'
  let c := min clink (min cref (c₀ / 2))
  have hc : 0 < c := lt_min hclink (lt_min hcref (half_pos hc₀))
  let r := min (c / 8) ϱ'
  have hr : 0 < r := lt_min (by positivity) hϱ'
  have hrc : 8 * r ≤ c := by linarith only [min_le_left (c / 8) ϱ']
  have hrϱ : r ≤ ϱ' := min_le_right _ _
  have hcc : c ≤ c₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcL : c ≤ clink := min_le_left _ _
  have hcR : c ≤ cref := (min_le_right _ _).trans (min_le_left _ _)
  specialize hShift (r / 4) ⟨by positivity, (by linarith only [hr] : r / 4 ≤ r).trans hrϱ⟩
  obtain ⟨Cfloor, hCfloor, hBounds⟩ := hBounds
  obtain ⟨Ccond, hCcond, hCond⟩ := hCond
  let A₀ := 8 * Ccond + 2
  have hA₀ : 8 * Ccond ≤ A₀ := by dsimp only [A₀]; linarith
  have hA₀' : 2 ≤ A₀ := by dsimp only [A₀]; linarith
  unfold TransferMeanSquare.Stmt
  unfold TunedSetup.Eventually at hMom hHess hLink ⊢
  filter_upwards [hMom, hHess, hLink] with kap hMom hHess hLink
  filter_upwards [hMom, hHess, hLink, hCond, hMix, hShift, hWeights, hTune,
    eventually_ge_atTop (64 : ℕ), metric_eventually_large (2 * L),
    metric_eventually_large (8 * metric_gaussian_cost r Kref c₀ A₀ Ccond),
    metric_eventually_conditional_small (c₀ := c₀) (A₀ := A₀) hζ] with
    b hMom hHess hLink hCond hMix hShift hWeights hTune hb hLb hgauss hcondsmall
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  have hb₃ : 3 ≤ b := by omega
  have hbR : (64 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨εcond, hεcond, hCond, hMix⟩ :=
    (hpositive.and (hCond.and hMix)).exists
  change 0 < εcond at hεcond
  obtain ⟨G, hG, hSchurRef⟩ := transfer_reference_schur h8 h10 b hb₃ hodd
  have hθa : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc 0 (1 / 2) :=
    (hpositive.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))).mono
      fun _ h => ⟨h.1, h.2.le⟩
  filter_upwards [hMom bpos hodd, hHess bpos hodd, hLink bpos hodd, hShift, hWeights,
    hTune hodd, hBounds b hb₃ hodd, hθa] with θ hMom hHess hLink hShift hWeights hTune hBounds hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hΛ', hBounds, hShift, hWeights, hTune⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hBounds.and (hShift.and (hWeights.and hTune)))).exists
  obtain ⟨ς, hς, hBounds, hShift, hWeights, hTune⟩ :=
    (hpositive.and (hBounds.and (hShift.and (hWeights.and hTune)))).exists
  obtain ⟨εshift, hεshift, hShift, hWeights⟩ :=
    (hpositive.and (hShift.and hWeights)).exists
  change 0 < εshift at hεshift
  let ε₀ := min εcond εshift
  have hε₀ : 0 < ε₀ := lt_min hεcond hεshift
  obtain ⟨Cb, hCb, hBounds, _⟩ := hBounds
  obtain ⟨K, hK, cTune, hcTune, Ctune, hCtune, hTune⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hTune Q hratio)).exists
  filter_upwards [hMom Q Qpos hratio, hHess Q Qpos hratio, hLink Q Qpos hratio, hTune,
    eventually_ge_atTop (0 : ℝ)] with Cbar hMom hHess hLink hTune hCbar
  filter_upwards [hMom, hHess, hLink, hTune] with K' hMom hHess hLink hTune
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', bpos, Qpos⟩
  let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  obtain ⟨Cmom, hCmom, hMom⟩ := hMom
  obtain ⟨Chess, hChess, hHess⟩ := hHess
  obtain ⟨Clink, hClink, hLink⟩ := hLink
  let B := max Clink Kref
  have hB : 0 ≤ B := hClink.le.trans (le_max_left _ _)
  have hBK : Kref / (b : ℝ) ≤ B :=
    (div_le_self hKref.le (by linarith only [hbR])).trans (le_max_right _ _)
  let E (t : ℝ) := 2 * exp (t ^ 2 * Cmom ^ 2 * exp 1)
  let F (t : ℝ) := √(2 * exp ((2 * t) ^ 2 * Cmom ^ 2 * exp 1))
  let Lder := metric_derivative_cost b r c Clink B c₀ A₀ Ccond
  have hLder : 0 ≤ Lder := by
    have h := (coerciveExpMass_pos (show 0 < c / (2 * (b : ℝ)) by positivity)).le
    have h' := (coerciveExpMass_pos (show 0 < r / 4 / 2 by positivity)).le
    unfold Lder metric_derivative_cost
    positivity
  let Lfine := metric_fine_cost r (E 1)
  have hLfine : 0 ≤ Lfine := by
    have h := (convexExpMass_pos hr).le
    have h' := (convexExpMass_pos (half_pos hr)).le
    unfold Lfine metric_fine_cost E
    positivity
  let Mmean := metric_step_mean_cost b r c Clink B (E 1) (F 1) (F 2) (F (1 / 4))
    Ctune (Cb * K ^ 2) G Chess G
  let Mdecay := metric_decay_cost b r c B * (2 * (1 + 16 * (b : ℝ)))
  let S := 1 + |16 * Lder| + |Mmean| + |Mdecay|
  have hS : 1 ≤ S := by dsimp only [S]; linarith [abs_nonneg (16 * Lder), abs_nonneg Mmean, abs_nonneg Mdecay]
  have hSder : 16 * Lder ≤ S := by
    dsimp only [S]
    linarith [le_abs_self (16 * Lder), abs_nonneg Mmean, abs_nonneg Mdecay]
  have hSmean : Mmean ≤ S := by
    dsimp only [S]
    linarith [abs_nonneg (16 * Lder), le_abs_self Mmean, abs_nonneg Mdecay]
  have hSdecay : Mdecay ≤ S := by
    dsimp only [S]
    linarith [abs_nonneg (16 * Lder), abs_nonneg Mmean, le_abs_self Mdecay]
  obtain ⟨Cshift, hCshift, hShift⟩ := hShift (3 * S) (by linarith only [hS])
  let Dshift := max Cshift (Cshift * Ctune)
  let Dfloor := Cfloor * Ctune
  let R := max Ctune (Ctune / cTune)
  have hR : 0 ≤ R := hCtune.le.trans (le_max_left _ _)
  let Z := S ^ 3 * Ctune +
    (2 * convexExpMass r * S ^ 2 * R) * (E 1 * convexExpMass r * convexExpMass (r / 2)) *
      coerciveExpMass (r / 2)
  have hZ : 0 ≤ Z := by
    have h := (convexExpMass_pos hr).le
    have h' := (convexExpMass_pos (half_pos hr)).le
    have h'' := (coerciveExpMass_pos (half_pos hr)).le
    unfold Z E
    positivity
  let a := max (Dfloor * R + 1) (Dshift * R)
  let Cpos := max a (Dshift + Z + (2 * (b : ℝ)) * cFloor⁻¹ * √(Cfloor + a))
  have hCpos : 0 < Cpos := by
    have hh : (1 : ℝ) ≤ Dfloor * R + 1 := le_add_of_nonneg_left (by unfold Dfloor; positivity)
    exact zero_lt_one.trans_le (hh.trans ((le_max_left _ _).trans (le_max_left _ _)))
  let Cfinal := max (2 * Cpos) (max (Dfloor * R + 1)
    (2 * (Cbar / 32) + (Cbar / 32) ^ 2 + (1 + Cbar / 32) ^ 2 * Cpos))
  refine ⟨Cfinal, (by positivity : 0 < 2 * Cpos).trans_le (le_max_left ..), ?_⟩
  have hsmall := metric_eventually_induction_small (A := K) (S := S) (B := Lfine)
    (D := Lder) (L := Ctune) (ε := ε₀) (ρ := Cbar) (zero_lt_one.trans_le hS) hε₀
    hLfine hLder hCtune.le
  filter_upwards [hMom, hHess, hLink, hTune, hsmall,
    metric_eventually_linear_small 1 (1 / 2) (by norm_num)] with g hMom hHess hLink hTune hsmall hhalf
  obtain ⟨hg, hg', hε, hε', hmassSmall, hgsmall⟩ := hsmall
  have hεc := hε.trans (min_le_left εcond εshift)
  have hεs := hε.trans (min_le_right εcond εshift)
  intro T M hM
  let C := depthChain b Q M (T.lam M) g
  let gm := T.coup M
  let t j := schedAt b M θ j
  let ε := K * √(2 * g)
  let stop := Stop.last b θ M hM hb₃ hodd hratio.1
  obtain ⟨α, β, hα, hβ, hUnique, hInfo⟩ := (hTune M stop).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm', hCoords⟩ := hUnique.exists_isFlowCoords
  have hEq := metric_tuned_coordinates D T M hM stop rfl rfl hα hβ hUnique ν rem gm' hCoords
  have hInfo := hInfo ν rem gm' hCoords
  have hEven (j : ℕ) : Even (C.side j) := hratio.2.2.1.mul_right _
  have hRaw (j : ℕ) (hj : j ≤ M) := hInfo.2.2.2.2 j hj
  have hWindow (j : ℕ) (hj : j ≤ M) :
      MetricWindowLevel cst b j (C.side j) (C.H j) (T.nu M j) (t j) K g (gm j) Ctune := by
    have hw := (hInfo.1 j hj).2.2.2 (T.lam M) ⟨hα, hβ⟩
    have hh := hRaw j hj
    rw [(hEq j hj).1, (hEq j hj).2] at hw hh
    exact metric_window_level (zero_le_one.trans hK) hΛ' hς.le hε'
      ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1⟩ hw.2.1 hh.1 hh.2.1
  have hCoupling : ∀ j ≤ M, cTune / (g⁻¹ + (j : ℝ)) ≤ gm j ∧ gm j ≤ Ctune / (g⁻¹ + (j : ℝ)) := by
    intro j hj
    have hh := hRaw j hj
    rw [(hEq j hj).2] at hh
    exact ⟨hh.2.2.2.1, hh.2.2.2.2.1⟩
  have hSums (i : ℕ) (hi : i ≤ M) : ∑ l ∈ Icc i M, gm l ^ 2 ≤ Ctune * gm i := by
    have hh := (hRaw i hi).2.2.2.2.2.1
    rw [(hEq i hi).2] at hh
    refine le_trans (le_of_eq ?_) hh
    exact sum_congr rfl fun l hl => congrArg (· ^ 2) (hEq l (mem_Icc.mp hl).2).2.symm
  have hAdj (j : ℕ) (hj : j < M) : gm j ≤ 2 * gm (j + 1) := by
    have hh := ((hRaw j hj.le).2.2.2.2.2.2 hj).1
    rw [(hEq j hj.le).2, (hEq (j + 1) (by omega)).2] at hh
    exact metric_adjacent_coupling (hWindow j hj.le).coupling.1
      (hgsmall _ (hWindow j hj.le).coupling.2).2.2.2.1 hh
  obtain ⟨hProb, hS3⟩ := hMom T M hM
  have hExp (j : ℕ) (hj : j ≤ M) (u : TorusSite (C.side j)) (p : ℝ) :=
    @metric_level_exponential_moments b Q M _ _ Cmom (T.lam M) g hCmom hS3 j hj (hProb j hj) u p
  intro Ch J hJ
  dsimp only [Ch] at J hJ ⊢
  have hNative (j : ℕ) (hj : j < M) :
      MetricWindowLevel cst b j (b * C.side (j + 1)) (C.stepEnergy j hj)
        (T.nu M j) (t j) K g (gm j) Ctune := by
    rw [oneLink_chain_step, stepEnergy_eq _ _ _ _ _ _ hj]
    exact metric_window_transport _ (hWindow j hj.le)
  have htSmall (j : ℕ) (hj : j < M) : t j ≤ θ / (b : ℝ) ^ 2 := metric_sched_small hθ.1 hj
  have hMixture (j : ℕ) (hj : j < M) :
      IsMixture cst b j (b * C.side (j + 1)) εcond (C.stepEnergy j hj) :=
    shift_mixture_self hεc (metric_window_step (hNative j hj) (htSmall j hj))
  let cH := cMix * ((b : ℝ) ^ 2)⁻¹
  have hcH : 0 < cH := by unfold cH; positivity
  have hNativeRegular (j : ℕ) (hj : j < M) :
      HasBoundedHigherDerivs (C.stepEnergy j hj) ∧ ∀ s : TorusField (C.side (j + 1)),
        HessianGE cH (conditionalPotential b (C.stepEnergy j hj) s) := by
    have hh := hMix θ hθ Λ' ς hodd (C.side (j + 1)) (hEven (j + 1)) j _ (hMixture j hj)
    exact ⟨hh.1, shift_mixture_hessianGE hcMix hc₀.le hζ.le hh.1 hh.2⟩
  have hPos : ∀ e d, 0 < e → ∀ (hn : e + (d + 1) ≤ M + 1)
      (φ v : TorusField (C.side (e + d))),
      0 ≤ v ⬝ᵥ (hessian (C.H (e + d)) φ *ᵥ v) + Cpos * extCoupling g gm e * (∑ x, v x ^ 2) ∧
        ENNReal.ofReal ((C.extEll e / C.extEll (e + (d + 1))) ^ 2) *
          C.transferSq J e (d + 1) hn v φ ≤ ENNReal.ofReal ((∑ x, v x ^ 2) +
          Cpos * √(∑ x, v x ^ 2) *
            √(v ⬝ᵥ (hessian (C.H (e + d)) φ *ᵥ v) + Cpos * extCoupling g gm e * ∑ x, v x ^ 2)) := by
    intro e d he hn φ v
    let n := d + 1
    let m := e + d
    have hm : m ≤ M := by dsimp [m]; omega
    let H := transferReverseEnergy C e n he hn
    let Jrev := transferReverseLink C J e n he hn
    let QS := metricTransportForm n H Jrev
    have hQS := metric_transportForm_spec n H Jrev
    have hJrev := transferReverseLink_isChainTransfer C J hJ e n he hn
    have hH : ∀ l < n, HasBoundedHigherDerivs (H (l + 1)) ∧
        ∀ s : TorusField (chainSide b (C.extSide (e + n)) l),
          HessianGE cH (conditionalPotential b (H (l + 1)) s) := by
      intro l hl
      let j := e + (n - (l + 1)) - 1
      have hj : e + (n - (l + 1)) = j + 1 := by dsimp [j]; omega
      have hs := metric_reverse_side C e n l (j + 1) he hn hl.le (by omega)
      change HasBoundedHigherDerivs (transferReverseEnergy C e n he hn (l + 1)) ∧
        ∀ s : TorusField (chainSide b (C.extSide (e + n)) l),
          HessianGE cH (conditionalPotential b (transferReverseEnergy C e n he hn (l + 1)) s)
      rw [metric_reverse_energy_step C e n l j he hn hl hj hs]
      exact metric_conditional_regular_transport hs (hNativeRegular j (by omega))
    obtain ⟨hDomain, hReg, hInt⟩ := h15 b (C.extSide (e + n)) n H Jrev QS cH hcH hH hJrev hQS
    have hQpos := metric_transport_positive H Jrev QS hQS hInt
    have hiM : e - 1 ≤ M := by omega
    have hiCoupling := (hWindow (e - 1) hiM).coupling
    have hProbInit := metric_reverse_prob C e n n (e - 1) he hn le_rfl (by omega) (hProb _ hiM)
    have hInd := metric_reverse_induction C J e n he hn QS hQS r S hS gm hiCoupling.1.le hProbInit
    specialize hInd (fun l hl j hj hs hOld => by
      clear * - h10 h16 h21 C J hJ e n he hn QS hQS r S gm hS hSmean hSdecay hSder
        l hl j hj hs hOld hNativeRegular hNative b hEven hRef hb₃ hodd hθ htSmall
        hKref Kref cref c clink hcR hcL hClink Clink B hB hLink T M hM hCond θ Λ' ς hMixture
        Q bpos hProb h19 g hg hExp E F Chess hChess t hHess Ctune hCtune hrϱ hBounds Cb hCb K
        hInt hRefForms hSchurRef hL hLb G hG hgsmall hSums hiM hiCoupling hAdj
        hbR hcH hr hrc hc₀ hcc cH c₀ Ccond A₀ hCcond hA₀ hA₀' hcondsmall hgauss hBK hReg hQpos
      have hjM : j < M := by omega
      have hin : e - 1 ≤ j := by omega
      let W := C.stepEnergy j hjM
      let Jl := metric_native_link C J j hjM
      let Q₀ := metric_native_form (congrArg (C.b * ·) hs) (QS (l + 1))
      let Q₁ := metric_native_form hs (QS l)
      let E₀ := gibbsLaw W
      let E₁ := gibbsLaw (C.H (j + 1))
      have hW := hNativeRegular j hjM
      have hw := hNative j hjM
      have hjt : (b : ℝ) ^ 2 * t j ≤ 1 := by
        have hh := (le_div_iff₀ (show 0 < (b : ℝ) ^ 2 by positivity)).mp (htSmall j hjM)
        linarith only [hh, hθ.2]
      have ht₁ : t j ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨hw.base.2.1.1, hw.base.2.1.2.trans (by linarith only [hθ.2])⟩
      have hνpos : 0 < T.nu M j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hw.base.1.1
      let J₀ := refJ C.b j (C.side (j + 1)) (T.nu M j) (t j)
      let P := (refCov C.b j (C.b * C.side (j + 1)) (T.nu M j) (t j))⁻¹
      have hP₀ : ∀ x y, |J₀ x y| ≤ (Kref / b) * exp (-c * torusDist x (scaleSite b y) / b) := by
        intro x y
        have hh := hRef b (C.side (j + 1)) hb₃ hodd (hEven (j + 1)) j _ _ hw.base.1 ht₁.1 hjt x y
        have hle : |J₀ x y| ≤ Kref / b * exp (-cref * torusDist x (scaleSite b y) / b) :=
          (le_add_of_nonneg_right (by positivity :
            0 ≤ (b : ℝ) * ∑ k : Fin 4, |J₀ (x + unitSite k) y - J₀ x y|)).trans hh
        exact hle.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hcR)
            (coercive_dist_nonneg ..)) (Nat.cast_nonneg b))) (by positivity))
      have hJl := metric_native_link_spec C J hJ j hjM
      have hProfile : MetricLinkProfiles J₀ Jl W c (Clink * gm j) B := by
        apply metric_link_profiles_mono hcL (mul_nonneg hClink.le hw.coupling.1.le) hB
        have hh := hLink T M hM j hjM Jl hJl
        exact ⟨fun s f x y => ((hh s x x y y).1 f).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_nonneg _)),
          fun s x y => (hh s x x y y).2.1,
          fun s u x y => (hh s x u y y).2.2.1,
          fun s v x y => (hh s x x y v).2.2.2⟩
      have hcond (s : TorusField (C.side (j + 1))) :=
        hCond θ hθ Λ' ς hodd (C.side (j + 1)) (hEven (j + 1)) j W (hMixture j hjM) s
      have hD0 := oneLink_fderiv_even (hW.1.contDiff.differentiable (by simp)) (hw.common.2.1.2.1)
      have hVm := hW.1.contDiff.continuous.measurable
      have hWeq : W = transportEnergy (C.side_step j hjM) (C.H j) := by
        exact (oneLink_chain_step b Q M (T.lam M) g j hjM).trans (stepEnergy_eq _ _ _ _ _ _ hjM)
      let : IsProbabilityMeasure E₁ := hProb (j + 1) (by omega)
      let : IsProbabilityMeasure E₀ := by
        have hcast {N N' : ℕ} [NeZero N] [NeZero N'] (p : N = N')
            (V : TorusField N → ℝ) (hv : IsProbabilityMeasure (gibbsLaw V)) :
            IsProbabilityMeasure (gibbsLaw (transportEnergy p V)) := by
          subst N'
          exact hv
        change IsProbabilityMeasure (gibbsLaw W)
        rw [hWeq]
        exact hcast _ _ (hProb j hjM.le)
      have hcons := h19 b Q M (T.lam M) g hg (j + 1) (Nat.succ_le_of_lt hjM)
      have hMarg := (metric_joint_native_marginals C j hjM hVm (fun s => (hcond s).2.1)
        (hProb (j + 1) (Nat.succ_le_of_lt hjM)) hcons).1
      have hExpW (p : ℝ) : ∀ u : TorusSite (C.b * C.side (j + 1)),
          (Integrable (fun φ => exp (p * |φ u|)) E₀ ∧ ∫ φ, exp (p * |φ u|) ∂E₀ ≤ E p) ∧
          MemLp (fun φ => exp (p * |φ u|)) 2 E₀ ∧ lpNorm (fun φ => exp (p * |φ u|)) 2 E₀ ≤ F p := by
        have hh := metric_site_moments_transport (C.side_step j hjM) (C.H j) p (E p) (F p)
          (fun u => hExp j hjM.le u p)
        rw [← hWeq] at hh
        exact hh
      have hExp₄ (u : TorusSite (C.side (j + 1))) :
          MemLp (fun φ => exp |φ u / 4|) 2 E₁ ∧ lpNorm (fun φ => exp |φ u / 4|) 2 E₁ ≤ F (1 / 4) := by
        have hh : MemLp (fun φ => exp ((1 / 4 : ℝ) * |φ u|)) 2 E₁ ∧
            lpNorm (fun φ => exp ((1 / 4 : ℝ) * |φ u|)) 2 E₁ ≤ F (1 / 4) :=
          (hExp (j + 1) (Nat.succ_le_of_lt hjM) u (1 / 4)).2
        simpa only [one_div, inv_mul_eq_div, abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using hh
      have hMeanH : MetricBilinearBound
          (Matrix.of (fun x z => ∫ φ, hessian W φ x z ∂E₀) - P) (Chess * gm j ^ 2) := by
        have hh := metric_quadratic_hessian_transport (b := C.b) (C.side_step j hjM)
          j (T.nu M j) (t j) (Chess * gm j ^ 2) (C.H j) (hHess T M hM j hjM.le)
        rw [← hWeq] at hh
        exact metric_mean_hessian_bilinear j hνpos ht₁.1 (mul_nonneg hChess.le (sq_nonneg _))
          hW.1.contDiff E₀ hh
      have hSharp₀ (x y) : |hessian W 0 x y - P x y| ≤ Ctune * gm j * env r 1 ![x, y] :=
        (hw.precision x y).trans (mul_le_mul_of_nonneg_left (metric_env_antitone hrϱ _)
          (mul_nonneg hCtune.le hw.coupling.1.le))
      have hSharp₁ (φ xs) : |derivEntry 3 W φ xs| ≤ (Cb * K ^ 2 * gm j) * envGrowth r 1 xs φ := by
        have hh := (hBounds (b * C.side (j + 1)) ((hEven (j + 1)).mul_left b)
          j _ W hw.admissible _ hw.base.1 _ hw.base.2.1 _ (mul_nonneg hCtune.le hw.coupling.1.le)
          hw.precision φ).2.2.2.2.2.2.2.1 xs
        rw [mul_pow, sq_sqrt hw.coupling.1.le, ← mul_assoc Cb] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          (envGrowth_antitone_rate hrϱ (w := 1) (fun _ => by simp) xs φ)
          (mul_nonneg (mul_nonneg hCb.le (sq_nonneg K)) hw.coupling.1.le))
      have hRec (s x y) := (metric_reverse_form_step_native C J e n l j he hn hl hj hs QS hQS
        (hInt l hl) s x y).2
      have hForms := hRefForms b (C.side (j + 1)) hb₃ hodd (hEven (j + 1)) j _ _ hw.base.1 ht₁.1 hjt
      have hSch := hSchurRef (C.side (j + 1)) (hEven (j + 1)) j _ _ hw.base.1 ht₁
      have hAlg := metric_reference_algebra (b := C.b) (N := C.side (j + 1)) j hνpos ht₁.1
      have hGsmall := hgsmall (gm j) hw.coupling.2
      have hSum := metric_sum_couplings (j := j + 1) (by omega : j + 1 ≤ M) gm (hSums _ hiM)
      rw [← metric_sum_couplings_succ hin] at hSum ⊢
      have hSum' := (mul_le_mul_of_nonneg_left hSum (show 0 ≤ S ^ 3 by positivity)).trans
        (hgsmall (gm (e - 1)) hiCoupling.2).2.2.2.2
      have hh := metric_native_induction_step (μ := E₁) (ν := E₀) h10 h16 h21 hVm hW.1 hcH hr hrc hbR hClink.le hB hKref.le hS
        (show 0 ≤ E 1 by unfold E; positivity) (show 0 ≤ F 1 by unfold F; positivity)
        (show 0 ≤ F 2 by unfold F; positivity) (show 0 ≤ F (1 / 4) by unfold F; positivity)
        hCtune.le (by positivity : 0 ≤ Cb * K ^ 2) hw.coupling.1.le
        (sum_nonneg fun _ _ => sq_nonneg _) hc₀ hcc hCcond.le hA₀ hA₀' hcondsmall hgauss hSder
        hGsmall.2.2.1 (hAdj j hjM) (by linarith only [hSum']) hGsmall.1 hSmean hSdecay
        hW.2 (fun s => (hcond s).1) hMarg J₀ Jl hJl hProfile hP₀ hBK Q₀ Q₁ hRec hOld
        (metric_regular_form_transport _ _ (hReg (l + 1) (by omega)))
        (metric_native_form_positive _ _ (hQpos (l + 1) (by omega)))
        (metric_native_form_positive _ _ (hQpos l hl.le))
        (fun u => by simpa only [one_mul] using (hExpW 1 u).1)
        (fun u => by simpa only [one_mul] using (hExpW 1 u).2)
        (fun u => (hExpW 2 u).2) hExp₄
        (fun s => (hcond s).2.2.2.2.2 hD0) (fun s => (hcond s).2.2.2.2.1)
        P hSharp₀ hSharp₁ hG.le hChess.le hG.le hAlg.2.1 hAlg.2.2 hSch.1 hMeanH hSch.2
        hL.le hLb hForms.1 hForms.2
      exact hh)
    have hFlow (l : ℕ) (hl : l < n) := metric_reverse_rg_step (b := b) (Q := Q) (M := M)
      (T.lam M) g e n l he hn hl
    have hWinRev (l : ℕ) (hl : l ≤ n) :
        MetricWindowLevel cst b (m - l) (chainSide b (C.extSide (e + n)) l) (H l)
          (T.nu M (m - l)) (t (m - l)) K g (gm (m - l)) Ctune :=
      metric_reverse_window C e n l (m - l) he hn hl (by dsimp [m, n] at *; omega)
        (hWindow _ (by omega))
    obtain ⟨weights, hwAdm, hwMode⟩ := hWeights hodd (C.extSide (e + n)) (hEven m)
      m n (by dsimp [m, n]; omega) ε H hεs (hWinRev n le_rfl).common
      (fun l hl => metric_window_step (hWinRev (l + 1) (by omega)) (htSmall _ (by dsimp [m, n] at *; omega)))
      (fun l hl => ⟨_, _, (hWinRev l hl.le).base⟩) hFlow
    have hGrowth (l : ℕ) (hl : l ≤ n) :
        (∀ φ x y, |QS l φ x y| ≤ (3 * S) * envGrowth (r / 4) 1 ![x, y] φ) ∧
        ∀ φ u x y, |sitePartial u (fun w => QS l w x y) φ| ≤
          (3 * S) * envGrowth (r / 4) 1 ![u, x, y] φ := by
      let j := m - l
      have hj : e + (n - l) = j + 1 := by dsimp [j, m, n] at *; omega
      let : IsProbabilityMeasure (gibbsLaw (H l)) :=
        metric_reverse_prob C e n l j he hn hl hj (hProb _ (by omega))
      have h := hInd l hl
      rw [show e + (n - l) - 1 = j by omega] at h
      have hsm := hgsmall (gm j) (hWindow j (by omega)).coupling.2
      obtain ⟨_, _, hD⟩ := hReg l hl
      have hEx := metric_reverse_moments C e n l j he hn hl hj 1 (E 1) (F 1)
        (fun u => hExp j (by omega) u 1)
      exact metric_shift_growth hr (zero_le_one.trans hS) (hWindow j (by omega)).coupling.1.le
        (show 0 ≤ E 1 by unfold E; positivity) hsm.1 hsm.2.1 (QS l) h
        (fun x y => (hD x y).1.differentiable (by norm_num))
        (fun u => by simpa only [one_mul] using (hEx u).1)
    have hTop := hWinRev 0 (Nat.zero_le _)
    have hHtop : H 0 = C.H m :=
      (metric_reverse_energy_top C e n he hn).trans (by rfl)
    have hshift := (hShift hodd (C.extSide (e + n)) (hEven m) m n (by dsimp [m, n]; omega)
      ε H hεs hTop.common
      (fun l hl => ⟨metric_window_step (hWinRev (l + 1) (by omega))
        (htSmall _ (by dsimp [m, n] at *; omega)), hDomain l hl, 0,
        fun s => (congrFun (hFlow l hl) s).trans (add_zero _).symm⟩) weights hwAdm hwMode Jrev QS hJrev hQS
      (fun l hl => (hGrowth l hl).1) (fun l hl => (hGrowth l hl).2)
      (Ctune * gm m) (mul_nonneg hCtune.le (hWindow m hm).coupling.1.le)
      ⟨T.nu M m, hTop.base.1, t m, hTop.base.2.1, hTop.precision⟩).2 φ
    have hshift' := metric_shift_scale hCshift.le (hWindow m hm).coupling.1.le
      (hessian (H 0) φ) (QS 0 φ) (QS 0 0) hshift.2
    rw [hHtop] at hshift'
    have hTop0 := hInd 0 (Nat.zero_le _)
    change TransferInduction (gibbsLaw (H 0)) (QS 0) _ _ _ (gm m)
      (∑ l ∈ Ico (e - 1) m, gm l ^ 2) at hTop0
    have hSum := metric_sum_couplings hm gm (hSums _ hiM)
    have hSum' := (mul_le_mul_of_nonneg_left hSum (show 0 ≤ S ^ 3 by positivity)).trans
      (hgsmall (gm (e - 1)) hiCoupling.2).2.2.2.2
    have hh := metric_tuned_coupling_comparison hg hcTune hCtune M gm hCoupling e m (by dsimp [m]; omega) hm
    have hcompare : gm m ≤ R * gm (e - 1) := by cases e <;> first | omega | exact hh.2
    have hTopIdx : e + (n - 0) = m + 1 := by dsimp [n, m]; omega
    let : IsProbabilityMeasure (gibbsLaw (H 0)) :=
      metric_reverse_prob C e n 0 m he hn (Nat.zero_le _) hTopIdx (hProb m hm)
    have hTopExp := metric_reverse_moments C e n 0 m he hn (Nat.zero_le _) hTopIdx 1 (E 1) (F 1)
      (fun u => hExp m hm u 1)
    obtain ⟨_, _, hD⟩ := hReg 0 (Nat.zero_le _)
    have hZero := metric_zero_form_bound h10 (Nat.cast_nonneg b) hr (zero_le_one.trans hS)
      (hWindow m hm).coupling.1.le (show 0 ≤ E 1 by unfold E; positivity)
      hcompare hSum hSum' (QS 0) hTop0 (fun x y => (hD x y).1.differentiable (by norm_num))
      (fun u => by simpa only [one_mul] using (hTopExp u).1.1)
      (fun u => by simpa only [one_mul] using (hTopExp u).1.2)
    have hEnd := hBounds (C.side m) (hEven m) m _ (C.H m) (hWindow m hm).admissible
      _ (hWindow m hm).base.1 _ (hWindow m hm).base.2.1 _
      (mul_nonneg hCtune.le (hWindow m hm).coupling.1.le)
      (hWindow m hm).precision φ
    have hFloorEnd := hEnd.1
    rw [← mul_assoc Cfloor Ctune] at hFloorEnd
    have hh := metric_terminal_transfer C J e n he hn QS hQS hInt hcFloor
      (hWindow m hm).base.2.1.1.le (show 0 ≤ Dfloor from mul_nonneg hCfloor.le hCtune.le)
      hCfloor.le hR (by unfold Dshift; positivity : 0 ≤ Dshift) hZ (by positivity : 0 ≤ 2 * (b : ℝ))
      hiCoupling.1.le (hiCoupling.2.trans (by linarith only [hhalf])) hcompare φ (hessian (C.H m) φ)
      hFloorEnd hEnd.2.1 hZero hshift' v
    cases e with
    | zero => omega
    | succ i => exact hh
  intro e
  cases e with
  | succ i =>
    intro d h φ v
    change i + 1 + (d + 1) ≤ M + 1 at h
    have hh := hPos (i + 1) d (by omega) h φ v
    have hKfinal : Cpos ≤ Cfinal := (by linarith only [hCpos] : Cpos ≤ 2 * Cpos).trans (le_max_left ..)
    have hg₀ := (hWindow i (by omega)).coupling.1.le
    have hn : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hh.1.trans ?_, hh.2.trans (ENNReal.ofReal_le_ofReal (metric_estimate_mono hCpos.le
      hKfinal hg₀ hn))⟩
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKfinal hg₀) hn
  | zero =>
    intro d h φ v
    change 0 + (d + 1) ≤ M + 1 at h
    have hd : d ≤ M := by omega
    have hcoup : gm d ≤ R * g := (metric_tuned_coupling_comparison hg hcTune hCtune M gm hCoupling
      0 d (by omega) hd).2
    have hCfloor' : Dfloor * R + 1 ≤ Cfinal := (le_max_left ..).trans (le_max_right ..)
    apply metric_spin_from_zero C J hJ hg hg' h12 h13 hCpos.le hCbar (hWindow 0 (by omega)).coupling.2
      (metric_tuned_mass_floor D T M hM hθ.1 (by linarith only [hθ.2])) hmassSmall (le_max_left ..)
      ((le_max_right ..).trans (le_max_right ..)) d h φ v
    · intro ψ w
      have hFloor := (hBounds (C.side d) (hEven d) d _ (C.H d) (hWindow d hd).admissible
        _ (hWindow d hd).base.1 _ (hWindow d hd).base.2.1 _
        (mul_nonneg hCtune.le (hWindow d hd).coupling.1.le)
        (hWindow d hd).precision ψ).1
      rw [← mul_assoc Cfloor Ctune] at hFloor
      exact metric_spin_curvature hcFloor.le (hWindow d hd).base.2.1.1.le
        (mul_nonneg hCfloor.le hCtune.le) hg.le hcoup hCfloor' (hessian (C.H d) ψ) hFloor w
    · intro k hk ψ w
      exact (hPos 1 k (by omega) hk ψ w).2

end Phi44.Proofs
