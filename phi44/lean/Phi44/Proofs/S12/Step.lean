module

public import Phi44.Statements.S12.ResponseStep
public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.S1314.TwoGrad.LinkFamily
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.Cubic.FieldMoments
import Phi44.Proofs.S12.Step.Exports
import Phi44.Proofs.S12.Step.RecentResponse
import Phi44.Proofs.S12.Step.Scales
import Phi44.Proofs.S12.Step.Telescope

import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.TransferError
import Phi44.Proofs.S1314.TwoGrad.LagRatios
import Phi44.Proofs.S1314.Cubic.LowRateTerms
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.Cubic.FormIntegration
import Phi44.Proofs.S12.Exist
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S12.Spectral.Response
import Phi44.Proofs.S12.Step.PredictionGradient
import Phi44.Proofs.S12.Step.GradientDifference
import Phi44.Proofs.S12.Step.SpinTransfer
import Phi44.Proofs.S12.Step.SpinVariance
import Phi44.Proofs.S12.Step.SpinFluctuation
import Phi44.Proofs.S12.Step.ScaleError
import Phi44.Proofs.S12.Step.Orthogonality
import Phi44.Proofs.S12.Step.PredictionSector
import Phi44.Proofs.S12.Step.Duality
import Phi44.Proofs.S12.Step.BlockSymbol
import Phi44.Proofs.S12.Step.TestCombination
import Phi44.Proofs.S12.Step.PairingLinear
import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! Theorem 12.9, one step of the response, paper lines 4358–4409. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

open S12Step

theorem responseStep_of (h1 : TestedEquation.Stmt) (h2 : TransferOfGradients.Stmt)
    (h3 : AveragedGradients.Stmt) (h4 : ResponseComparison.Stmt) (h5 : ResponseIdentities.Stmt)
    (h6 : SourceResolvent.Stmt) (h7 : FormResolvent.ExistsUnique.Stmt) (h8 : FlowExports.Stmt)
    (h9 : TunedMass.Stmt) (h10 : ChainConsistency.Stmt) (h11 : ChainDomination.Stmt)
    (h12 : FlowDomain.Stmt) (h13 : TransferMatrix.ExistsUnique.Stmt) (h14 : SpinPotential.Regular.Stmt) :
    ResponseStep.Stmt := by
  have hLink := TwoGrad.tuned_link_family h9 boundsAtEveryField h13 h14
  have hTune := TwoGrad.tuned_inputs h9 h8
  have hExports := tuned_response_exports h8
  have hSmallKap : TunedSetup.Eventually (fun D => 0 < D.kap ∧ D.kap ≤ 1 / 8 ∧ 1 < (D.b : ℝ) ∧ Odd D.b) := by
    unfold TunedSetup.Eventually
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with κ hκ
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
    intro bpos hodd
    exact Eventually.of_forall fun θ Q hQ hr => eventually_const.mpr
      (eventually_const.mpr ⟨hκ.1, hκ.2.le, by exact_mod_cast (show 1 < b by omega), hodd⟩)
  open MobilityAux in
  refine tunedEventually_mono ?_ (tunedEventually_and hSmallKap (tunedEventually_and hLink
    (tunedEventually_and hTune (tunedEventually_and hExports (tunedEventually_and h1
      (tunedEventually_and h2 (tunedEventually_and h3 (tunedEventually_and h4 h6))))))))
  intro D ⟨⟨hκ, hκsmall, hb, ho⟩, hLink, ⟨c, hc, Cc, hCc, _, _, hTune⟩, ⟨Ce, hCe, hExports⟩,
    ⟨Ct, hCt, hTest⟩, ⟨_, _, Ctr, hCtr, hTransfer⟩, ⟨Ca, hCa, hAvg⟩, ⟨_, _, hCompare⟩, hSource⟩
  let b := (D.b : ℝ)
  let q := b ^ D.kap
  have hb₀ : 0 < b := (zero_lt_one : (0 : ℝ) < 1).trans hb
  have hq : 1 < q := Real.one_lt_rpow hb hκ
  let Cα := b ^ 4 * (q ^ 2 / (q ^ 2 - 1))
  let CG := 2 * b ^ 4 * (q / (q - 1))
  have hCα : 0 < Cα := by
    have hh : 1 < q ^ 2 := by nlinarith
    dsimp [Cα]
    exact mul_pos (pow_pos hb₀ _) (div_pos (sq_pos_of_pos (zero_lt_one.trans hq)) (sub_pos.mpr hh))
  have hCG : 0 < CG := by
    dsimp [CG]
    exact mul_pos (by positivity) (div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq))
  -- These constants are fixed before the lag and the bare coupling.
  let V := 2 * (Ctr * CG ^ 2 + 1)
  let E := 1 + Ct + Ct * Ca + Ctr * Ct * (2 : ℝ) ^ (1 / 4 : ℝ) * CG
  let C := Real.sqrt (V + E ^ 2)
  have hV : 0 < V := by dsimp [V]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hC : 0 < C := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hV (sq_nonneg _))
  refine ⟨C, hC, fun lag hlag => ?_⟩
  let ε₁ := (b ^ (lag + 1))⁻¹ ^ 2 / (1 + Cc)
  let ε₂ := (5 * Ce * Ct * Cα * Cc * b ^ (lag + 1) * b ^ (6 * D.kap * lag))⁻¹
  let ε := min ε₁ ε₂
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε : 0 < ε := lt_min hε₁ hε₂
  filter_upwards [hLink, hTune, hExports, hTest, hTransfer, hAvg, hCompare, hSource, Ioo_mem_nhdsGT hε]
    with g hLink hTune hExports hTest hTransfer hAvg hCompare hSource hg
  intro T M hM k A Z G hResp m hm δ hδ hmLag R hR Ch μ σ f Gf hf
  let i := m - 2 * lag
  let j := m - lag
  have hj : j ≤ M := (Nat.sub_le ..).trans hm
  let ν := T.law M j
  let H := flowEnergy D.b D.Q M (T.lam M) g j
  let R' := D.ell i
  have hR' : 0 < R' := pow_pos hb₀ _
  have him : i < m := by dsimp [i]; omega
  have hij : i ≤ j := by dsimp [i, j]; omega
  have hj₀ : 0 < j := by dsimp [j]; omega
  have hiGap : m - i = 2 * lag := by dsimp [i]; omega
  have hjGap : (j : ℝ) - i = lag := by
    have ha : i + lag = j := by dsimp [i, j]; omega
    rw [← ha, Nat.cast_add]
    ring
  obtain ⟨hR₀, hOldRatio, hRatio, hRatioLo, hSqrt⟩ := response_ratios (b := b) hb.le hmLag hR
  have hσ : 0 < σ := div_pos (sq_pos_of_pos (pow_pos hb₀ _)) (sq_pos_of_pos hR₀)
  have hσLo : (b ^ (lag + 1))⁻¹ ^ 2 ≤ σ := by
    rw [← Real.sq_sqrt hσ.le, hSqrt]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hb₀.le _)) hRatioLo 2
  have hσHi : σ ≤ (b ^ lag)⁻¹ ^ 2 := by
    rw [← Real.sq_sqrt hσ.le, hSqrt]
    exact pow_le_pow_left₀ (div_nonneg (pow_nonneg hb₀.le _) hR₀.le) hRatio 2
  have hσ₁ : σ ≤ 1 := hσHi.trans (pow_le_one₀ (inv_nonneg.mpr (pow_nonneg hb₀.le _))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)))
  have hg₀ : 0 < g := hg.1
  have hg₁ := hg.2.trans_le (min_le_left ε₁ ε₂)
  have hgs := (lt_div_iff₀ (show 0 < 1 + Cc by positivity)).mp hg₁
  have hgσ : g ≤ σ := by linarith only [hgs, hσLo, mul_nonneg hCc.le hg₀.le]
  have hγg (l : ℕ) (hl : l ≤ M) : T.coup M l ≤ Cc * g := by
    refine ((hTune T M hM).1 l hl).2.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by
      have hh := inv_anti₀ (inv_pos.mpr hg₀) (le_add_of_nonneg_right (Nat.cast_nonneg l))
      simpa only [inv_inv] using hh) hCc.le
  have hγpos (l : ℕ) (hl : l ≤ M) : 0 < T.coup M l :=
    (div_pos hc (by positivity)).trans_le ((hTune T M hM).1 l hl).1
  have hγσ : T.coup M j ≤ σ := (hγg j hj).trans (by linarith only [hgs, hσLo, hg₀])
  obtain ⟨J, hJ⟩ := hLink T M hM
  obtain ⟨hprob, hMom, hExp⟩ := hExports T M hM
  let : IsProbabilityMeasure (T.gibbs M) := hprob
  let : IsProbabilityMeasure μ := hprob
  let : IsProbabilityMeasure (spinLaw D.b D.Q M (T.lam M) g) := hprob
  let : IsProbabilityMeasure (T.law M j) := (hExp j hj).1
  let p : TorusSite (D.levSide M j) := foldMomentum k
  let Y := wave p
  let LY := generator H Y
  let source := Ch.source k j hj
  obtain ⟨hX, hXpos, _, hsource, _⟩ := hSource T M hM k j hj
  obtain ⟨hY, hYpos, hForce'⟩ := (hExp j hj).2.2.2 p
  obtain ⟨hLY, hForce⟩ := hForce' (hγpos j hj).le (hγσ.trans hσ₁)
  let W := fun r => nonlinearResponse μ (wave k) (Z r)
  let dW := fun r => nonlinearResponseGrad μ (wave k) (Z r) (G r) (waveCoeff k)
  let α := fun r => responseCoeff μ (wave k) (Z r)
  have hComp (r s : ℝ) (hs : 0 < s) (hr : s ≤ r) :=
    (hCompare T M hM k A Z G hResp r s hs hr).2.2
  -- Step 1. Telescope the response between the old and current lengths.
  have hrecent := recent_response T hb hκ k A Z G hX hResp him δ hδ hR
    (fun r s hs hr => ⟨(hComp r s hs hr).1, (hComp r s hs hr).2.1, (hComp r s hs hr).2.2.1⟩)
  have hWeakW (r : ℝ) (hr : 0 < r) : IsWeakGrad μ (W r) (dW r) := by
    change IsWeakGrad μ (fun φ => Z r φ - (α r : ℂ) * wave k φ)
      (fun φ x => G r φ x - (α r : ℂ) * waveCoeff k x)
    simpa only [one_mul, neg_mul, sub_eq_add_neg] using
      TwoGrad.weakGrad_lincomb (hResp r hr).2.1 (S12Exist.waveWeakGrad hX) 1 (-(α r : ℂ))
  let F := W R - W R'
  let GF := fun φ x => dW R φ x - dW R' φ x
  have hWeakF : IsWeakGrad μ F GF := by
    change IsWeakGrad μ (fun φ => W R φ - W R' φ) GF
    simpa only [GF, one_mul, neg_one_mul, sub_eq_add_neg] using
      TwoGrad.weakGrad_lincomb (hWeakW R hR₀) (hWeakW R' hR') 1 (-1)
  let s := b ^ (2 * D.kap * lag) * δ m
  let d := b ^ (-(2 * D.kap * lag)) * δ m
  have hd : 0 ≤ d := mul_nonneg (Real.rpow_nonneg hb₀.le _) (hδ.2.1 m le_rfl).1.le
  have hs : 0 ≤ s := mul_nonneg (Real.rpow_nonneg hb₀.le _) (hδ.2.1 m le_rfl).1.le
  have hqp : q ^ (m - i) = b ^ (2 * D.kap * lag) := by
    rw [hiGap, ← Real.rpow_natCast, ← Real.rpow_mul hb₀.le]
    congr 1
    push_cast
    ring
  have hsq' : s = q ^ (m - i) * δ m := congrArg (· * δ m) hqp.symm
  have hOld : Real.sqrt (sqNorm μ (W R')).toReal ≤ s * R' := by
    rw [hsq']
    exact hrecent.1
  have hα : 0 ≤ α R - α R' ∧ α R - α R' ≤ Cα * s ^ 2 := by
    rw [hsq']
    exact hrecent.2.1
  have hGF : Real.sqrt (sqNormField μ GF).toReal ≤ CG * s := by
    rw [hsq']
    exact hrecent.2.2
  clear_value Cα CG
  obtain ⟨hBeat, hAvgRate, hExp₁, hExp₂⟩ := decay_beats_growth hb.le hκsmall lag
  have hdecay : s * b ^ (-(lag : ℝ) / 2) ≤ d := by
    have hh := mul_le_mul_of_nonneg_right hBeat (hδ.2.1 m le_rfl).1.le
    dsimp [s, d]
    linarith only [show b ^ (2 * D.kap * lag) * δ m * b ^ (-(lag : ℝ) / 2) =
      (b ^ (2 * D.kap * lag) * b ^ (-(lag : ℝ) / 2)) * δ m by ring, hh]
  have hrold : R' / R ≤ b ^ (-(lag : ℝ) / 2) := by
    apply hOldRatio.trans
    have hh := hExp₂
    rw [Real.rpow_neg hb₀.le, show 2 * (lag : ℝ) = ((2 * lag : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hh
    exact hh
  have hrnew : D.ell j / R ≤ b ^ (-(lag : ℝ) / 2) := by
    apply hRatio.trans
    change b ^ (-(lag : ℝ)) ≤ b ^ (-(lag : ℝ) / 2) at hExp₁
    rwa [Real.rpow_neg hb₀.le, Real.rpow_natCast] at hExp₁
  have hOldD : s * R' ≤ R * d := by
    have hh := mul_le_mul_of_nonneg_left hrold hs
    rw [← mul_div_assoc, div_le_iff₀ hR₀] at hh
    exact hh.trans (by rw [mul_comm R]; gcongr)
  have hNewD : D.ell j * s ≤ R * d := by
    have hh := mul_le_mul_of_nonneg_left hrnew hs
    rw [← mul_div_assoc, div_le_iff₀ hR₀] at hh
    rw [mul_comm (D.ell j)]
    exact hh.trans (by rw [mul_comm R]; gcongr)
  have hGFsq : sqNormField μ GF ≤ ENNReal.ofReal ((CG * s) ^ 2) :=
    sq_bound_of_sqrt (TwoGrad.sqNormField_ne_top hWeakF.2.1) hGF
  have hOldsq : sqNorm μ (W R') ≤ ENNReal.ofReal ((s * R') ^ 2) :=
    sq_bound_of_sqrt (TwoGrad.scalar_sqNorm_ne_top (hWeakW R' hR').1) hOld
  -- Step 2. Integrate (T2) for the recent part and bound the old variance by its second moment.
  let Vs := fun r : TorusField (Ch.side 0) → ℂ =>
    ∫⁻ ψ, ∫⁻ φ, ‖r φ - Ch.spinsTo j hj r ψ‖ₑ ^ 2 ∂Ch.spinsLawGiven j hj ψ ∂ν
  have hvarF : Vs F ≤ ENNReal.ofReal (Ctr * (D.ell j) ^ 2) * sqNormField μ GF := by
    refine spin_transfer_variance h12 h10 hg₀ j hj F GF hWeakF _ (fun ψ => ?_)
    have hv := (hTransfer T M hM J hJ 0 j (by omega)).2.2 F GF hWeakF ψ
    have he : (Ch.extEll 0 / Ch.extEll (0 + (j + 1)))⁻¹ = D.ell j := by
      rw [Nat.zero_add]
      change (1 / D.ell j)⁻¹ = D.ell j
      rw [one_div, inv_inv]
    change Ch.condVarUp 0 (j + 1) _ F ψ ≤ ENNReal.ofReal (Ctr *
      (Ch.extEll 0 / Ch.extEll (0 + (j + 1)))⁻¹ ^ 2) * Ch.condSqUp 0 (j + 1) _ _ ψ at hv
    exact hv.trans_eq (congrArg (fun a => ENNReal.ofReal (Ctr * a ^ 2) * Ch.condSqUp 0 (j + 1) _ _ ψ) he)
  have hvarW : Vs (W R) ≤ 2 * Vs F + 2 * sqNorm μ (W R') := by
    have hh := spins_variance_comparison h12 h10 h11 hg₀ j hj F (W R') hWeakF.1 (hWeakW R' hR').1
    have he : F + W R' = W R := sub_add_cancel _ _
    exact he ▸ hh
  have hvar : Vs (W R) ≤ ENNReal.ofReal (V * (R * d) ^ 2) := by
    have hF' : Vs F ≤ ENNReal.ofReal (Ctr * (CG * (R * d)) ^ 2) := by
      refine (hvarF.trans (mul_le_mul' le_rfl hGFsq)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left hNewD hCG.le
      have hh' := pow_le_pow_left₀ (mul_nonneg hCG.le (mul_nonneg (pow_nonneg hb₀.le j) hs)) hh 2
      calc
        _ = Ctr * (CG * (D.ell j * s)) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh' hCtr.le
    have hO' : sqNorm μ (W R') ≤ ENNReal.ofReal ((R * d) ^ 2) :=
      hOldsq.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hs hR'.le) hOldD 2))
    refine hvarW.trans ((add_le_add (mul_le_mul' le_rfl hF') (mul_le_mul' le_rfl hO')).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [V]
    ring
  have hSpinSite (x : TorusSite (D.side M)) : MemLp (fun φ => (φ x : ℂ)) 2 μ := by
    change TorusSite (levelSide D.Q D.b M 0) at x
    refine Complex.ofRealCLM.comp_memLp' (f := fun φ : TorusField (levelSide D.Q D.b M 0) => φ x) ?_
    have hm : AEStronglyMeasurable (fun φ : TorusField (D.side M) => φ x) μ :=
      (measurable_pi_apply x).aestronglyMeasurable
    change eLpNorm (fun φ => φ x) 2 μ < ∞
    have he := eLpNorm_eq_lintegral_rpow_enorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hm
    exact he.trans_lt (by
      norm_num only [ENNReal.toReal_ofNat]
      exact ((hMom 2 le_rfl).2 x).trans_lt ENNReal.ofReal_lt_top)
  have hper (r : ℝ) (hr : 0 < r) := (h5 (D.side M) (T.lam M) g hg₀ k A Z G hResp r hr).2.1
  have hWsec : InSector μ k (W R) :=
    S12Spectral.nonlinearSector (responseFamilyExistsUnique_of h12) (T.lam M) g hg₀ k hResp hR₀
  let P := Ch.spinsTo j hj (W R)
  let P' := Ch.spinsTo j hj (W R')
  have hP : MemLp P 2 ν := (spinsTo_memLp h12 h10 hg₀ j hj (W R) (hWeakW R hR₀).1).1
  have hP' : MemLp P' 2 ν := (spinsTo_memLp h12 h10 hg₀ j hj (W R') (hWeakW R' hR').1).1
  have hPX : MemLp (Ch.spinsTo j hj (wave k)) 2 ν := (spinsTo_memLp h12 h10 hg₀ j hj (wave k) hX).1
  have hP'bd : Real.sqrt (sqNorm ν P').toReal ≤ s * R' := by
    have hh := (spinsTo_memLp h12 h10 hg₀ j hj (W R') (hWeakW R' hR').1).2
    exact (Real.sqrt_le_sqrt (ENNReal.toReal_mono (TwoGrad.scalar_sqNorm_ne_top (hWeakW R' hR').1) hh)).trans hOld
  have hPsec : InSector ν p P := spinsTo_inSector h12 h10 h11 hg₀ j hj
    (fun l hl => (hExp l hl).2.2.1) k (W R) (hWeakW R hR₀).1 hWsec
  have hPorth : l2Inner ν Y P = 0 :=
    spinsTo_wave_orthogonal h12 h10 hg₀ j hj (W R) p (hWeakW R hR₀).1 (hper R hR₀) hSpinSite hY
  let t := Real.sqrt σ
  have htsqrt : t = D.ell j / R := hSqrt
  have ht : 0 < t := Real.sqrt_pos.mpr hσ
  let U := fun φ => W R φ / (R : ℂ)
  let K (ψ : TorusField (Ch.side j)) := (t : ℂ) * f ψ
  let Err (ψ : TorusField (Ch.side j)) := P ψ / (R : ℂ) - K ψ
  have hU : MemLp U 2 μ := by
    simpa only [U, div_eq_mul_inv, mul_comm] using ((hWeakW R hR₀).1.const_mul ((R : ℂ)⁻¹))
  have hfLp : MemLp f 2 ν := hf.2.2.1.1
  have hf' : IsFormResolvent ν (sectorPerp ν p) σ source f Gf := hf
  have hK : MemLp K 2 ν := hfLp.const_mul _
  have hErr : MemLp Err 2 ν := by
    change MemLp (fun ψ => P ψ / (R : ℂ) - K ψ) 2 ν
    rw [show (fun ψ => P ψ / (R : ℂ) - K ψ) = (fun ψ => (R : ℂ)⁻¹ * P ψ) - K from
      funext fun _ => by simp only [Pi.sub_apply, div_eq_mul_inv, mul_comm]]
    exact (hP.const_mul _).sub hK
  have hErrDef : Err = fun ψ => (R : ℂ)⁻¹ * P ψ + (-(t : ℂ)) * f ψ := by
    funext ψ
    simp only [Err, K, div_eq_mul_inv, neg_mul, sub_eq_add_neg, mul_comm (P ψ)]
  have hErrS : Err ∈ sectorPerp ν p :=
    hErrDef.symm ▸ sectorPerp_lincomb ⟨hY, hP, hPsec, hPorth⟩ hf'.2.1 _ _
  have hScoreIn (n : ℕ) (hn : n < M) : ∃ A : ℝ≥0∞, A < ∞ ∧
      (∀ F G, IsWeakGrad (Ch.extLaw (n + 1)) F G → ∀ ψ,
        Ch.condVarUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega) F ψ ≤
          A * Ch.condSqUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega)
            (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ) ∧
      (∀ x : TorusSite (Ch.side n), MemLp (fun φ => (φ x : ℂ)) 2 (Ch.extLaw (n + 1))) := by
    let Aₙ := ENNReal.ofReal (Ctr * (Ch.extEll (n + 1) / Ch.extEll (n + 1 + (0 + 1)))⁻¹ ^ 2)
    refine ⟨Aₙ, ENNReal.ofReal_lt_top, ?_, ?_⟩
    · exact (hTransfer T M hM J hJ (n + 1) 0 (by omega)).2.2
    · intro x
      let : IsProbabilityMeasure (levelLaw D.b D.Q M (T.lam M) g n) := (hExp n hn.le).1
      exact Complex.ofRealCLM.comp_memLp' (cubic_levelLaw_all_moments hMom n hn.le x 2)
  have hGradP (r : ℝ) (hr : 0 < r) :=
    spinsTo_gradient_of_positive h12 h10 h11 hg₀ j hj hj₀ hScoreIn (W r) (hWeakW r hr).1
  have hDdif (r : ℝ) (hr : 0 < r) :=
    gradDifference_memLp h12 h10 hg₀ j hj (W r) (dW r) (hWeakW r hr).2.1 (hGradP r hr).2
  have hGradSub := gradDifference_sub h12 h10 h11 hg₀ j hj
    (W R) (W R') (dW R) (dW R') (hWeakW R hR₀) (hWeakW R' hR') (hGradP R hR₀).1 (hGradP R' hR').1
  let B : ℂ := blockSymbol (D.ell j) k
  have hB : ‖B‖ ≤ 1 := by
    change ‖((blockSymbol (D.ell j) k : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [TunedSetup.ell, Nat.cast_pow] using blockSymbol_abs_le_one (D.b ^ j) k
  let XP := fun ψ => ((D.ell j / (sqNorm μ (wave k)).toReal : ℝ) : ℂ) * Ch.spinsTo j hj (wave k) ψ
  have hXP : MemLp XP 2 ν := hPX.const_mul _
  let Mavg := Ch.spinsToField j hj fun φ y =>
    ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * (G R' φ x - waveCoeff k x)
  have hGavg (x) : MemLp (fun φ => G R' φ x - waveCoeff k x) 2 μ :=
    ((hResp R' hR').2.1.2.1 x).sub (memLp_const _)
  have hMavg (y) : MemLp (fun ψ => Mavg ψ y) 2 ν := (spinsTo_memLp h12 h10 hg₀ j hj _
    (memLp_finsetSum _ fun x _ => (hGavg x).const_mul _)).1
  have hAvgbd : Real.sqrt (sqNormField ν Mavg).toReal ≤ Ca * d := by
    have h1 := (hAvg T M hM k A Z G hResp m δ hδ i him.le j hij hj).1
    have h2 := cubic_spinsTo_block_after_average h10 D.b D.Q M ho (T.lam M) g hg₀ j hj _ hGavg
    have hδi := recent_size_sums hq δ him.le (fun l hl => (hδ.2.1 l hl).1.le)
      (fun l hl => (hδ.2.2.2 l hl).1)
    have hδis : δ i ≤ s := hδi.1.trans_eq hsq'.symm
    have hδir : δ i * b ^ (-(4 * D.kap * lag)) ≤ d := by
      refine (mul_le_mul_of_nonneg_right hδis (Real.rpow_nonneg hb₀.le _)).trans_eq ?_
      dsimp only [s, d, b]
      rw [mul_right_comm, hAvgRate]
    rw [hjGap] at h1
    have hineq := h2.trans h1
    exact (cubic_sqrt_toReal_le (by positivity [(hδ.2.1 i him.le).1]) hineq).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hδir hCa.le)
  -- Step 3. Test the conditional-mean error on the unit ball of the folded sector.
  have hErrNorm : Real.sqrt (sqNorm ν Err).toReal ≤ E * d := by
    apply norm_le_of_sector_tests hErrS (mul_nonneg hE.le hd)
    intro z hz hzn
    have hcH : Continuous H := (hExp j hj).2.1.continuous
    have hdH : HasGibbsDensity H := (h12 D.b D.Q M (T.lam M) g hg₀).2.2.1 j hj
    obtain ⟨u, v, huv⟩ := (h7 (D.levSide M j) H hcH hdH p hY σ hσ z hz.2.1).1
    have huv' : IsFormResolvent ν (sectorPerp ν p) (1 * σ) z u v := by
      rw [one_mul]; exact huv
    obtain ⟨⟨w, hw⟩, hBounds, hmain, hold⟩ :=
      hTest T M hM k A Z G hResp j hj 1 (by norm_num) R hR₀ hγσ z hz hzn u v huv'
    have hwLp : MemLp w 2 ν := hw.2.1
    have huLp : MemLp u 2 ν := huv.2.2.1.1
    have huvν : IsFormResolvent ν (sectorPerp ν p) σ z u v := huv
    have hbd : σ * Real.sqrt (sqNorm ν u).toReal + t * Real.sqrt (sqNormField ν v).toReal +
        Real.sqrt (sqNorm ν w).toReal ≤ Ct := hBounds w hw
    have hu : σ * Real.sqrt (sqNorm ν u).toReal ≤ Ct := by
      linarith only [hbd, mul_nonneg ht.le (Real.sqrt_nonneg (sqNormField ν v).toReal),
        Real.sqrt_nonneg (sqNorm ν w).toReal]
    have hv : t * Real.sqrt (sqNormField ν v).toReal ≤ Ct := by
      linarith only [hbd, mul_nonneg hσ.le (Real.sqrt_nonneg (sqNorm ν u).toReal),
        Real.sqrt_nonneg (sqNorm ν w).toReal]
    have hwb : Real.sqrt (sqNorm ν w).toReal ≤ Ct := by
      linarith only [hbd, mul_nonneg hσ.le (Real.sqrt_nonneg (sqNorm ν u).toReal),
        mul_nonneg ht.le (Real.sqrt_nonneg (sqNormField ν v).toReal)]
    let Dpair (r : ℝ) := l2InnerField ν v (Ch.gradDifference j hj 1 (W r) (dW r))
    let Pforce := l2Inner ν u LY
    let Mean := l2Inner ν z P
    let Old := l2Inner ν (fun φ => -w φ) P'
    let Avg := l2InnerField ν v Mavg
    have hmain' : Mean / (D.ell j : ℂ) - Dpair R =
        (α R : ℂ) * B * Pforce + l2Inner ν u XP := by
      have hh := scalar_pairing_lincomb (μ := ν) huLp hLY hXP ((α R : ℂ) * B) 1
      have hEq : (fun φ => (α R : ℂ) * B * LY φ +
          (D.ell j : ℂ) * Ch.spinsTo j hj (wave k) φ / ((sqNorm μ (wave k)).toReal : ℂ)) =
        fun φ => ((α R : ℂ) * B) * LY φ + 1 * XP φ := by
        funext φ
        simp only [XP, Complex.ofReal_div, one_mul]
        ring
      have hh' : Mean / (D.ell j : ℂ) - Dpair R =
          (1 : ℂ) * l2Inner ν u (fun φ => (α R : ℂ) * B * LY φ +
            (D.ell j : ℂ) * Ch.spinsTo j hj (wave k) φ / ((sqNorm μ (wave k)).toReal : ℂ)) := hmain
      refine hh'.trans ?_
      rw [one_mul]
      exact (congrArg (l2Inner ν u) hEq).trans (hh.trans (by rw [one_mul]))
    have hold' : Dpair R' = Old / (D.ell j : ℂ) - Avg -
        ((α R' - 1 : ℝ) : ℂ) * B * Pforce := by
      have h := hold w hw R' hR'
      change Dpair R' = Old / (D.ell j : ℂ) - (1 : ℂ) * Avg -
        (1 : ℂ) * ((α R' - 1 : ℝ) : ℂ) * B * Pforce at h
      simpa only [one_mul] using h
    have hsrc : l2Inner ν z f = B * Pforce + l2Inner ν u XP := by
      rw [← resolvent_pairing huvν hf']
      let S : TorusField (D.levSide M j) → ℂ := fun φ => B * LY φ + 1 * XP φ
      have hs : source = perpPart ν Y S := by
        change perpPart ν Y (fun φ => B * LY φ + XP φ) = perpPart ν Y S
        congr 1
        funext φ
        exact (congrArg (B * LY φ + ·) (one_mul (XP φ))).symm
      change l2Inner ν u source = _
      have hSLp : MemLp S 2 ν := (hLY.const_mul B).add (hXP.const_mul 1)
      calc
        _ = l2Inner ν u (perpPart ν Y S) := congrArg (l2Inner ν u) hs
        _ = l2Inner ν u S := pairing_perpPart hY hSLp huLp huvν.2.1.2.2.2
        _ = _ := (scalar_pairing_lincomb (μ := ν) huLp hLY hXP B 1).trans (by rw [one_mul])
    have hts : t / D.ell j = R⁻¹ := by
      change Real.sqrt σ / D.ell j = R⁻¹
      rw [hSqrt]
      change (D.ell j / R) / D.ell j = R⁻¹
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (show D.ell j ≠ 0 from (pow_pos hb₀ j).ne'), one_mul]
    have htc : (t : ℂ) / (D.ell j : ℂ) = (R : ℂ)⁻¹ := by exact_mod_cast hts
    have hErrPair : l2Inner ν z Err = Mean / (R : ℂ) - (t : ℂ) * l2Inner ν z f := by
      refine (congrArg (l2Inner ν z) hErrDef).trans ?_
      refine (scalar_pairing_lincomb (μ := ν) hz.2.1 hP hfLp (R : ℂ)⁻¹ (-(t : ℂ))).trans ?_
      change (R : ℂ)⁻¹ * Mean + -(t : ℂ) * l2Inner ν z f = _
      ring
    let I := (t : ℂ) * (((α R : ℂ) - (α R' : ℂ)) * B * Pforce)
    let II := Old / (R : ℂ)
    let III := (t : ℂ) * Avg
    let IV := (t : ℂ) * (Dpair R - Dpair R')
    have hEq : l2Inner ν z Err = I + II - III + IV :=
      hErrPair.trans (tested_combination htc hmain' (by exact_mod_cast hold') hsrc)
    -- Step 4. Bound the four terms in the tested identity.
    have htu : t * Real.sqrt (sqNorm ν u).toReal ≤ b ^ (lag + 1) * Ct := by
      have hh : (b ^ (lag + 1))⁻¹ ≤ t := by rw [htsqrt]; exact hRatioLo
      have ht' : t * ((b ^ (lag + 1)) : ℝ) ≥ 1 := by
        exact (inv_le_iff_one_le_mul₀ (pow_pos hb₀ _)).mp hh
      have h := mul_le_mul_of_nonneg_right ht' (show 0 ≤ t * Real.sqrt (sqNorm ν u).toReal by positivity)
      have ht2 : t ^ 2 = σ := Real.sq_sqrt hσ.le
      have hu' := mul_le_mul_of_nonneg_left hu (pow_nonneg hb₀.le (lag + 1))
      calc
        _ ≤ (t * b ^ (lag + 1)) * (t * Real.sqrt (sqNorm ν u).toReal) := by simpa only [one_mul] using h
        _ = b ^ (lag + 1) * (σ * Real.sqrt (sqNorm ν u).toReal) := by rw [← ht2]; ring
        _ ≤ _ := hu'
    have hI : ‖I‖ ≤ d := by
      have hpf : ‖Pforce‖ ≤ Real.sqrt (sqNorm ν u).toReal * (5 * Ce * T.coup M j) := by
        change ‖l2Inner ν u LY‖ ≤ _
        rw [← pairing_perpPart hY hLY huv.2.2.1.1 huv.2.1.2.2.2]
        exact (cubic_l2Inner_bound huv.2.2.1.1 (exports_memLp_perpPart hY hLY)).trans
          (mul_le_mul_of_nonneg_left hForce (Real.sqrt_nonneg _))
      have hpre : ‖I‖ ≤ (b ^ (lag + 1) * Ct) * (Cα * s ^ 2) * (5 * Ce * (Cc * g)) := by
        dsimp only [I]
        rw [← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hα.1]
        calc
          _ ≤ t * ((Cα * s ^ 2) * 1 * (Real.sqrt (sqNorm ν u).toReal * (5 * Ce * (Cc * g)))) := by
            have hpf' := hpf.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hγg j hj) (by positivity : 0 ≤ 5 * Ce)) (Real.sqrt_nonneg _))
            gcongr
            exact hα.2
          _ = (t * Real.sqrt (sqNorm ν u).toReal) * (Cα * s ^ 2) * (5 * Ce * (Cc * g)) := by ring
          _ ≤ _ := by gcongr
      have hd' : s ^ 2 ≤ b ^ (6 * D.kap * lag) * d := by
        have hδ₁ := (hδ.2.1 m le_rfl).2
        have hδ₀ := (hδ.2.1 m le_rfl).1.le
        have he : b ^ (6 * D.kap * lag) * b ^ (-(2 * D.kap * lag)) =
            (b ^ (2 * D.kap * lag)) ^ (2 : ℕ) := by
          rw [pow_two, ← Real.rpow_add hb₀, ← Real.rpow_add hb₀]
          congr 1
          ring
        dsimp only [s, d]
        rw [← mul_assoc, he, mul_pow]
        have hδ₂ : δ m ^ 2 ≤ δ m := by
          rw [pow_two]
          exact (mul_le_mul_of_nonneg_left hδ₁ hδ₀).trans_eq (mul_one _)
        exact mul_le_mul_of_nonneg_left hδ₂ (sq_nonneg _)
      have ha := hg.2.trans_le (min_le_right ε₁ ε₂)
      have hcoef : (5 * Ce * Ct * Cα * Cc * b ^ (lag + 1) * b ^ (6 * D.kap * lag)) * g ≤ 1 := by
        have hprod : 0 < 5 * Ce * Ct * Cα * Cc * b ^ (lag + 1) * b ^ (6 * D.kap * lag) := by positivity
        rw [mul_comm _ g]
        exact (le_div_iff₀ hprod).mp (by simpa only [one_div] using ha.le)
      refine hpre.trans ?_
      calc
        _ ≤ (b ^ (lag + 1) * Ct) * (Cα * (b ^ (6 * D.kap * lag) * d)) * (5 * Ce * (Cc * g)) := by
          gcongr
        _ = ((5 * Ce * Ct * Cα * Cc * b ^ (lag + 1) * b ^ (6 * D.kap * lag)) * g) * d := by ring
        _ ≤ d := mul_le_of_le_one_left hd hcoef
    have hII : ‖II‖ ≤ Ct * d := by
      have h0 := cubic_l2Inner_bound hw.2.1 hP'
      have h1' : ‖Old‖ ≤ Ct * (s * R') := by
        dsimp only [Old]
        rw [scalar_pairing_neg_left (μ := ν) hwLp hP', norm_neg]
        exact h0.trans (mul_le_mul hwb hP'bd (Real.sqrt_nonneg _) hCt.le)
      dsimp only [II]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀.le, div_le_iff₀ hR₀]
      exact h1'.trans ((mul_le_mul_of_nonneg_left hOldD hCt.le).trans_eq (by ring))
    have hIII : ‖III‖ ≤ Ct * Ca * d := by
      dsimp only [III, Avg]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      calc
        _ ≤ t * (Real.sqrt (sqNormField ν v).toReal * (Ca * d)) :=
          mul_le_mul_of_nonneg_left ((TwoGrad.norm_l2InnerField_le hw.1.2.1 hMavg).trans
            (mul_le_mul_of_nonneg_left hAvgbd (Real.sqrt_nonneg _))) ht.le
        _ = (t * Real.sqrt (sqNormField ν v).toReal) * Ca * d := by ring
        _ ≤ _ := by gcongr
    have hSubtract : Dpair R - Dpair R' = l2InnerField ν v (Ch.gradDifference j hj 1 F GF) := by
      have he : Ch.gradDifference j hj 1 F GF =
          fun ψ y => Ch.gradDifference j hj 1 (W R) (dW R) ψ y -
            Ch.gradDifference j hj 1 (W R') (dW R') ψ y := hGradSub
      let V₁ := Ch.gradDifference j hj 1 (W R) (dW R)
      let V₂ := Ch.gradDifference j hj 1 (W R') (dW R')
      have hlin : l2InnerField ν v (fun ψ y => 1 * V₁ ψ y + (-1) * V₂ ψ y) =
          1 * Dpair R + (-1) * Dpair R' :=
        TwoGrad.l2InnerField_lincomb (μ := ν) hw.1.2.1 (hDdif R hR₀) (hDdif R' hR') 1 (-1)
      have hh : (fun ψ y => 1 * V₁ ψ y + (-1) * V₂ ψ y) =
          Ch.gradDifference j hj 1 F GF := by
        exact (funext (fun ψ => funext (fun y => by
          change 1 * V₁ ψ y + (-1) * V₂ ψ y = V₁ ψ y - V₂ ψ y
          ring))).trans he.symm
      exact (by rw [one_mul, neg_one_mul, sub_eq_add_neg] : _ = _).trans
        (hlin.symm.trans (congrArg (l2InnerField ν v) hh))
    let hdepth : 0 + (j + 1) ≤ Ch.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
    let ratio := Ch.extEll 0 / Ch.extEll (0 + (j + 1))
    have hT1lift (l : ℕ) (hl : 0 + j = l) (u₁ w₁ : TorusField (levelSide D.Q D.b M l) → ℂ)
        (v₁ : TorusField (levelSide D.Q D.b M l) → TorusSite (levelSide D.Q D.b M l) → ℂ)
        (hw₁ : IsWeakGenerator (T.law M l) u₁ v₁ w₁) :
        let E₁ : levelSide D.Q D.b M l = levelSide D.Q D.b M (0 + j) :=
          congrArg (levelSide D.Q D.b M) hl.symm
        let P₁ := fun ψ : TorusField (levelSide D.Q D.b M l) =>
          Ch.condExpUp 0 (j + 1) hdepth F (castField E₁ ψ)
        let B₁ := fun ψ : TorusField (levelSide D.Q D.b M l) => fun y : TorusSite (levelSide D.Q D.b M l) =>
          Ch.condExpUpField 0 (j + 1) hdepth
            (fun φ z => ∑ x, (Ch.blockSum 0 (j + 1) hdepth z x : ℂ) * GF φ x)
              (castField E₁ ψ) (castSite E₁ y)
        ‖l2InnerField (T.law M l) v₁
            (fun ψ y => (ratio : ℂ) * classicalGrad P₁ ψ y - B₁ ψ y)‖ ≤
          Ctr * (g * (sqNormField (T.law M l) v₁).toReal + (sqNorm (T.law M l) w₁).toReal) ^ (1 / 4 : ℝ) *
            (sqNormField (T.law M l) v₁).toReal ^ (1 / 4 : ℝ) * Real.sqrt (sqNormField μ GF).toReal := by
      subst l
      exact (hTransfer T M hM J hJ 0 j (by omega)).1 F GF hWeakF u₁ v₁ w₁ hw₁
    have hT1 : ‖l2InnerField ν v (Ch.gradDifference j hj 1 F GF)‖ ≤
        Ctr * (g * (sqNormField ν v).toReal + (sqNorm ν w).toReal) ^ (1 / 4 : ℝ) *
          (sqNormField ν v).toReal ^ (1 / 4 : ℝ) * Real.sqrt (sqNormField μ GF).toReal := by
      have hr : ratio = (D.ell j)⁻¹ := by
        change Ch.extEll 0 / Ch.extEll (0 + (j + 1)) = _
        rw [Nat.zero_add]
        exact one_div _
      have hr' : (ratio : ℂ) = ((D.ell j)⁻¹ : ℝ) := congrArg Complex.ofReal hr
      have hh := hT1lift j (Nat.zero_add j) u w v hw
      let e : levelSide D.Q D.b M j = levelSide D.Q D.b M (0 + j) :=
        congrArg (levelSide D.Q D.b M) (Nat.zero_add j).symm
      let U₁ := fun ψ : TorusField (levelSide D.Q D.b M j) =>
        Ch.condExpUp 0 (j + 1) hdepth F (castField e ψ)
      let B₁ := fun ψ : TorusField (levelSide D.Q D.b M j) => fun y : TorusSite (levelSide D.Q D.b M j) =>
        Ch.condExpUpField 0 (j + 1) hdepth
          (fun φ z => ∑ x, (Ch.blockSum 0 (j + 1) hdepth z x : ℂ) * GF φ x)
            (castField e ψ) (castSite e y)
      have hh' : ‖l2InnerField ν v (fun ψ y => (ratio : ℂ) * classicalGrad U₁ ψ y - B₁ ψ y)‖ ≤ _ := hh
      have he : Ch.gradDifference j hj 1 F GF =
          fun ψ y => (ratio : ℂ) * classicalGrad U₁ ψ y - B₁ ψ y := by
        funext ψ y
        have hu : Ch.spinsTo j hj F = U₁ := rfl
        have hB₁ : Ch.spinsToField j hj
            (fun φ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF φ x) = B₁ := rfl
        unfold ObservationChain.gradDifference
        have hcoef : (((Ch.b : ℝ) ^ j)⁻¹ : ℂ) = (ratio : ℂ) := by
          rw [show Ch.b = D.b from rfl]
          simpa only [TunedSetup.ell, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast] using hr'.symm
        exact congrArg₂ (· - ·)
          (congrArg₂ (· * ·) hcoef (congrArg (fun U => classicalGrad U ψ y) hu))
          (by
            rw [Complex.ofReal_one, one_mul]
            exact congrFun (congrFun hB₁ ψ) y)
      exact (congrArg (fun G => ‖l2InnerField ν v G‖) he).trans_le hh'
    have hIV : ‖IV‖ ≤ Ctr * Ct * (2 : ℝ) ^ (1 / 4 : ℝ) * CG * d := by
      dsimp only [IV]
      rw [hSubtract, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hroot := TwoGrad.transfer_fourth_root_le hσ.le hg₀.le
        (V := (sqNormField ν v).toReal) (H := (sqNorm ν w).toReal)
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hCt.le hv hwb
      have hfct := TwoGrad.tested_transfer_factor hb₀ hgσ hg₀.le hσHi
      refine (mul_le_mul_of_nonneg_left hT1 ht.le).trans ?_
      calc
        _ = Ctr * (t * (g * (sqNormField ν v).toReal + (sqNorm ν w).toReal) ^ (1 / 4 : ℝ)
            * (sqNormField ν v).toReal ^ (1 / 4 : ℝ)) * Real.sqrt (sqNormField μ GF).toReal := by ring
        _ ≤ Ctr * (Ct * (g + σ) ^ (1 / 4 : ℝ)) * (CG * s) := by
          gcongr
        _ ≤ Ctr * (Ct * ((2 : ℝ) ^ (1 / 4 : ℝ) * b ^ (-(lag : ℝ) / 2))) * (CG * s) := by
          gcongr
        _ = Ctr * Ct * (2 : ℝ) ^ (1 / 4 : ℝ) * CG * (s * b ^ (-(lag : ℝ) / 2)) := by ring
        _ ≤ _ := by gcongr
    rw [hEq]
    calc
      _ ≤ ‖I‖ + ‖II‖ + ‖III‖ + ‖IV‖ :=
        (norm_add_le (I + II - III) IV).trans (add_le_add
          ((norm_sub_le (I + II) III).trans (add_le_add (norm_add_le I II) le_rfl)) le_rfl)
      _ ≤ d + Ct * d + Ct * Ca * d + Ctr * Ct * (2 : ℝ) ^ (1 / 4 : ℝ) * CG * d :=
        add_le_add (add_le_add (add_le_add hI hII) hIII) hIV
      _ = E * d := by dsimp only [E]; ring
  have hErrSq : sqNorm ν Err ≤ ENNReal.ofReal ((E * d) ^ 2) :=
    sq_bound_of_sqrt (TwoGrad.scalar_sqNorm_ne_top hErr) hErrNorm
  have hMean : (fun ψ => Ch.spinsTo j hj U ψ - K ψ) = Err := by
    have he : U = fun φ => (R : ℂ)⁻¹ * W R φ := funext fun _ => by
      dsimp only [U]
      rw [div_eq_mul_inv, mul_comm]
    rw [he]
    have h := cubic_spinsTo_const_mul Ch j hj (W R) (R : ℂ)⁻¹
    funext ψ
    exact (congrArg (· - K ψ) (congrFun h ψ)).trans (by
      simp only [Err, P, div_eq_mul_inv, mul_comm])
  have hCd : C * b ^ (-(2 * D.kap * lag)) * δ m = C * d := by dsimp only [d]; ring
  change (∫⁻ ψ, ∫⁻ φ, ‖U φ - K ψ‖ₑ ^ 2 ∂Ch.spinsLawGiven j hj ψ ∂ν) ≤
    ENNReal.ofReal ((C * b ^ (-(2 * D.kap * lag)) * δ m) ^ 2)
  rw [hCd]
  have hsplit : (∫⁻ ψ, ∫⁻ φ, ‖U φ - K ψ‖ₑ ^ 2 ∂Ch.spinsLawGiven j hj ψ ∂ν) =
      (∫⁻ ψ, ∫⁻ φ, ‖U φ - Ch.spinsTo j hj U ψ‖ₑ ^ 2 ∂Ch.spinsLawGiven j hj ψ ∂ν) +
       sqNorm ν (fun ψ => Ch.spinsTo j hj U ψ - K ψ) := spins_sq_error_split h12 h10 h11 hg₀ j hj U hU K hK
  have hscale : (∫⁻ ψ, ∫⁻ φ, ‖U φ - Ch.spinsTo j hj U ψ‖ₑ ^ 2 ∂Ch.spinsLawGiven j hj ψ ∂ν) =
      ENNReal.ofReal (R⁻¹ ^ 2) * Vs (W R) := spin_fluctuation_scale Ch j hj (W R) R hR₀ ν
  have hsplit' := hsplit.trans (congrArg₂ (· + ·) hscale (congrArg (sqNorm ν) hMean))
  refine hsplit'.trans_le ?_
  refine (add_le_add (mul_le_mul' le_rfl hvar) hErrSq).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  congr 1
  have hC2 : C ^ 2 = V + E ^ 2 := Real.sq_sqrt (by positivity)
  rw [mul_pow C d, hC2]
  field_simp [hR₀.ne']

end Phi44.Proofs
