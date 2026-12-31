module

public import Phi44.Statements.S1314.Ratio
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.TwoGrad.LinkFamily
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.TwoGrad.DepthWindow
import Phi44.Proofs.S1314.TwoGrad.LateScales
import Phi44.Proofs.S1314.TwoGrad.ScaleBounds
import Phi44.Proofs.S1314.TwoGrad.LagRatios
import Phi44.Proofs.S1314.TwoGrad.BandEnergy
import Phi44.Proofs.S1314.TwoGrad.ResponseGradientBound
import Phi44.Proofs.S1314.TwoGrad.GeneratorBound
import Phi44.Proofs.S1314.TwoGrad.Step1
import Phi44.Proofs.S1314.TwoGrad.TestPreparation
import Phi44.Proofs.S1314.TwoGrad.SpinConditionalGradient
import Phi44.Proofs.S1314.TwoGrad.RareScale
import Phi44.Proofs.S1314.TwoGrad.MobilityLimit
import Phi44.Proofs.S1314.TwoGrad.CorrectorColumns
import Phi44.Proofs.S1314.TwoGrad.CorrectorMean
import Phi44.Proofs.S1314.TwoGrad.CorrectorAverage
import Phi44.Proofs.S1314.TwoGrad.ProfileInsertion
import Phi44.Proofs.S1314.TwoGrad.ReverseVariance
import Phi44.Proofs.S1314.TwoGrad.UniformVariance
import Phi44.Proofs.S1314.TwoGrad.LiftedProfiles
import Phi44.Proofs.S1314.TwoGrad.ClippedTransfer
import Phi44.Proofs.S1314.TwoGrad.FinalPairing
import Phi44.Proofs.S1314.TwoGrad.RareResponseRows
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.VolumeErrors
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.TwoGrad.BandDistances
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.TwoGrad.BandFinish

/-!
# Two gradients at fixed coupling

Lemma 14.4, lines 5226–5324 of the pinned manuscript.
The transfer estimate supplies the band term. The clipped test
pairs against the two transferred gradients, and the shorter
corrector's mean identifies their limiting relative coefficient.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

open TwoGrad
open MobilityAux

public theorem twoGradients_of
    (h1 : Phi44.Corrector.Stmt) (h2 : Phi44.CorrectorRandomField.Stmt)
    (h3 : Phi44.CorrectorResponseBridge.Stmt) (h4 : Phi44.NoiseScore.Stmt)
    (h5 : Phi44.SpinsToDomain.Stmt) (h6 : Phi44.TestedEquation.Stmt)
    (h7 : Phi44.TransferOfGradients.Stmt) (h8 : Phi44.ConditionalChainRule.Stmt)
    (_h9 : Phi44.LiftGradient.Stmt) (h10 : Phi44.LiftLaw.Stmt)
    (h11 : Phi44.BochnerIdentity.Stmt) (h12 : Phi44.OneFormIdentity.Stmt)
    (h13 : Phi44.BoundsAtEveryField.Stmt) (h14 : Phi44.ResponseUpToWavelength.Stmt)
    (h15 : Phi44.ResponseComparison.Stmt) (h16 : Phi44.ResponseIdentities.Stmt)
    (h17 : Phi44.FlowExports.Stmt) (h18 : Phi44.TunedMass.Stmt)
    (h19 : Phi44.InfiniteVolume.partLimits.Stmt) (h20 : Phi44.Mobility.partBound.Stmt)
    (h21 : Phi44.ResponseFamily.ExistsUnique.Stmt) (h22 : Phi44.FormResolvent.ExistsUnique.Stmt)
    (h23 : Phi44.HResolventExistsUnique.Stmt) (h24 : Phi44.LevelLawChain.Stmt)
    (h25 : Phi44.LiftGradient.Weak.Stmt) (h26 : Phi44.TransferMatrix.ExistsUnique.Stmt)
    (h27 : Phi44.SpinPotential.Regular.Stmt) : Phi44.TwoGradients.Stmt := by
  classical
  have hD := flowDomain_from_levelLaw h24
  have hCons := chainConsistency_from_levelLaw h24
  refine tunedEventually_mono ?_ (tunedEventually_and tuned_setup_parameters
    (tunedEventually_and (tuned_inputs h18 h17)
    (tunedEventually_and (response_gradient_bound h14 h15 h18 h17 h24)
    (tunedEventually_and (response_generator_bound h16 h14 h18 h17)
    (tunedEventually_and (transfer_through_level h7 h8 hD hCons h5)
    (tunedEventually_and (prepare_level_test h6 h11 h18 h13 h26 h27 hD h22)
    (tunedEventually_and (spin_conditioned_gradient h7 h8 hCons)
    (tunedEventually_and (tuned_link_hessian h18 h13 h26 h27)
    (tunedEventually_and (mobility_compare_at_level h19 h20 h21)
    (tunedEventually_and (inverse_mobility_ge_one h19 h20 h15 h21)
    (tunedEventually_and (response_alpha_telescope h14 h15)
    (tunedEventually_and (corrector_average_le h14 h3 hD hCons)
    (tunedEventually_and (tapered_corrector_insertion h1 h2 h23 h12)
    (tunedEventually_and (transfer_round_trip_residual h7 hD hCons)
    (tunedEventually_and (transfer_uniform_variance h7 hD hCons)
      (rare_response_rows_le h7 h8 h5 h2 h3 h16 h21 hD hCons))))))))))))))))
  intro D hData
  obtain ⟨⟨hκ,hb₃,hOdd,hQ₂⟩, ⟨c,hc,C,hC,B,hB,hTune⟩, ⟨G₀,hG₀,hGrad⟩,
    ⟨H₀,hH₀,H₁,hH₁,hGen⟩, ⟨C₁,hC₁,hStep⟩, ⟨K,hK,B₁,hB₁,hTest⟩,
    ⟨C₂,hC₂,hCond⟩, ⟨_,_,_,_,hReg⟩, ⟨C₃,hC₃,hMob⟩, hMobOne,
    ⟨C₄,hC₄,hTel⟩, ⟨C₅,hC₅,hAv⟩, ⟨C₆,hC₆,hIns⟩, ⟨C₇,hC₇,hRound⟩, ⟨C₈,hC₈,hVar⟩, hRare⟩ := hData
  obtain ⟨Cr,hCr,Kr,hKr,hRare⟩ := hRare hOdd
  obtain ⟨K₀,hK₀,hLift⟩ := lift_clipped_components h4 h10 hD hCons D.b
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  have hb₀ : (0 : ℝ) < D.b := zero_lt_one.trans hb
  have hmono : Monotone D.ell := pow_right_mono₀ hb.le
  let Cmain := C₁ * K * ((2 : ℝ) ^ (1 / 4 : ℝ)) * G₀
  refine ⟨Cmain,by dsimp only [Cmain]; positivity,?_⟩
  filter_upwards [hTune,hGrad,hGen,hStep,hTest,hCond,hReg,hMob,hMobOne,hTel,hAv,hIns,hRound,hVar,hRare,
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with
    g hTune hGrad hGen hStep hTest hCond hReg hMob hMobOne hTel hAv hIns hRound hVar hRare hg
  have hg₀ : (0 : ℝ) < g := hg
  intro T Ω _ P _ ξ φ hφ k hk ε hε
  let aInf := dynInverseMobility φ P
  have haInf : 1 ≤ aInf := hMobOne hg T Ω P ξ φ hφ
  let σ₀ := ((D.b : ℝ)^(k+1))⁻¹ ^ 2
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity
  let U := G₀ * Real.sqrt (1 + k)
  have hU : 0 < U := by dsimp only [U]; positivity
  let ρ := 2 * (D.b : ℝ) ^ (k+1)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let Lc := 2*C/c
  have hLc : 0 < Lc := by dsimp only [Lc]; positivity
  let Ag := max 1 C₂ * U
  have hAg : 0 < Ag := by dsimp only [Ag]; positivity
  let VTop := 4 * K ^ 2 / σ₀
  let Amp := 2 * (1 + Real.sqrt K₀)
  let HTop := H₀ * (D.b : ℝ)^k + 1
  let JTop := max C₂ (Real.sqrt C₇) * U
  let Ce := (30*Amp)^2
  let Cd := (30+C₆)*Amp^2
  let InsertTop := Real.sqrt VTop * (2 * HTop + 5 * U) + (30 * Amp) * U
  let CutTop := 8 * (2*C₄*Lc^2+1) * VTop + 16 * Cd + 8 * Ce
  let AvgTop := 8 * (VTop + (Real.pi^2/4) * B₁) + 4*257*VTop +
    4 * (Amp^2 * (C₅*Lc)^2 + C₈ * Amp^2)
  let SpinTop := Real.sqrt (257*VTop) * U + InsertTop +
    2 * JTop * Real.sqrt CutTop + JTop * Real.sqrt AvgTop
  let ClipTop := (1+aInf) * (Ag + 2 * K * Real.sqrt Kr * ρ ^ 3)
  let Net := ClipTop + aInf * SpinTop + 2*K*Ag * (C₃*Lc+2)
  have hNet : 0 ≤ Net := by dsimp only [Net,ClipTop,SpinTop,InsertTop,JTop]; positivity
  let δ := min (min 1 ((ε / (1+Net))^2))
    (min ((D.b : ℝ)⁻¹) (((D.b : ℝ) ^ (2*D.kap))⁻¹))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδeps : Real.sqrt δ ≤ ε / (1+Net) := by
    refine (Real.sqrt_le_sqrt ((min_le_left _ _).trans (min_le_right _ _))).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  have hδroot : δ ≤ Real.sqrt δ := by
    have hh := Real.sqrt_le_sqrt hδ₁
    rw [Real.sqrt_one] at hh
    exact (Real.sq_sqrt hδ.le).symm.le.trans (by
      rw [pow_two]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hh)
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp
    ((late_tuned_scales hb hκ hg hc hC k hδ).and (late_rare_threshold hg hc hC hK hσ₀ hδ))
  refine ⟨m₀,?_⟩
  intro m hm _
  obtain ⟨⟨hm₄,hm₈,hLate⟩,hγ,hRareThreshold⟩ := hm₀ m hm
  let γ := 4 * K ^ 2 * (C / (g⁻¹ + m)) ^ 12 / σ₀
  let q := m/8
  let j₀ := m-k
  let i := j₀-q
  let l := j₀-2*q
  let d := q-1
  let j := i+1+d
  obtain ⟨hq,hml,hli,hij,_,_⟩ := late_level_arithmetic hm₄ hm₈
  have hjm : j = m-k := by dsimp only [j,i,j₀,d,q]; omega
  have hlq : l+q = i := hli
  have hiq : i+q = j := by rw [hjm]; exact hij
  have hlt : l ≤ i := by omega
  have hit : i+1 ≤ j := by dsimp only [j]; omega
  obtain ⟨Mmob,hMmob⟩ := hMob hg T Ω P ξ φ hφ l δ hδ
  obtain ⟨Mdepth,hMdepth⟩ := eventually_atTop.mp (eventual_depth_window D hb m B
    (H₁ * (g⁻¹ + m) * D.ell j) (Cr * (1 + |Real.log γ|) * D.ell (m+1))
    hB.le (by exact mul_nonneg (mul_nonneg hH₁.le (add_nonneg (inv_nonneg.mpr hg₀.le) (Nat.cast_nonneg _))) (pow_nonneg hb₀.le _)) hδ)
  refine ⟨max Mmob Mdepth,?_⟩
  intro M hM hM₁ hj₀ A Z G hF R hR
  have hj : j ≤ M := hjm.symm ▸ hj₀
  obtain ⟨hmM,hFin,hGenVol,hDep⟩ := hMdepth M ((le_max_right _ _).trans hM)
  have hmM' : m ≤ M := by omega
  have hi : i ≤ M := by omega
  have hl : l ≤ M := by omega
  have ht : i+1 ≤ M := by omega
  let Ch := depthChain D.b D.Q M (T.lam M) g
  let μ := T.gibbs M
  let ν := T.law M j
  let σ := D.ell j ^ 2 / R ^ 2
  let r := D.ell (m-2*k)
  let α (t : ℝ) := responseCoeff μ (wave 0) (Z t)
  let u := T.coup M m
  let W (t : ℝ) := nonlinearResponse μ (wave 0) (Z t)
  let F (φ : TorusField (D.side M)) := ((u⁻¹ : ℝ) : ℂ) * (W R φ / (α R : ℂ) - W r φ / (α r : ℂ))
  let GF (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) :=
    ((u⁻¹ : ℝ) : ℂ) * (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))
  have hCoup := (hTune T M hM₁).1
  obtain ⟨hu,huδ,hqLag,hLag,hKap,hWidth,hCoupRange,hgiσ,hgjσ⟩ :=
    hLate u (hCoup m hmM').1 (hCoup m hmM').2
  have hR₀ : 0 < R := (pow_pos hb₀ _).trans_le hR.1
  have hr₀ : 0 < r := pow_pos hb₀ _
  have hσ : σ₀ ≤ σ ∧ σ ≤ ((D.b : ℝ)^k)⁻¹ ^ 2 := by
    change σ₀ ≤ D.ell j ^ 2 / R ^ 2 ∧ D.ell j ^ 2 / R ^ 2 ≤ ((D.b : ℝ)^k)⁻¹ ^ 2
    rw [hjm]
    exact band_sigma_bounds hb.le m k (by omega) hR
  have hσpos : 0 < σ := hσ₀.trans_le hσ.1
  have hσone : σ ≤ 1 := hσ.2.trans (pow_le_one₀ (inv_nonneg.mpr (pow_nonneg hb₀.le _))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)))
  have hiC : T.coup M i ≤ σ := (hCoup i hi).2.trans (hgiσ.trans hσ.1)
  have hjC : T.coup M j ≤ σ := (hCoup j hj).2.trans ((hjm.symm ▸ hgjσ).trans hσ.1)
  have hiC₀ : 0 ≤ T.coup M i := (div_nonneg hc.le (by positivity)).trans (hCoup i hi).1
  obtain ⟨_,hαR,hαr,hGFNorm⟩ := hGrad hg T M hM₁ m hmM' k hm₄ A Z G hF R hR
  let AtLevel (t : ℕ) : Prop :=
    let νₜ := T.law M t
    let σₜ := D.ell t ^ 2 / R ^ 2
    ∀ ht : t ≤ M, ∀ (z f : TorusField (D.levSide M t) → ℂ)
      (v : TorusField (D.levSide M t) → TorusSite (D.levSide M t) → ℂ),
      (∀ φ, (z φ).im = 0) → z ∈ sectorPerp νₜ 0 → sqNorm νₜ z ≤ 1 →
      IsFormResolvent νₜ (sectorPerp νₜ 0) (aInf * σₜ) z f v →
      Real.sqrt σₜ * ‖l2InnerField νₜ v (Ch.gradDifference t ht aInf F GF)‖ ≤
        Cmain * Real.sqrt (1 + k) * (D.b : ℝ) ^ (-(k : ℝ) / 2) + ε
  suffices hh : AtLevel j by
    refine ⟨hu,hαR,hαr,?_⟩
    have hh' := ((congrArg AtLevel hjm).mp hh) hj₀
    simpa only [aInf,Ch,F,GF,u,Complex.ofReal_inv,W,r,α,μ] using hh' 
  intro _hj z f v hzReal hz hzNorm hf
  have hGFNorm' : Real.sqrt (sqNormField μ GF).toReal ≤ U := hGFNorm
  have hDen : HasGibbsDensity (gibbsEnergy (D.side M) (T.lam M) g) := (hD D.b D.Q M (T.lam M) g hg).1
  have hμ : IsProbabilityMeasure μ := hDen.isProbabilityMeasure
  obtain ⟨NR,UR,hNR⟩ := corrector_exists_in_chain h24 h23 D.b D.Q M (T.lam M) g hg R hR₀
  obtain ⟨Nr,Ur,hNr⟩ := corrector_exists_in_chain h24 h23 D.b D.Q M (T.lam M) g hg r hr₀
  obtain ⟨hWeakGen,hGenNorm⟩ := hGen hg T M hM₁ m hmM' k hm₄ A Z G hF R hR hαR hαr
  have hGF : IsWeakGrad μ F GF := hWeakGen.1
  obtain ⟨_,GF₂,hGF₂,hEnergy⟩ := response_increment_energy h16 h3 hg hDen (hTune T M hM₁).2.1
    A Z G hF hR₀ hr₀ hNR hNr u⁻¹ (zero_lt_one.trans_le hαR) (zero_lt_one.trans_le hαr)
  have hEnergy' : D.ell j * Real.sqrt (hForm μ (T.lam M) g GF GF₂ GF GF₂).re ≤ H₀ * (D.b : ℝ)^k + δ := by
    change (hForm μ (T.lam M) g GF GF₂ GF GF₂).re = _ at hEnergy
    rw [hEnergy,hjm]
    exact hGenNorm.trans (add_le_add le_rfl (hjm ▸ hGenVol))
  obtain ⟨J,hJ⟩ := (hReg T M hM₁).1
  obtain ⟨⟨h,hgen,hh⟩,hv,⟨clip⟩⟩ :=
    hTest hg T M hM₁ j hj A Z G hF aInf R haInf hR₀ hjC z f v hzReal hz hzNorm hf u δ hu hδ
  have hjd : i+1+d ≤ M := hj
  have hg1 := hStep hg T M hM₁ J hJ i d hjd F GF hGF
  have hg2 := hCond hg T M hM₁ J hJ i hi F GF hGF
  have hside := tuned_sides hb₃ hQ₂ hM₁
  let ht' : i+1+(d+1) ≤ Ch.M+1 := by change i+1+(d+1) ≤ M+1; omega
  let Gi := classicalGrad (Ch.spinsTo i hi F)
  let G₁ := Ch.condExpUpField (i+1) (d+1) ht'
    (fun φ y => ∑ x, (Ch.blockSum (i+1) (d+1) ht' y x : ℂ) * Gi φ x)
  let G₂ := Ch.spinsToField j hj (fun φ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF φ x)
  let Gs (φ : TorusField (D.levSide M j)) (y : TorusSite (D.levSide M j)) :=
    ((D.ell i : ℂ)⁻¹) * G₁ φ y
  have hiℓ : 0 < D.ell i := pow_pos hb₀ _
  have hL₂ := transferred_rows_l2 hD hCons h5 D.b D.Q M (T.lam M) g hg hOdd i d hjd (hside.2 j)
    GF Gi hGF.2.1 hg2.1.2.1
  have hG₁m (y : TorusSite (D.levSide M j)) : MemLp (fun φ => G₁ φ y) 2 ν := hL₂.1 y
  have hG₂m (y : TorusSite (D.levSide M j)) : MemLp (fun φ => G₂ φ y) 2 ν := hL₂.2.1 y
  have hGs (y : TorusSite (D.levSide M j)) : MemLp (fun φ => Gs φ y) 2 ν := (hG₁m y).const_mul _
  have hG₁' : Real.sqrt (sqNormField ν Gs).toReal ≤ Ag := by
    have h := hL₂.2.2.1.trans (hg2.2.trans (mul_le_mul_of_nonneg_left hGFNorm' (by positivity)))
    change Real.sqrt (sqNormField ν G₁).toReal ≤ C₂ * D.ell i * U at h
    have hSq : sqNormField ν Gs = ‖((D.ell i : ℂ)⁻¹)‖ₑ ^ 2 * sqNormField ν G₁ :=
      sqNormField_const_mul _ G₁ hG₁m
    rw [hSq, ← Complex.ofReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
      Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hiℓ.le),
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hiℓ.le)]
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hiℓ.le)).trans ?_
    have he : (D.ell i)⁻¹ * (C₂ * D.ell i * U) = C₂ * U := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hU.le
  have hG₂' : Real.sqrt (sqNormField ν G₂).toReal ≤ Ag :=
    hL₂.2.2.2.trans (hGFNorm'.trans (le_mul_of_one_le_left hU.le (le_max_left _ _)))
  have hFactor := tested_transfer_factor hb₀ hiC hiC₀ hσ.2
  have hLeading := hg1 f h v hgen aInf σ K hσpos.le hK.le hiC₀ hv hh
  let first (w : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ) := l2InnerField ν w Gs
  let second (w : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ) := l2InnerField ν w G₂
  let target := l2InnerField ν v (Ch.gradDifference j hj aInf F GF)
  have hLin : l2InnerField ν v (fun φ y => Gs φ y - (aInf : ℂ) * G₂ φ y) =
      first v - (aInf : ℂ) * second v := by
    simpa only [one_mul,neg_mul,← sub_eq_add_neg] using
      l2InnerField_lincomb hgen.1.2.1 hGs hL₂.2.1 1 (-(aInf : ℂ))
  have hRaw : Real.sqrt σ * ‖target - (first v - (aInf : ℂ) * second v)‖ ≤
      Cmain * Real.sqrt (1 + k) * (D.b : ℝ) ^ (-(k : ℝ) / 2) := by
    change Real.sqrt σ * ‖target - l2InnerField ν v (fun φ y => Gs φ y - (aInf : ℂ) * G₂ φ y)‖ ≤ _
      at hLeading
    rw [hLin] at hLeading
    refine hLeading.trans ?_
    calc
      _ ≤ C₁ * K * (((2 : ℝ)^(1/4:ℝ)) * (D.b : ℝ)^(-(k : ℝ)/2)) * U := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hFactor (mul_nonneg hC₁.le hK.le))
          hGFNorm' (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by dsimp only [Cmain,U]; ring
  obtain ⟨hMin,hrj,hjR,hρR,hρr⟩ := band_radius_ratios hb.le (show 2*k ≤ m by omega) hR
  have hsy : D.ell j ≤ R := hjm.symm ▸ hjR
  have hDep' : Cr * (1+|Real.log γ|) * max (D.ell j) R ≤ D.ell M :=
    (mul_le_mul_of_nonneg_left (max_le (hsy.trans hR.2) hR.2) (by positivity)).trans hDep
  have hFR : R^2 * (sqNorm μ (wave 0)).toReal⁻¹ ≤ 1 := by
    refine (mul_le_mul (pow_le_pow_left₀ hR₀.le hR.2 2) (hTune T M hM₁).2.2.2
      (inv_nonneg.mpr ENNReal.toReal_nonneg) (by positivity)).trans (hFin.trans hδ₁)
  obtain ⟨hProb,hγGain⟩ := hRareThreshold (hCoup m hmM').1 (hCoup m hmM').2 hσ.1
  have hρR' : D.ell j / R + R / D.ell j ≤ ρ := by rw [hjm]; exact hρR
  have hρr' : D.ell j / r + r / D.ell j ≤ ρ := by rw [hjm]; exact hρr
  have hRare' y := hRare hg T M hM₁ i d hjd (hside.2 j) J hJ A Z G hF R r u hMin (hrj.trans hjR)
    hu hαR hαr hFR NR Nr UR Ur hNR hNr F (by simpa only [GF, Complex.ofReal_inv] using hGF) hg2.1.2.1 γ hγ hDep' ρ hρ.le
    hρR' hρr' y (clip.event y) (clip.event_measurable y)
    ((clip.event_prob y).trans (ENNReal.ofReal_le_ofReal hProb))
  let RareB := Kr * u⁻¹ ^ 2 * ρ ^ 6 * γ ^ (1 / 5 : ℝ) * (D.ell j / (D.side M : ℝ)) ^ 4
  have hw := fun y => (clip.clipped_weak y).1
  have hClipping := clipped_transfer_pairing_le (B := RareB) v clip.smooth clip.clipped Gs G₂ hgen.1.2.1
    clip.smooth_memLp hw hGs hG₂m clip.event clip.event_measurable clip.agrees clip.clip_difference
    hσpos.le hδ.le hK.le (zero_le_one.trans haInf) hAg.le clip.approx clip.smooth_norm hG₁' hG₂'
    (fun y => by simpa only [Gs, G₁, Gi, Complex.ofReal_inv,ν] using (hRare' y).1)
    (fun y => by simpa only [G₂, GF, Complex.ofReal_inv,ν] using (hRare' y).2)
  have hRareFactor : Real.sqrt ((Fintype.card (TorusSite (D.levSide M j)) : ℝ) * RareB) ≤
      Real.sqrt Kr * ρ^3 * δ := by
    have hvol := coarse_volume_cancel Ch j hj
    exact (rare_row_volume_sqrt hvol hu hKr.le hρ.le hγ.1.le).le.trans
      (mul_le_mul_of_nonneg_left hγGain (by positivity))
  have hClip : Real.sqrt σ * ‖(first v - (aInf : ℂ) * second v) -
      (first clip.clipped - (aInf : ℂ) * second clip.clipped)‖ ≤ ClipTop * δ := by
    refine hClipping.trans ?_
    have hS : Real.sqrt σ ≤ 1 := (Real.sqrt_le_sqrt hσone).trans_eq Real.sqrt_one
    calc
      _ ≤ (1+aInf) * (1 * δ * Ag + 2 * K * (Real.sqrt Kr * ρ^3 * δ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hS hδ.le) hAg.le)
          (mul_le_mul_of_nonneg_left hRareFactor (by positivity))) (by positivity)
      _ = _ := by dsimp only [ClipTop]; ring
  have hiReg : IsRegularEnergy (flowEnergy D.b D.Q M (T.lam M) g i) :=
    ((hReg T M hM₁).2 i hi).1
  have hXi : (sqNorm μ (wave 0)).toReal⁻¹ ≤ B/(D.ell M)^2 := (hTune T M hM₁).2.2.2
  have hMobMid : |α (D.ell l) - aInf| ≤ C₃ * T.coup M l + δ :=
    hMmob M ((le_max_left _ _).trans hM) hM₁ A Z G hF
  have hWidth' : 1 ≤ u^2*D.ell j := by rw [hjm]; exact hWidth
  have hLcRange (t : ℕ) (hlt : l ≤ t) (htM : t ≤ M) :
      0 ≤ T.coup M t ∧ T.coup M t ≤ Lc*u :=
    ⟨(div_nonneg hc.le (by positivity)).trans (hCoup t htM).1,
      (hCoup t htM).2.trans (hCoupRange t hlt)⟩
  have hFinBand : D.ell j ^ 2 * (sqNorm μ (wave 0)).toReal⁻¹ ≤ δ :=
    (mul_le_mul (pow_le_pow_left₀ (pow_nonneg hb₀.le _) (hsy.trans hR.2) 2)
      hXi (inv_nonneg.mpr ENNReal.toReal_nonneg) (by positivity)).trans hFin
  have hClipped := finish_band_pairing h3 h12 h16 h23 h24 h25 hD hCons D hκ hb₃ hOdd g hg T M hM₁
    i d l q hjd hq hlq hiq δ u σ σ₀ K K₀ B₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ Lc U HTop aInf
    hδ hδ₁ hδroot hu huδ (huδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (huδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    hσ₀ hσ.1 hσone hK hK₀ hB₁ hC₂ hC₃ hC₄ hC₅ hC₆ hC₇ hC₈ hLc hU
    (by dsimp only [HTop]; positivity) haInf hqLag hLag hKap hWidth' hLcRange
    hLift hTel hAv hIns hRound hVar hDen hiReg A Z G hF hFinBand hMobMid F GF GF₂ hGF hGF₂ hGFNorm'
    (hEnergy'.trans (add_le_add le_rfl hδ₁)) J hJ v clip hside hg2.1 hg2.2
    (by simpa only [Gs, Complex.ofReal_inv] using hGs) (by simpa only [Gs, Complex.ofReal_inv] using hG₁')
  have hClipped' : Real.sqrt σ * ‖first clip.clipped - (aInf : ℂ) * second clip.clipped‖ ≤
      (aInf*SpinTop + 2*K*Ag*(C₃*Lc+2)) * Real.sqrt δ := by
    have hConst : clipped_pairing_constant σ₀ K K₀ B₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ Lc U HTop aInf =
        aInf*SpinTop + 2*K*Ag*(C₃*Lc+2) := by
      unfold clipped_pairing_constant
      rfl
    rw [hConst] at hClipped
    simpa only [first,second,Gs,G₂,G₁,Gi,Complex.ofReal_inv] using hClipped
  have hTot := clipped_terminal_pairing_le target (first v - (aInf : ℂ) * second v)
    (first clip.clipped - (aInf : ℂ) * second clip.clipped) (Real.sqrt_nonneg σ) hRaw hClip hClipped'
  refine hTot.trans ?_
  have hδNet : Net * Real.sqrt δ ≤ ε := by
    calc
      _ ≤ Net * (ε/(1+Net)) := mul_le_mul_of_nonneg_left hδeps hNet
      _ = Net*ε/(1+Net) := (mul_div_assoc _ _ _).symm
      _ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hε.le])
  have hclipδ : ClipTop * δ ≤ ClipTop * Real.sqrt δ :=
    mul_le_mul_of_nonneg_left hδroot (by dsimp only [ClipTop]; positivity)
  have he : ClipTop * Real.sqrt δ + (aInf*SpinTop+2*K*Ag*(C₃*Lc+2))*Real.sqrt δ =
      Net * Real.sqrt δ := by dsimp only [Net]; ring
  have hErrors := (add_le_add hclipδ (le_rfl (a := (aInf*SpinTop+2*K*Ag*(C₃*Lc+2))*Real.sqrt δ))).trans
    (he.le.trans hδNet)
  linarith only [hErrors]

end Phi44.Proofs
