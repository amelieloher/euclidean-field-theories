module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsLiftGradientWeak
import Phi44.Proofs.S1314.Source.PreparedWave
import Phi44.Proofs.S1314.Source.TestConditioning
import Phi44.Proofs.S1314.Source.RemainderLevel
import Phi44.Proofs.S1314.Source.RemainderTelescope
import Phi44.Proofs.S1314.Source.SmoothPrediction
import Phi44.Proofs.S1314.Source.OddPrediction
import Phi44.Proofs.S1314.Source.LiftedTranslation
import Phi44.Proofs.S1314.Source.LiftNorm
import Phi44.Proofs.S1314.Source.PredictionEnergy
import Phi44.Proofs.S1314.Source.ShiftScale
import Phi44.Proofs.S1314.Source.SpinShift
import Phi44.Proofs.S1314.Source.Exponents
import Phi44.Proofs.S1314.Source.FinishRates
import Phi44.Proofs.S1314.Source.Rough
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.TwoGrad.DepthWindow
import Phi44.Proofs.S1314.TwoGrad.LagRatios
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Testing.Response

/-! Lemma 13.4, prediction beyond the wavelength, paper lines 4557–4624. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

open Source S12Testing TwoGrad MobilityAux

private theorem sqrt_sqNorm_bound {s : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : s ≤ ENNReal.ofReal (a ^ 2)) : Real.sqrt s.toReal ≤ a := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq ha)

private theorem translation_gain {b d K σ a ℓ u : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (ha : 0 ≤ a) (hℓ : 0 < ℓ)
    (hσ : σ ≤ 5 * b * b ^ (-d)) (hu : u ≤ K * σ * (a / ℓ) ^ 2) :
    Real.sqrt u ≤ Real.sqrt (K * (5 * b)) * b ^ (-(d / 2)) * (a / ℓ) := by
  have hr : (b ^ (-(d / 2))) ^ 2 = b ^ (-d) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le]
    congr 1
    norm_num
  have h := hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hK) (sq_nonneg _))
  have hpos : 0 ≤ Real.sqrt (K * (5 * b)) * b ^ (-(d / 2)) * (a / ℓ) := by positivity
  apply (Real.sqrt_le_sqrt (h.trans_eq ?_)).trans_eq (Real.sqrt_sq hpos)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hr]
  ring

private theorem extend_prediction_constant {C E g r x : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    ENNReal.ofReal ((E * g * r) ^ 2 * x) ≤ ENNReal.ofReal (((C + E) * g * r) ^ 2 * x) := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hx)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hg) hr

/-- Lemma 13.4 on the tuned tori. -/
public theorem predictionBeyondWavelength_of (h1 : Phi44.FlowExports.Stmt) (h2 : Phi44.TunedMass.Stmt)
    (h3 : Phi44.PredictEqSpinsTo.Stmt) (h4 : Phi44.SpinsToDomain.Stmt) (h5 : Phi44.TorusGaussianDomination.Stmt)
    (h6 : Phi44.ResponseIdentities.Stmt) (h7 : Phi44.ResponseUpToWavelength.Stmt)
    (h8 : Phi44.ResponseComparison.Stmt) (h9 : Phi44.AveragedGradients.Stmt) (_h10 : Phi44.LiftGradient.Stmt)
    (h11 : Phi44.LiftLaw.Stmt) (h12 : Phi44.ConditionalChainRule.Stmt) (h13 : Phi44.TransferOfGradients.Stmt)
    (h14 : Phi44.InfraredBound.Stmt) (_h15 : Phi44.GaussianReference.alias.Stmt) (h16 : Phi44.LevelLawChain.Stmt)
    (h17 : Phi44.ResponseFamily.ExistsUnique.Stmt) (h18 : Phi44.TransferMatrix.ExistsUnique.Stmt)
    (h19 : Phi44.SpinPotential.Regular.Stmt) (h20 : Phi44.ChainConsistency.Stmt)
    (_h21 : Phi44.ChainDomination.Stmt) : Phi44.PredictionBeyondWavelength.Stmt := by
  have hDomain := flowDomain_from_levelLaw h16
  have hLift := Phi44.Proofs.liftGradientWeak
  have hAll := tunedEventually_and
    (tuned_source_bounds h1 h2 h3 h14 h7 h8 h9 h4 h16 h18 h19)
    (tunedEventually_and (tuned_test_conditioning hDomain h20 h13 h12) (prediction_entry_levels h1 h3))
  unfold PredictionBeyondWavelength.Stmt
  unfold TunedSetup.Eventually at hAll ⊢
  filter_upwards [hAll, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with κ hAll hκ
  filter_upwards [hAll, eventually_ge_atTop (5 : ℕ)] with b hbData hb
  intro bpos ho
  filter_upwards [hbData bpos ho] with θ hθ
  intro Q Qpos hr
  filter_upwards [hθ Q Qpos hr] with Cbar hCbar
  filter_upwards [hCbar] with K' hData
  obtain ⟨⟨ρ, hρ, C, hC, S, hS, B, hB, hWaves⟩,
    ⟨Ctest, hCtest, hTests⟩, E, hE, hEntry⟩ := hData
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', bpos, Qpos⟩
  let : NeZero b := ⟨bpos.ne'⟩
  let : NeZero Q := ⟨Qpos.ne'⟩
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans hb₁
  obtain ⟨Kshift, hKshift, hShift⟩ := lifted_translation_bound h11 hDomain h20 h5 hLift hS
    (show 0 < ρ / 2 by positivity)
  let L := Real.sqrt (Kshift * (5 * (b : ℝ)))
  let K := C + C ^ 3 + 2 * C ^ 2 * (1 + B)
  let θsum := 2 + ((b : ℝ) ^ κ - 1)⁻¹
  let Krem := K + θsum * K * (2 * Ctest)
  have hθsum : 0 ≤ θsum := by
    dsimp only [θsum]
    have h := (sub_nonneg.mpr (Real.one_le_rpow hb₁.le hκ.1.le) : 0 ≤ (b : ℝ) ^ κ - 1)
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCK : C ≤ K := by
    dsimp only [K]
    nlinarith only [show 0 ≤ C ^ 3 by positivity, show 0 ≤ 2 * C ^ 2 * (1 + B) by positivity]
  have hKrem : 0 ≤ Krem := by dsimp [Krem]; positivity
  let Csq := C ^ 3 + C ^ 4 + Krem * C * L * (b : ℝ) ^ κ + 2 * Krem * C
  have hRates := finish_prediction_rates hb₁.le hκ.1.le hκ.2.le hC hKrem (show 0 ≤ L by positivity)
  let Cfinal := Real.sqrt Csq + E
  refine ⟨Cfinal, by dsimp only [Cfinal]; positivity, ?_⟩
  filter_upwards [hWaves, hTests, hEntry, self_mem_nhdsWithin] with g hWaves hTests hEntry (hg : 0 < g)
  intro T j
  refine ⟨max 1 ((5 * j + 3) / 4), ?_⟩
  intro M hM₀ hM hj k hk i hij
  let Ch := depthChain b Q M (T.lam M) g
  let μ : Measure (TorusField (D.side M)) := T.gibbs M
  let ν (n : ℕ) : Measure (TorusField (D.levSide M n)) := T.law M n
  let X := wave k
  let gi := T.coup M i
  let x := Real.sqrt (sqNorm μ X).toReal
  let R := D.ell i
  let d : ℝ := (j : ℝ) - i
  by_cases hnear : j ≤ i + 1
  · have hh := hEntry T M hM j hj k hk hij hnear
    have hg₀ : 0 ≤ gi := by
      obtain ⟨_, _, _, h⟩ := hWaves T M hM
      exact (h k hk (hij.trans hj)).1.le
    exact hh.trans (extend_prediction_constant (Real.sqrt_nonneg Csq) hE.le hg₀ (by positivity) ENNReal.toReal_nonneg)
  have hfar : i + 2 ≤ j := by omega
  have hi : i ≤ M := hij.trans hj
  let lag := (5 * (j - i) + 3) / 4
  obtain ⟨_, hcut₀, hlag₁, hlag₂⟩ := source_lag_bounds i j hij
  have hcut : i + lag ≤ M := hcut₀.trans ((le_max_right _ _).trans hM₀)
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hdcast : d = ((j - i : ℕ) : ℝ) := (Nat.cast_sub hij).symm
  have hlag₁' : 5 * d / 4 ≤ (lag : ℝ) := hdcast.symm ▸ hlag₁
  have hlag₂' : (lag : ℝ) ≤ 5 * d / 4 + 1 := hdcast.symm ▸ hlag₂
  have hR : 0 < R := pow_pos hb₀ _
  have hℓj : 0 < D.ell j := pow_pos hb₀ _
  have hℓeq : D.ell j = R * (b : ℝ) ^ d := by
    rw [hdcast, Real.rpow_natCast]
    change (b : ℝ) ^ j = (b : ℝ) ^ i * (b : ℝ) ^ (j - i)
    rw [← pow_add, Nat.add_sub_of_le hij]
  obtain ⟨⟨J, hJ⟩, hMom, hReg, hBounds⟩ := hWaves T M hM
  obtain ⟨hgi, hxR, hBounds⟩ := hBounds k hk hi
  obtain ⟨hX, hXpos, ⟨A, Z, G, hFam⟩, _⟩ := h17 (D.side M) (T.lam M) g hg k
  have hxSqPos : 0 < (sqNorm μ X).toReal :=
    ENNReal.toReal_pos hXpos.ne' (scalar_sqNorm_ne_top hX)
  have hx : 0 < x := Real.sqrt_pos.mpr hxSqPos
  have hxSq : x ^ 2 = (sqNorm μ X).toReal := Real.sq_sqrt hxSqPos.le
  let W := nonlinearResponse μ X (Z R)
  have hZ := (hFam R hR).2.1
  have hW : MemLp W 2 μ := by
    change MemLp (Z R - (responseCoeff μ X (Z R) : ℂ) • X) 2 μ
    exact hZ.1.sub (hX.const_smul _)
  have hμ := (hDomain b Q M (T.lam M) g hg).1
  have hCoords (y : TorusSite (D.side M)) : MemLp (fun φ => (φ y : ℂ)) 2 μ := by
    have hh := S12Exist.torusPower_memLp (T.lam M) g hg hμ y 1
    simp only [pow_one] at hh
    exact Complex.ofRealCLM.comp_memLp' hh
  obtain ⟨hWbound, hLevels⟩ := hBounds A Z G hFam
  let U := predictionPerp b Q M (T.lam M) g j k
  let a := C * gi * (b : ℝ) ^ (-(1 - κ) * d) * x
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  obtain ⟨hAE, hSmooth, hNorm, hGrad, hThird, hGen, hYpos, _, hForce, hAvg, hSymbol⟩ := hLevels j hj hij
  have hν := (hDomain b Q M (T.lam M) g hg).2.2.1 j hj
  obtain ⟨hU, hUnorm, hUgrad⟩ := smooth_prediction_weakGrad (hReg j hj).1.continuous hν
    hSmooth hAE ha hNorm hGrad
  have hOdd := predictionPerp_odd b Q M (T.lam M) g (fun n hn => (hReg n hn).2.1) k j hj
  obtain ⟨l, m, hm, hmj, hmWidth, hmphase⟩ := quarterShift_at_level (b := b) hb hk j hfar
  let shift : TorusSite (D.side M) := m • unitSite l
  let F := forwardFromLevel Ch j hj U
  let u := F - F ∘ torusShiftField shift
  have hQ₂ : 2 ≤ Q := by obtain ⟨k, hk⟩ := hr.2.2.1; omega
  have hEven : Even (D.side M) := hr.2.2.1.mul_right _
  obtain ⟨_, hSides⟩ := tuned_sides (D := D) (show 3 ≤ b by omega) hQ₂ hM
  have hSide₄ : 4 ≤ D.side M := by obtain ⟨k, hk⟩ := hEven; omega
  obtain ⟨V, hTest, hV⟩ := hShift hg ho hEven hSide₄ hMom j hj (hSides j) m hm hmj l a ha U
    hSmooth hOdd hThird hU hUgrad
  have hVbound : Real.sqrt (sqNormField μ V).toReal ≤ L * (b : ℝ) ^ (-(d / 2)) * (a / D.ell j) :=
    translation_gain hb₀ hKshift.le ha hℓj hmWidth hV
  obtain ⟨hF, hFnorm⟩ := forward_level_norm hDomain h20 (b := b) (Q := Q) (M := M)
    (mass := T.lam M) hg j hj U hU.1
  have hShiftLaw : MeasurePreserving (torusShiftField shift) μ μ := spin_shift_preserving (T.lam M) g shift
  have hTestNorm : Real.sqrt (sqNorm μ u).toReal ≤ 2 * a :=
    (translated_difference_norm hF shift hShiftLaw).trans (mul_le_mul_of_nonneg_left (hFnorm.trans hUnorm) (by norm_num))
  have hSector : InSector μ k W := nonlinearResponse_inSector hμ k hR hX (hFam R hR)
  have hPair : ‖l2Inner μ F W‖ ≤ ‖l2Inner μ W u‖ :=
    sector_pairing_le_difference hW hF k shift hSector hShiftLaw hmphase
  let s := (R ^ 2)⁻¹ * x
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hLocal (n : ℕ) (hn : n ≤ M) (hin : i ≤ n)
      {f : TorusField (D.levSide M n) → ℂ} {v : TorusField (D.levSide M n) → TorusSite (D.levSide M n) → ℂ}
      (hf : IsWeakGrad (ν n) f v) :
      s * ‖l2Inner (ν n) f (Ch.spinsTo n hn W)‖ ≤ K * gi *
        ((b : ℝ) ^ (-(1 + 4 * κ) * ((n : ℝ) - i)) * Real.sqrt (sqNormField (ν n) v).toReal +
          (b : ℝ) ^ (-(1 - κ) * ((n : ℝ) - i)) * Real.sqrt (sqNorm (ν n) f).toReal) := by
    obtain ⟨_, _, hN, _, _, hY, hYp, hInv, hForce, hAvg, hSym⟩ := hLevels n hn hin
    have hrat : R / D.ell n = (b : ℝ) ^ (-((n : ℝ) - i)) := by
      rw [← Nat.cast_sub hin]
      exact length_ratio hb₀ (Nat.add_sub_of_le hin)
    have hRatio : x / D.ell n ≤ C * (b : ℝ) ^ (-((n : ℝ) - i)) := by
      calc
        _ ≤ C * R / D.ell n := div_le_div_of_nonneg_right hxR (pow_nonneg hb₀.le _)
        _ = _ := by rw [mul_div_assoc, hrat]
    have hPred := sqrt_sqNorm_bound (by positivity) hN
    exact remainder_level hDomain h20 hLift h6 h4 hg ho n hn k hFam hX hxSqPos hYp hCoords hY R hR
      hb₁.le hκ.1.le (sub_nonneg.mpr (Nat.cast_le.mpr hin)) hgi.le hC.le hB.le hInv hRatio hPred hAvg hSym hForce hf
  obtain ⟨hReverse, hFirst, hVar⟩ := hTests hg T M hM J hJ u V hTest
  have ht := remainder_telescope hDomain h20 hLift hg ho hb₁ hκ.1 hCtest.le hK hgi.le hs i lag hcut
    W u V hW hTest (hWbound.trans (mul_le_mul_of_nonneg_right hCK hgi.le)) hReverse (hFirst i hi) hVar hLocal
  change s * ‖l2Inner μ W u‖ ≤
    θsum * (K * gi * R * Real.sqrt (sqNormField μ V).toReal * (2 * Ctest)) * (b : ℝ) ^ (κ * (lag : ℝ)) +
      K * gi * (b : ℝ) ^ (-(1 - κ) * (lag : ℝ)) * Real.sqrt (sqNorm μ u).toReal at ht
  have hRest :
      (R ^ 2)⁻¹ * ‖l2Inner μ F W‖ ≤ x⁻¹ * Krem * gi *
        (R * (b : ℝ) ^ (κ * (lag : ℝ)) * (L * (b : ℝ) ^ (-(d / 2)) * (a / D.ell j)) +
          (b : ℝ) ^ (-(1 - κ) * (lag : ℝ)) * (2 * a)) := by
    have hS := (mul_le_mul_of_nonneg_left hPair hs).trans ht
    have hB := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hx.le)
    have hleft : x⁻¹ * (s * ‖l2Inner μ F W‖) = (R ^ 2)⁻¹ * ‖l2Inner μ F W‖ := by
      dsimp only [s]; field_simp [hx.ne']
    rw [hleft] at hB
    refine hB.trans ?_
    have h₀ : θsum * K * (2 * Ctest) ≤ Krem := le_add_of_nonneg_left hK
    have h₁ : K ≤ Krem := le_add_of_nonneg_right (by positivity)
    have ha₀ := mul_le_mul h₀ hVbound (Real.sqrt_nonneg _) hKrem
    have ha₁ := mul_le_mul h₁ hTestNorm (Real.sqrt_nonneg _) hKrem
    calc
      _ = x⁻¹ * (gi * R * (b : ℝ) ^ (κ * (lag : ℝ)) *
          ((θsum * K * (2 * Ctest)) * Real.sqrt (sqNormField μ V).toReal) +
          gi * (b : ℝ) ^ (-(1 - κ) * (lag : ℝ)) * (K * Real.sqrt (sqNorm μ u).toReal)) := by ring
      _ ≤ x⁻¹ * (gi * R * (b : ℝ) ^ (κ * (lag : ℝ)) *
          (Krem * (L * (b : ℝ) ^ (-(d / 2)) * (a / D.ell j))) +
          gi * (b : ℝ) ^ (-(1 - κ) * (lag : ℝ)) * (Krem * (2 * a))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha₀ (by positivity))
          (mul_le_mul_of_nonneg_left ha₁ (by positivity))) (by positivity)
      _ = _ := by ring
  have hEnergy := prediction_energy_bound hDomain h20 hLift h6 h4 hg ho j hj k hFam hX hxSqPos hYpos hGen R hR hU hAE
  have hUgrad' := (Real.sqrt_le_sqrt hUgrad).trans_eq (Real.sqrt_sq ha)
  have hEnergy' : (sqNorm (ν j) U).toReal / x ^ 2 ≤
      (D.ell j)⁻¹ * (a * (C * gi * (b : ℝ) ^ (-(4 * κ * d))) +
          (C * (b : ℝ) ^ (-d)) * a * (C * gi)) +
        x⁻¹ * Krem * gi * (R * (b : ℝ) ^ (κ * (lag : ℝ)) * (L * (b : ℝ) ^ (-(d / 2)) * (a / D.ell j)) +
          (b : ℝ) ^ (-(1 - κ) * (lag : ℝ)) * (2 * a)) := by
    rw [hxSq]
    exact hEnergy.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hUgrad' hAvg (Real.sqrt_nonneg _) ha)
        (mul_le_mul (mul_le_mul hSymbol hUnorm (Real.sqrt_nonneg _) (by positivity))
          hForce (Real.sqrt_nonneg _) (by positivity))) (by positivity)) hRest)
  have hfin := hRates.2 hd hlag₁' hlag₂' hgi.le hx hR hℓeq hxR hEnergy'
  rw [hxSq] at hfin
  have hEq : sqNorm (ν j) U = sqNorm (ν j) (perpPart (ν j) (wave (foldMomentum k)) (Ch.spinsTo j hj X)) :=
    lintegral_congr_ae (hAE.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h)
  change sqNorm (ν j) (perpPart (ν j) (wave (foldMomentum k)) (Ch.spinsTo j hj X)) ≤
    ENNReal.ofReal ((Cfinal * gi * (b : ℝ) ^ (-((1 + κ / 2) * d))) ^ 2 * (sqNorm μ X).toReal)
  have hFinite : sqNorm (ν j) U ≠ ∞ := scalar_sqNorm_ne_top hU.1
  have hFinal : ENNReal.ofReal ((Real.sqrt Csq * gi * (b : ℝ) ^ (-((1 + κ / 2) * d))) ^ 2 *
      (sqNorm μ X).toReal) ≤
      ENNReal.ofReal ((Cfinal * gi * (b : ℝ) ^ (-((1 + κ / 2) * d))) ^ 2 * (sqNorm μ X).toReal) := by
    have hh := extend_prediction_constant (C := E) (E := Real.sqrt Csq) (g := gi)
      (r := (b : ℝ) ^ (-((1 + κ / 2) * d))) (x := (sqNorm μ X).toReal)
      hE.le (Real.sqrt_nonneg Csq) hgi.le (Real.rpow_nonneg hb₀.le _) ENNReal.toReal_nonneg
    rw [add_comm E (Real.sqrt Csq)] at hh
    exact hh
  have hfin' : (sqNorm (ν j) U).toReal ≤
      (Real.sqrt Csq * gi * (b : ℝ) ^ (-((1 + κ / 2) * d))) ^ 2 * (sqNorm μ X).toReal := hfin
  exact hEq.symm.trans_le ((ENNReal.ofReal_toReal hFinite).symm.trans_le
    ((ENNReal.ofReal_le_ofReal hfin').trans hFinal))

end Phi44.Proofs
