module

public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.MeasureTheory.Measure.Tilted
import Phi44.Proofs.S1314.Cubic.LowRateTerms
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.Cubic.ResponseIncrement
import Phi44.Proofs.S1314.Cubic.GradientTransfer
import Phi44.Proofs.S1314.Cubic.FormIntegration
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Small-rate bound for the cubic source

We take the same length in both tested equations. The first and fourth
pairings in the resulting identity use the response at that length.
The last pairing splits the averaged gradient at length `ℓ_j`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace Phi44.Proofs

private theorem cubic_lowRate_odd : TunedSetup.Eventually (fun D => Odd D.b) := by
  unfold TunedSetup.Eventually
  exact Eventually.of_forall fun _ => Eventually.of_forall fun b _ hb =>
    Eventually.of_forall fun _ _ _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hb

private theorem cubic_lowRate_scale {u ℓ : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hℓ : 0 < ℓ) :
    let R := ℓ / Real.sqrt u
    ℓ ≤ R ∧ ℓ ^ 2 / R ^ 2 = u ∧ Real.log (R / ℓ) = Real.log (1 / u) / 2 := by
  intro R
  have hr := Real.sqrt_pos.2 hu
  have hr₁ := Real.sqrt_le_one.mpr hu₁
  refine ⟨le_div_self hℓ.le hr hr₁, ?_, ?_⟩
  · dsimp [R]
    rw [div_pow, div_div_eq_mul_div, Real.sq_sqrt hu.le]
    exact mul_div_cancel_left₀ u (pow_ne_zero _ hℓ.ne')
  · have he : R / ℓ = (Real.sqrt u)⁻¹ := by dsimp [R]; field_simp
    rw [he, Real.log_inv, Real.log_sqrt hu.le, one_div, Real.log_inv]
    ring

private theorem cubic_lowRate_symbol {N : ℕ} [NeZero N] (ℓ : ℝ) :
    blockSymbol ℓ (0 : TorusSite N) = 1 := by
  simp [blockSymbol, torusMomentum, omegaSymbol]

private theorem cubic_lowRate_enorm_neg {X : Type} (μ : Measure (X → ℝ)) (f : (X → ℝ) → ℂ) :
    sqNorm μ (fun φ => -f φ) = sqNorm μ f := by
  simp only [sqNorm, enorm_neg]

/-- At small positive rate the normalized source resolvent has at most
the logarithmic growth in (e.lowrate), paper lines 4821–4839. -/
public theorem cubic_lowRate_of
    (hT : TunedMass.Stmt) (hS : SourceResolvent.Stmt) (hForm : FormResolvent.ExistsUnique.Stmt)
    (hGauss : GaussianChainComparison.Stmt) (hR : ResponseUpToWavelength.Stmt)
    (hI : ResponseIdentities.Stmt) (hComp : ResponseComparison.Stmt)
    (hTest : TestedEquation.Stmt) (hAvg : AveragedGradients.Stmt)
    (hFam : ResponseFamily.ExistsUnique.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ (j : ℕ) (hj : j ≤ M),
      ∀ u ∈ Ioc (0 : ℝ) 1, 0 < T.coup M j → T.coup M j ≤ u →
      D.ell j / Real.sqrt u ≤ D.ell M →
      let μ := T.law M j
      let k : TorusSite (D.side M) := 0
      let S := sectorPerp μ (foldMomentum k)
      let z := (depthChain D.b D.Q M (T.lam M) g).source k j hj
      ∀ f v, IsFormResolvent μ S u z f v →
        Real.sqrt u * Real.sqrt (sqNorm μ f).toReal ≤ C * T.coup M j * (1 + Real.log (1 / u)) := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and cubic_lowRate_odd
    (MobilityAux.tunedEventually_and (cubic_response_increment hT hR hI hComp)
      (MobilityAux.tunedEventually_and hR (MobilityAux.tunedEventually_and hTest
        (MobilityAux.tunedEventually_and hAvg (MobilityAux.tunedEventually_and hGauss hS))))))
  intro D ⟨hb, ⟨K, hK, hInc⟩, ⟨Kr, hKr, hResp⟩, ⟨Ct, hCt, hTest⟩, ⟨Ca, hCa, hAvg⟩, ⟨_, _, hDom⟩, hSource⟩
  refine ⟨K * (1 + 2 * Ct) + Ct * (Ca * Kr), by positivity, ?_⟩
  filter_upwards [hInc, hResp, hTest, hAvg, hDom, hSource, self_mem_nhdsWithin] with g hInc hResp hTest hAvg hDom hSource hg
  intro T M hM j hj u hu hgj hgju hRmax μ k S z f v hf
  let Ch := depthChain D.b D.Q M (T.lam M) g
  let μs := spinLaw D.b D.Q M (T.lam M) g
  let ℓ := D.ell j
  let d := Real.sqrt u
  let R := ℓ / d
  let gj := T.coup M j
  let L := Real.log (1 / u)
  have hd : 0 < d := Real.sqrt_pos.2 hu.1
  have hℓ : 0 < ℓ := pow_pos (Nat.cast_pos.mpr D.b_pos) _
  have hRp : 0 < R := div_pos hℓ hd
  have hLp : 0 ≤ L := Real.log_nonneg (one_le_one_div hu.1 hu.2)
  obtain ⟨hℓR, hrate, hlog⟩ := cubic_lowRate_scale hu.1 hu.2 hℓ
  have hR : R ∈ Icc ℓ (D.ell M) := ⟨hℓR, hRmax⟩
  by_cases hn : 0 < (sqNorm μ f).toReal
  · let test : TorusField (D.levSide M j) → ℂ := (Real.sqrt (sqNorm μ f).toReal)⁻¹ • f
    let Y := wave (foldMomentum k : TorusSite (D.levSide M j))
    let LY : TorusField (D.levSide M j) → ℂ := generator (flowEnergy D.b D.Q M (T.lam M) g j) Y
    have hYm : MemLp Y 2 μ := hf.2.1.1
    have htS : test ∈ S := (cubicSectorSubmodule μ (foldMomentum k) hYm).smul_mem _ hf.2.1
    have htN : sqNorm μ test = 1 := cubic_normalize_sqNorm μ f hf.2.2.1.1 hn
    obtain ⟨A, Z, G, hF⟩ := (hFam (D.side M) (T.lam M) g hg k).2.2.1
    have hX : MemLp (wave k) 2 μs := (hFam (D.side M) (T.lam M) g hg k).1
    let W := fun r => nonlinearResponse μs (wave k) (Z r)
    let α := fun r => responseCoeff μs (wave k) (Z r)
    let P : TorusField (D.levSide M j) → ℂ := Ch.spinsTo j hj (wave k)
    let B : ℝ := ℓ / (sqNorm μs (wave k)).toReal
    obtain ⟨hW, hα, hαlog, hGV⟩ := hInc T M hM A Z G hF j hj R hR
    have hdom := (hDom T M j j hM le_rfl hj).1
    obtain ⟨f₀, v₀, h₀⟩ := (hForm _ _ ((T.isFlowCoords M hM).choose_spec j hj _ rfl).1.2.2.1.continuous
      (hdom.1 j hj) (foldMomentum k) hYm u hu.1 test htS.2.1).1
    change IsFormResolvent μ S u test f₀ v₀ at h₀
    have hrate' : ((D.b : ℝ) ^ j) ^ 2 / R ^ 2 = u := hrate
    have hEqTest := hTest T M hM k A Z G hF j hj 1 (by norm_num) R hRp
      (hrate'.symm ▸ hgju) test htS htN.le f₀ v₀ (by rw [one_mul, hrate']; exact h₀)
    obtain ⟨h₀gen, h₀norm, htested, htestedR⟩ := hEqTest
    obtain ⟨L₀, hL₀⟩ := h₀gen
    have hL₀bound := h₀norm L₀ hL₀
    have hRtested := htestedR L₀ hL₀ R hRp
    have hBk : blockSymbol ℓ k = 1 := cubic_lowRate_symbol _
    have hP := (cubic_spinsTo_contraction hCons D.b D.Q M (T.lam M) g hg j hj (wave k) hX).1
    have hsource : z = perpPart μ Y (LY + (B : ℂ) • P) := by
      change Ch.source k j hj = _
      unfold ObservationChain.source
      change perpPart μ Y (fun φ => (blockSymbol ℓ k : ℂ) * LY φ + (B : ℂ) * P φ) = _
      rw [hBk, Complex.ofReal_one]
      funext φ
      simp only [one_mul]
      rfl
    have hpair : l2Inner μ f₀ ((α R : ℂ) • LY + (B : ℂ) • P) =
        l2Inner μ f₀ z + ((α R : ℂ) - 1) * l2Inner μ f₀ LY :=
      (cubic_source_pairing μ (foldMomentum k) (B : ℂ) (α R : ℂ) h₀.2.1 hf.1 hP hsource).2
    have hdual := cubic_test_normalized_source hf hn h₀
    let U : TorusField (D.side M) → TorusSite (D.side M) → ℂ := fun φ x => G R φ x - G ℓ φ x
    let V : TorusField (D.side M) → TorusSite (D.side M) → ℂ := fun φ x => G ℓ φ x - waveCoeff k x
    let Dblock : (TorusField (D.side M) → TorusSite (D.side M) → ℂ) →
        TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ :=
      fun H => Ch.spinsToField j hj fun φ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * H φ x
    have hid : (Real.sqrt (sqNorm μ f).toReal : ℂ) =
        l2Inner μ test (Ch.spinsTo j hj (W R)) / (ℓ : ℂ) -
        l2Inner μ (fun φ => -L₀ φ) (Ch.spinsTo j hj (W R)) / (ℓ : ℂ) +
        l2InnerField μ v₀ (Dblock (U + V)) := by
      have ht : l2Inner μ test (Ch.spinsTo j hj (W R)) / (ℓ : ℂ) -
          l2InnerField μ v₀ (Ch.gradDifference j hj 1 (W R)
            (nonlinearResponseGrad μs (wave k) (Z R) (G R) (waveCoeff k))) =
        l2Inner μ f₀ ((α R : ℂ) • LY + (B : ℂ) • P) := by
        let Xn : ℝ := (sqNorm μs (wave k)).toReal
        have hprod : (fun φ => (α R : ℂ) * (blockSymbol ℓ k : ℂ) * LY φ +
            (ℓ : ℂ) * P φ / (Xn : ℂ)) = (α R : ℂ) • LY + (B : ℂ) • P := by
          funext φ
          rw [hBk]
          simp only [Complex.ofReal_one, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change _ = (α R : ℂ) * LY φ + ((ℓ / Xn : ℝ) : ℂ) * P φ
          rw [Complex.ofReal_div]
          ring
        change _ = (1 : ℂ) * l2Inner μ f₀ (fun φ =>
          (α R : ℂ) * (blockSymbol ℓ k : ℂ) * LY φ + (ℓ : ℂ) * P φ / (Xn : ℂ)) at htested
        rw [one_mul, hprod] at htested
        exact htested
      have heq : U + V = fun φ x => G R φ x - waveCoeff k x := by
        funext φ x
        simp only [Pi.add_apply, U, V, sub_add_sub_cancel]
      have htR : l2InnerField μ v₀ (Ch.gradDifference j hj 1 (W R)
            (nonlinearResponseGrad μs (wave k) (Z R) (G R) (waveCoeff k))) =
          l2Inner μ (fun φ => -L₀ φ) (Ch.spinsTo j hj (W R)) / (ℓ : ℂ) -
          l2InnerField μ v₀ (Dblock (U + V)) -
          ((α R - 1 : ℝ) : ℂ) * l2Inner μ f₀ LY := by
        rw [heq]
        change _ = l2Inner μ (fun φ => -L₀ φ) (Ch.spinsTo j hj (W R)) / (ℓ : ℂ) -
          (1 : ℂ) * l2InnerField μ v₀ (Dblock (fun φ x => G R φ x - waveCoeff k x)) -
          (1 : ℂ) * ((α R - 1 : ℝ) : ℂ) * (blockSymbol ℓ k : ℂ) * l2Inner μ f₀ LY at hRtested
        rw [hBk, Complex.ofReal_one, one_mul, one_mul, mul_one] at hRtested
        exact hRtested
      rw [hpair] at ht
      rw [← hdual]
      simp only [Complex.ofReal_sub, Complex.ofReal_one] at htR
      linear_combination -ht - htR
    have hG_R := (hF R hRp).2.1.2.1
    have hG_ℓ := (hF ℓ hℓ).2.1.2.1
    have hU (x : TorusSite (D.side M)) : MemLp (fun φ => U φ x) 2 μs :=
      (hG_R x).sub (hG_ℓ x)
    have hV (x : TorusSite (D.side M)) : MemLp (fun φ => V φ x) 2 μs := by
      have hm : MemLp (fun _ : TorusField (D.side M) => waveCoeff k x) 2 μs := by
        change MemLp _ 2 ((volume : Measure (TorusField (D.side M))).tilted
          (fun φ => -gibbsEnergy (D.side M) (T.lam M) g φ))
        exact memLp_const _
      exact (hG_ℓ x).sub hm
    have hUblock := cubic_spinsTo_block_contraction hCons D.b D.Q M hb (T.lam M) g hg j hj U hU
    have hVblock := cubic_spinsTo_block_contraction hCons D.b D.Q M hb (T.lam M) g hg j hj V hV
    have homega : omegaSymbol (torusMomentum (0 : TorusSite (levelSide D.Q D.b M 0))) = 0 := by
      simp [torusMomentum, omegaSymbol]
    have hRespHyp := (hResp T M hM j hj 0 (by rw [homega]; positivity) A Z G hF).1
    have hAverage := (hAvg T M hM 0 A Z G hF j (fun i => Kr * T.coup M i)
      hRespHyp j le_rfl j le_rfl hj).1
    have hVa : sqNormField μ (Dblock V) ≤ ENNReal.ofReal ((Ca * Kr * gj) ^ 2) := by
      refine (cubic_spinsTo_block_after_average hCons D.b D.Q M hb
        (T.lam M) g hg j hj V hV).trans ?_
      simp only [sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one] at hAverage
      rw [mul_assoc]
      exact hAverage
    have huNorm : Real.sqrt (sqNormField μ (Dblock U)).toReal ≤ K * gj * (1 + L) := by
      have hlog' := hlog
      have hh : α R - α ℓ ≤ (K * gj) ^ 2 * L := by
        change α R - α ℓ ≤ _ at hαlog
        rw [hlog'] at hαlog
        linarith only [hαlog]
      have hcoeff : (K * gj) ^ 2 * L ≤ (K * gj * (1 + L)) ^ 2 := by
        rw [mul_pow (K * gj) (1 + L)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [hLp, sq_nonneg L]
      exact cubic_sqrt_toReal_le (by positivity)
        (hUblock.2.trans (hGV.trans (ENNReal.ofReal_le_ofReal (hh.trans hcoeff))))
    have hvNorm := cubic_sqrt_toReal_le (by positivity : 0 ≤ Ca * Kr * gj) hVa
    have hWRspin : MemLp (W R) 2 μs := (hF R hRp).2.1.1.sub (hX.const_mul _)
    have hWR := cubic_spinsTo_contraction hCons D.b D.Q M (T.lam M) g hg j hj (W R) hWRspin
    have hWRnorm := cubic_sqrt_toReal_le (by positivity : 0 ≤ K * gj * R) (hWR.2.trans hW)
    rw [hrate'] at hL₀bound
    change u * Real.sqrt (sqNorm μ f₀).toReal + d * Real.sqrt (sqNormField μ v₀).toReal +
      Real.sqrt (sqNorm μ L₀).toReal ≤ Ct at hL₀bound
    have hv₀ : d * Real.sqrt (sqNormField μ v₀).toReal ≤ Ct := by
      linarith only [hL₀bound, mul_nonneg hu.1.le (Real.sqrt_nonneg (sqNorm μ f₀).toReal),
        Real.sqrt_nonneg (sqNorm μ L₀).toReal]
    have hLn : Real.sqrt (sqNorm μ L₀).toReal ≤ Ct := by
      linarith only [hL₀bound, mul_nonneg hu.1.le (Real.sqrt_nonneg (sqNorm μ f₀).toReal),
        mul_nonneg hd.le (Real.sqrt_nonneg (sqNormField μ v₀).toReal)]
    have hsplit : l2InnerField μ v₀ (Dblock (U + V)) = l2InnerField μ v₀ (Dblock U) +
        l2InnerField μ v₀ (Dblock V) :=
      cubic_block_pairing_add hCons D.b D.Q M (T.lam M) g hg j hj U V hU hV v₀ h₀.2.2.1.2.1
    rw [hsplit] at hid
    have hnormid := congrArg norm hid
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnormid
    have h1 := cubic_l2Inner_bound htS.2.1 hWR.1
    rw [htN, ENNReal.toReal_one, Real.sqrt_one, one_mul] at h1
    have h2 : ‖l2Inner μ (fun φ => -L₀ φ) (Ch.spinsTo j hj (W R))‖ ≤
        Real.sqrt (sqNorm μ L₀).toReal * Real.sqrt (sqNorm μ (Ch.spinsTo j hj (W R))).toReal :=
      cubic_lowRate_enorm_neg μ L₀ ▸ cubic_l2Inner_bound hL₀.2.1.neg hWR.1
    have h3 := cubic_l2InnerField_bound h₀.2.2.1.2.1 hUblock.1
    have h4 := cubic_l2InnerField_bound h₀.2.2.1.2.1 hVblock.1
    have h₃ : d * ‖l2InnerField μ v₀ (Dblock U)‖ ≤ Ct * (K * gj * (1 + L)) := by
      refine (mul_le_mul_of_nonneg_left h3 hd.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hv₀ huNorm (Real.sqrt_nonneg _) hCt.le
    have h₄ : d * ‖l2InnerField μ v₀ (Dblock V)‖ ≤ Ct * (Ca * Kr * gj) := by
      refine (mul_le_mul_of_nonneg_left h4 hd.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hv₀ hvNorm (Real.sqrt_nonneg _) hCt.le
    have hfirst : d * (K * gj * R / ℓ) = K * gj := by dsimp [R]; field_simp
    have hsec : d * (Ct * (K * gj * R) / ℓ) = Ct * (K * gj) := by dsimp [R]; field_simp
    change d * Real.sqrt (sqNorm μ f).toReal ≤ (K * (1 + 2 * Ct) + Ct * (Ca * Kr)) * gj * (1 + L)
    rw [hnormid]
    refine (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))) hd.le).trans ?_
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le, mul_add]
    have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h1.trans hWRnorm) hℓ.le) hd.le
    have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (h2.trans (mul_le_mul hLn hWRnorm (Real.sqrt_nonneg _) hCt.le)) hℓ.le) hd.le
    rw [hfirst] at h₁
    rw [hsec] at h₂
    exact (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans (by
      have h := mul_nonneg hLp (show 0 ≤ (K + Ct * K + Ct * (Ca * Kr)) * gj by positivity)
      nlinarith only [h])
  · have hz : (sqNorm μ f).toReal = 0 := le_antisymm (not_lt.mp hn) ENNReal.toReal_nonneg
    rw [hz, Real.sqrt_zero, mul_zero]
    positivity

end Phi44.Proofs
