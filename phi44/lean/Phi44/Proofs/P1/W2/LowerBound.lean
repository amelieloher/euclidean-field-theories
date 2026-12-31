module

public import Phi44.Statements.P1.WassersteinFreeField
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Phi44.Defs.P1.Sanity
import Phi44.Proofs.P1.W2.BumpBounds
import Phi44.Proofs.P1.W2.BumpMomentGap
import Phi44.Proofs.P1.W2.BumpSpan
import Phi44.Proofs.P1.W2.ContinuumCost
import Phi44.Proofs.P1.W2.LatticeVarianceGap
import Phi44.Proofs.P1.W2.StiffnessRange
import Phi44.Proofs.P1.W2.UnitCubes
import Phi44.Proofs.P1.W2.VarianceGap

/-! The volume-uniform lower bound in Corollary 1.2, paper lines 3407–3421. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

private theorem lower_of_commonGap {s : ℝ} {Q : Set (Fin 4 → ℝ)} {ι : Type}
    (S : Finset ι) (u : ι → TestFn Q) {B d V : ℝ}
    (hB : 0 < B) (hd : 0 ≤ d) (hV : 0 ≤ V) (hcard : V / 16 ≤ S.card)
    (hspan : ∀ a : ι → ℝ, sobolevNorm s (⇑(∑ i ∈ S, a i • u i) : (Fin 4 → ℝ) → ℝ) ^ 2 ≤
      ENNReal.ofReal (B * ∑ i ∈ S, a i ^ 2))
    (P₁ P₂ : Measure (SobolevDual s Q))
    (hgap : ∀ i ∈ S, ENNReal.ofReal d ≤
      eLpNorm (fun U => evalDual U (u i)) 2 P₁ - eLpNorm (fun U => evalDual U (u i)) 2 P₂) :
    ENNReal.ofReal (d * Real.sqrt V / (4 * Real.sqrt B)) ≤ dualWasserstein2 P₁ P₂ := by
  refine le_trans ?_ (wassersteinLowerFromTests S u hB hspan P₁ P₂)
  let G (i : ι) := eLpNorm (fun U => evalDual U (u i)) 2 P₁ -
    eLpNorm (fun U => evalDual U (u i)) 2 P₂
  have hsum : ENNReal.ofReal (V / 16 * d ^ 2) ≤ ∑ i ∈ S, (G i) ^ 2 := by
    calc
      _ ≤ ENNReal.ofReal ((S.card : ℝ) * d ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
      _ = ∑ _i ∈ S, ENNReal.ofReal d ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow hd]
      _ ≤ _ := Finset.sum_le_sum fun i hi => pow_le_pow_left' (hgap i hi) 2
  have hroot :
      ENNReal.ofReal (d * Real.sqrt V / (4 * Real.sqrt B)) =
        ENNReal.ofReal (V / 16 * d ^ 2 / B) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div hV,
      Real.sqrt_sq hd, show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], mul_comm (Real.sqrt V / 4)]
    congr 1
    ring
  rw [hroot, ENNReal.ofReal_div_of_pos hB]
  exact ENNReal.rpow_le_rpow (ENNReal.div_le_div hsum le_rfl) (by norm_num)

/-- A single coupling threshold and a single lower-bound coefficient work
for every exponent between one and two. -/
theorem wassersteinFreeField_lower_uniform (hCov : CriticalCovariance.Stmt)
    (hFlow : CriticalFlow.Stmt) (hStiff : FlowStiffnessEq.Stmt) (hExists : TunedFlowExists.Stmt)
    (hPoint : CriticalPoint.Stmt) (hRescale : RescaledFieldSobolevDual.Stmt)
    (hCont : ContinuumObjectsWellDefinedOnCubes.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ s : ℝ, 1 < s → s < 2 →
      ∀ g : ℝ, 0 < g → g ≤ g₀ → CriticalObjectsWellDefined g →
        ∃ R₀ : ℝ, ∀ (a : Fin 4 → ℝ) (L : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ), 1 ≤ L →
          let Q := cube a L O
          ∀ P : Measure (SobolevDual s Q), IsContinuumGFFLaw (stiffness g) P →
            ∀ R : ℝ, R₀ ≤ R →
              ENNReal.ofReal (c * Real.sqrt (volume Q).toReal * (g⁻¹ + Real.log R)⁻¹) ≤
                dualWasserstein2 ((criticalLaw g).map (rescaledDual s R Q)) P := by
  classical
  obtain ⟨g₁, hg₁, k, hk, hspec⟩ := criticalLatticeBumpVarianceGap hCov hFlow hStiff hExists hPoint
  obtain ⟨g₂, hg₂, hν⟩ := criticalStiffnessRange hFlow hStiff hExists
  obtain ⟨g₃, hg₃, Cp, hCp, cp, hcp, hpoint⟩ := hPoint
  obtain ⟨m, hm, B, hB, M, hM, hbump⟩ := exists_bumps_with_bounds hCont
  obtain ⟨N, hN, hnoise⟩ := latticeContinuumCouplingCost hRescale
    (by norm_num : 1 < (3 / 2 : ℝ)) (by norm_num : (3 / 2 : ℝ) < 2)
  let D := Real.sqrt ((N * 2) * B)
  let J := 2 * M * D + D ^ 2
  let A := k * m ^ 2 / 2
  let K := 2 * M + A + 1
  let c₀ := A / K
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hc₀ : 0 < c₀ := div_pos hA hK
  have hJ : 0 < J := by dsimp [J, D]; positivity
  refine ⟨min g₁ (min g₂ (min g₃ 1)), lt_min hg₁ (lt_min hg₂ (lt_min hg₃ zero_lt_one)),
    c₀ / (4 * Real.sqrt B), by positivity, fun s hs hs' g hg hsmall hw => ?_⟩
  have hg₁' := hsmall.trans (min_le_left _ _)
  have hg₂' := (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hg₃' := ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hgone : g ≤ 1 :=
    ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hνlo := (hν g hg hg₂').1
  have hνhalf : (1 / 2 : ℝ) ≤ stiffness g := (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hνlo
  have hνInv : (stiffness g)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hνhalf).trans_eq (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, hshift, _, _⟩ := hpoint g hg hg₃'
  obtain ⟨r, hr, herr⟩ := exists_varianceErrorThreshold (s := (3 / 2 : ℝ)) hg
    (by norm_num) (mul_pos hk (pow_pos hm _)) hJ
  refine ⟨max 16 r, fun a L O hL P hP R hR => ?_⟩
  let Q := cube a L O
  let den := g⁻¹ + Real.log R
  let LQ := rescaledDual s R Q
  have hR₁ : 16 ≤ R := (le_max_left 16 r).trans hR
  have hR₂ : r ≤ R := (le_max_right 16 r).trans hR
  have hR₃ : 1 ≤ R := hr.trans hR₂
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₃
  have hden : 0 < den := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg hR₃)
  have hden₁ : 1 ≤ den := by
    have hh := inv_anti₀ hg hgone
    rw [inv_one] at hh
    exact hh.trans (le_add_of_nonneg_right (Real.log_nonneg hR₃))
  obtain ⟨_, hLQ, hmQ⟩ := hRescale s (zero_le_one.trans hs.le) R hR₀ a L O
  obtain ⟨ι, S, b, hcard, hsub, hdisj⟩ := exists_packedUnitCubes a hL O
  choose u hnonneg hmass hsupport hnorm₂ hnorm₃ hvar using fun i : ι => hbump (b i) O
  let v (i : ι) : TestFn Q :=
    if hi : i ∈ S then ⟨u i, (u i).contDiff, (u i).hasCompactSupport,
      (u i).tsupport_subset.trans (interior_mono (hsub i hi))⟩ else 0
  have hv (i : ι) (hi : i ∈ S) : (⇑(v i) : (Fin 4 → ℝ) → ℝ) = ⇑(u i) := by
    dsimp only [v]
    rw [dite_eq_left hi]
    rfl
  have hvsep (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (hne : i ≠ j) :
      Disjoint (tsupport (⇑(v i))) (tsupport (⇑(v j))) := by
    rw [hv i hi, hv j hj]
    exact (hdisj i hi j hj hne).mono (u i).tsupport_subset (u j).tsupport_subset
  have hvnorm (i : ι) (hi : i ∈ S) : sobolevNorm 2 (v i) ^ 2 ≤ ENNReal.ofReal B := by
    rw [hv i hi]
    exact hnorm₂ i
  have hδ (i : ι) (hi : i ∈ S) :
      ENNReal.ofReal (c₀ * den⁻¹) ≤ eLpNorm (fun U => evalDual U (v i)) 2
        ((criticalLaw g).map LQ) - eLpNorm (fun U => evalDual U (v i)) 2 P := by
    let Qi := cube (b i) 1 O
    let li := rescaledDual (3 / 2 : ℝ) R Qi
    let W := (gffVariance (stiffness g) (u i)).toReal
    let Y (φ : Field) := ∫ x, rescaledField R φ x * u i x
    let V := ∫ φ, Y φ ^ 2 ∂criticalLaw g
    obtain ⟨_, hli, hmi⟩ := hRescale (3 / 2 : ℝ) (by norm_num) R hR₀ (b i) 1 O
    obtain ⟨π, _, hlat, hcont, hcost⟩ := hnoise (stiffness g) R hw.stiffness_pos hR₃
      hw.integrableOn_inv_latticeSymbol (b i) 1 O le_rfl
    have hcost' : (∫⁻ z, sobolevDualDistSq (li z.1) z.2 ∂π) ≤
        ENNReal.ofReal ((N * 2) * R ^ (2 - 2 * (3 / 2 : ℝ))) := by
      refine hcost.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [cube_volume_toReal (b i) zero_lt_one O, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hνInv hN.le)
        (Real.rpow_nonneg hR₀.le _)
    have hreadL (φ : Field) : evalDual (li φ) (u i) = Y φ :=
      congrFun (rescaledDual_of_isSobolevDualElement (hli φ)) (u i)
    have hreadQ (φ : Field) : evalDual (LQ φ) (v i) = Y φ := by
      have hh := congrFun (rescaledDual_of_isSobolevDualElement (hLQ φ)) (v i)
      change evalDual (LQ φ) (v i) = _
      refine hh.trans ?_
      change (∫ x, rescaledField R φ x * v i x) = _
      exact congrArg (fun w : (Fin 4 → ℝ) → ℝ => ∫ x, rescaledField R φ x * w x) (hv i hi)
    have hnoiseErr := continuumReadout_variance_sub_le (mul_pos hN (by norm_num)) hB hM hR₃
      π hmi hcont (u i) (hnorm₃ i) (hvar i _ hνhalf) hcost'
    change W - (∫ φ, evalDual (li φ) (u i) ^ 2 ∂π.fst) ≤ J * R ^ (1 - (3 / 2 : ℝ)) at hnoiseErr
    simp_rw [hreadL] at hnoiseErr
    have hspecGap := hspec g hg hg₁' hw hshift π.fst hlat hR₁
      ((u i).continuous.integrable_of_hasCompactSupport (u i).hasCompactSupport)
      (u i).hasCompactSupport (hnonneg i) _ (hsupport i).choose_spec
    rw [hmass i] at hspecGap
    have hgap : A / den ≤ V - W := by
      have h := herr R hR₂
      change J * R ^ (1 - (3 / 2 : ℝ)) ≤ A / den at h
      change k * m ^ 2 / den ≤ V - ∫ φ, Y φ ^ 2 ∂π.fst at hspecGap
      have hscale : k * m ^ 2 / den = 2 * (A / den) := by dsimp [A]; ring
      rw [hscale] at hspecGap
      linarith only [hspecGap, hnoiseErr.trans h]
    have hd : 0 < A / den := div_pos hA hden
    have hdA : A / den ≤ A := div_le_self hA.le hden₁
    have hVs : 0 < V := by linarith only [hgap, hd, ENNReal.toReal_nonneg (a := gffVariance (stiffness g) (u i))]
    have heq : (fun φ => evalDual (LQ φ) (v i)) = Y := funext hreadQ
    have hYm : Measurable Y := by
      rw [← heq]
      exact (measurable_readout (v i)).comp hmQ
    have hYint : Integrable (fun φ => Y φ ^ 2) (criticalLaw g) :=
      Integrable.of_integral_ne_zero hVs.ne'
    have hnormQ : eLpNorm (fun U => evalDual U (v i)) 2 ((criticalLaw g).map LQ) =
      ENNReal.ofReal (Real.sqrt V) := by
      rw [eLpNorm_map_measure (measurable_readout (v i)).aestronglyMeasurable hmQ.aemeasurable]
      change eLpNorm (fun φ => evalDual (LQ φ) (v i)) 2 (criticalLaw g) = _
      rw [heq]
      exact eLpNorm_two_of_integrable_sq hYm.aestronglyMeasurable hYint
    have hstd := sqrt_gap_of_secondMoment ENNReal.toReal_nonneg hM
      (hvar i _ hνhalf) hd.le hdA hgap
    rw [hnormQ, continuum_readout_norm hP (v i), ← ENNReal.ofReal_sub _ (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [hv i hi]
    change c₀ * den⁻¹ ≤ Real.sqrt V - Real.sqrt W
    convert hstd using 1
    dsimp only [c₀, K]
    ring
  have hh := lower_of_commonGap S v hB (mul_nonneg hc₀.le (inv_nonneg.mpr hden.le))
    ENNReal.toReal_nonneg hcard
    (sobolevSpan_of_disjoint S v hvsep hs'.le hB.le hvnorm) _ P hδ
  convert hh using 1
  congr 1
  ring

end Phi44.Proofs.W2
