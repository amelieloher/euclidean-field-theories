module

public import SigmaModel.Proofs.Range.BondDerivatives.PairingErrors
public import SigmaModel.Proofs.Range.BondDerivatives.TimeDerivative
public import SigmaModel.Proofs.Range.BondMoments.Moments
public import SigmaModel.Proofs.Range.LatticeKernel.Kernel
public import SigmaModel.Proofs.Range.BondDrift.HeatCompare

/-! RelaxBondDerivatives, the uniform differentiated response estimates
P2:L6427–6433. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel

open BondDerivatives Bg

theorem RelaxBondDerivatives.proof : RelaxBondDerivatives.Stmt := by
  intro n hn a ha
  have hl := RelaxBondLatticeKernel.proof
  obtain ⟨M₀, hM₀, hm⟩ := RelaxBondMoments.proof n hn a ha 8 (by omega)
  obtain ⟨bm, hbm, hm⟩ := hm 1 (by omega)
  obtain ⟨Cc, bc, hCc, hbc, hcompare⟩ := RelaxBondHeatCompare.proof n hn a ha
  let M := M₀ * √(Real.log 3)
  have hM : 0 < M := mul_pos hM₀ (Real.sqrt_pos.2 (Real.log_pos (by norm_num)))
  let D := M * (2 * ((n : ℝ) + 1 + 2 * M ^ 2))
  let C := D + 4 * M ^ 3 + Cc ^ 2 + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, max bm bc, hC, hbm.trans_le (le_max_left _ _), ?_⟩
  intro β hβ R _ hR hsize μ μinst
  have hβm := (le_max_left bm bc).trans hβ
  have hβc := (le_max_right bm bc).trans hβ
  have hβpos := hbm.trans_le hβm
  have hs := Real.sqrt_pos.2 hβpos
  have hG := (ModelClosable.proof.1 n hn β hβpos).1 R R hR hR
  have hmoment (x : Site R R) (i : Fin 2) :
      eLpNorm (chord (n := n) β x (x + step R R i)) 8 μ ≤ ENNReal.ofReal M := by
    have h := hm β hβm R hR hsize x i
    norm_num at h
    change eLpNorm (fun q : Config (Site R R) n =>
      √β • ((q x : Amb n) - (q (x + step R R i) : Amb n))) 8 μ ≤ _
    simpa [M] using h
  have hg := bondG_moment μ β hmoment
  obtain ⟨hcompare, h, hgen, hh⟩ := hcompare β hβc R hR hsize
  have hCcont : Continuous (relaxBondC μ β) := by
    unfold relaxBondC
    have hc := (ModelHeatSemigroup.proof μ hG).1 (relaxBondW μ β (relaxBondF R))
    exact Complex.continuous_re.comp (continuous_const.inner
      (hc.comp (continuous_id.div_const β)))
  refine ⟨bondA_continuousOn hl μ hR β, hCcont.continuousOn, ?_⟩
  intro t ht
  let f := relaxBondHeat t (relaxBondF R)
  let A' := -(∫ q, ⟪relaxBondV β (relaxBondG R) q,
    relaxBondV β (fun x => 4 * (f x - relaxBondAverage f x)) q⟫_ℝ ∂μ)
  let C' := -(⟪h, heat μ (t / β) (relaxBondW μ β (relaxBondF R))⟫_ℂ).re / β
  have hf1 : ∑ x, |f x| ≤ 2 :=
    (hl R hR t ht.le (relaxBondF R)).2.2.1.trans (bondF_sum_abs R)
  have hf8 := heatV_bound hl hR μ β t ht.le hmoment
  have hf4 : eLpNorm (relaxBondV (n := n) β f) 4 μ ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ 8)).trans hf8
  refine ⟨A', C', bondA_derivative hl μ hR β t ht,
    bondC_derivative μ hG β t hβpos ht h hgen, ?_, ?_⟩
  · have hA := linear_pairing_error (by omega : 0 < n) β hβpos μ rfl f hM.le hmoment hf1
    have hAD : |-A' - ((n : ℝ) - 1) * relaxBondK R t| ≤ D / √β := by
      simpa only [A', neg_neg, relaxBondK, D, f] using hA
    exact hAD.trans (div_le_div_of_nonneg_right
      (by dsimp [C]; nlinarith [pow_nonneg hM.le 3, sq_nonneg Cc]) hs.le)
  · have hQ := quadratic_pairing_error (by omega : 0 < n) β hβpos μ rfl hG f h hgen
      hM.le hg hf4 hf1
    change |(⟪h, relaxBondW μ β f⟫_ℂ).re / β -
      4 * relaxBondK R t * relaxBondA μ β t| ≤ 4 * M ^ 3 / √β at hQ
    let U := heat μ (t / β) (relaxBondW μ β (relaxBondF R))
    let V := relaxBondW μ β f
    have he : |(⟪h, U - V⟫_ℂ).re / β| ≤ Cc ^ 2 * t / √β := by
      rw [abs_div, abs_of_pos hβpos]
      have hb := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm h (U - V))
      have hnorm : ‖U - V‖ ≤ Cc * t / √β := hcompare t ht.le
      have hmul := mul_le_mul hh hnorm (norm_nonneg _) (by positivity)
      calc
        _ ≤ (Cc * β * (Cc * t / √β)) / β :=
          div_le_div_of_nonneg_right (hb.trans hmul) hβpos.le
        _ = _ := by field_simp
    have heq : -C' - 4 * relaxBondK R t * relaxBondA μ β t =
        (⟪h, U - V⟫_ℂ).re / β +
          ((⟪h, V⟫_ℂ).re / β - 4 * relaxBondK R t * relaxBondA μ β t) := by
      simp only [C', U, V, neg_div, neg_neg, inner_sub_right, Complex.sub_re]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add he hQ).trans ?_)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hs.le
    dsimp [C]
    nlinarith [mul_nonneg hD ht.le, mul_nonneg (pow_nonneg hM.le 3) ht.le,
      sq_nonneg Cc]

end SigmaModel
