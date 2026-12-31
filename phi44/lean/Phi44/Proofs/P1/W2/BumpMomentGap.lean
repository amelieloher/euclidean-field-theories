module

public import Phi44.Proofs.P1.W2.ReadoutMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! The unit-bump variance error and its conversion to a gap in standard
deviations, for paper lines 3411 and 3421. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

/-- The one-sided variance error for a unit-cube test under the common-noise
coupling. Only the continuum variance needs a separate bound. -/
theorem continuumReadout_variance_sub_le {Q : Set (Fin 4 → ℝ)}
    {C B M ν R : ℝ} (hC : 0 < C) (hB : 0 < B) (hM : 0 < M) (hR : 1 ≤ R)
    (π : Measure (Field × SobolevDual (3 / 2 : ℝ) Q)) {l : Field → SobolevDual (3 / 2 : ℝ) Q} (hl : Measurable l)
    (hπ : IsContinuumGFFLaw ν π.snd) (u : TestFn Q)
    (hu : sobolevNorm (3 / 2 : ℝ) u ^ 2 ≤ ENNReal.ofReal B)
    (hW : Real.sqrt (gffVariance ν u).toReal ≤ M)
    (hcost : (∫⁻ z, sobolevDualDistSq (l z.1) z.2 ∂π) ≤
      ENNReal.ofReal (C * R ^ (2 - 2 * (3 / 2 : ℝ)))) :
    let D := Real.sqrt (C * B)
    (gffVariance ν u).toReal - (∫ φ, evalDual (l φ) u ^ 2 ∂π.fst) ≤
      (2 * M * D + D ^ 2) * R ^ (1 - (3 / 2 : ℝ)) := by
  let d := Real.sqrt (C * B)
  let t := R ^ (1 - (3 / 2 : ℝ))
  let W := (gffVariance ν u).toReal
  let V := ∫ φ, evalDual (l φ) u ^ 2 ∂π.fst
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.rpow_nonneg (zero_le_one.trans hR) _
  have ht₁ : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hc : ((∫⁻ z, sobolevDualDistSq (l z.1) z.2 ∂π) * ENNReal.ofReal B) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (d * t) := by
    refine (ENNReal.rpow_le_rpow (mul_le_mul_left hcost _) (by norm_num)).trans_eq ?_
    have he : R ^ (2 - 2 * (3 / 2 : ℝ)) = t ^ 2 := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hR)]
      congr 1
      norm_num
    rw [he, ← ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg _)),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, mul_right_comm, Real.sqrt_mul (mul_nonneg hC.le hB.le),
      Real.sqrt_sq ht]
  obtain ⟨hlat, hcont⟩ := readout_norm_gaps_of_cost π hl u hB hu
  rw [continuum_readout_norm hπ u] at hlat hcont
  have hnorm := hlat.trans (add_le_add le_rfl hc)
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg W) (mul_nonneg hd ht)] at hnorm
  have hm : Measurable (fun φ => evalDual (l φ) u) := (measurable_readout u).comp hl
  have hLp : MemLp (fun φ => evalDual (l φ) u) 2 π.fst :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hLp
  have hrev := hcont.trans (add_le_add le_rfl hc)
  rw [eLpNorm_two_of_integrable_sq hm.aestronglyMeasurable hi,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg V) (mul_nonneg hd ht)] at hrev
  have hroot : Real.sqrt W ≤ Real.sqrt V + d * t :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrev
  change W - V ≤ (2 * M * d + d ^ 2) * t
  by_cases hVW : V ≤ W
  · have hVM : Real.sqrt V ≤ M := (Real.sqrt_le_sqrt hVW).trans hW
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg W) hroot 2
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, add_sq,
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hsq
    calc
      _ ≤ 2 * Real.sqrt V * (d * t) + (d * t) ^ 2 := by linarith only [hsq]
      _ ≤ 2 * M * (d * t) + d ^ 2 * t := by
        refine add_le_add (by gcongr) ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [ht, ht₁, mul_nonneg ht (sub_nonneg.mpr ht₁)])
          (sq_nonneg _)
      _ = _ := by ring
  · exact (sub_nonpos.mpr (le_of_not_ge hVW)).trans (by positivity)

/-- A lower bound (d) on the variance gap implies a lower bound on the
standard-deviation gap using only an upper bound on the smaller deviation. -/
theorem sqrt_gap_of_secondMoment {V W M d K : ℝ} (hW : 0 ≤ W) (hM : 0 < M)
    (hroot : Real.sqrt W ≤ M) (hd : 0 ≤ d) (hdK : d ≤ K) (hgap : d ≤ V - W) :
    d / (2 * M + K + 1) ≤ Real.sqrt V - Real.sqrt W := by
  let z := d / (2 * M + K + 1)
  have hden : 0 < 2 * M + K + 1 := by linarith only [hM, hd, hdK]
  have hz : 0 ≤ z := div_nonneg hd hden.le
  have hz₁ : z ≤ 1 := (div_le_iff₀ hden).2 (by linarith only [hdK, hM])
  have hzD : z * (2 * M + K + 1) = d := div_mul_cancel₀ d hden.ne'
  have hK : 0 ≤ K := hd.trans hdK
  have hprod : z * (2 * Real.sqrt W + z) ≤ d := by
    rw [← hzD]
    exact mul_le_mul_of_nonneg_left (by linarith only [hroot, hz₁, hK]) hz
  have hv : 0 ≤ V := by linarith only [hW, hd, hgap]
  have hsq : (Real.sqrt W + z) ^ 2 ≤ V := by
    rw [add_sq, Real.sq_sqrt hW]
    nlinarith only [hprod, hgap]
  rw [← Real.sq_sqrt hv] at hsq
  have hs : Real.sqrt W + z ≤ Real.sqrt V :=
    (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg V) (by decide : (2 : ℕ) ≠ 0)).1 hsq
  linarith only [hs]

end Phi44.Proofs.W2
