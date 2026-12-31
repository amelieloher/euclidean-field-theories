module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# The distance of two products, from the distance in `L¹` and fourth moments

Paper `paper/phi44eps.tex`, lines 6689–6692, in the proof of Lemma 16.12: `‖·‖_{L²} ≤ ‖·‖_{L¹}^{1/3} ‖·‖_{L⁴}^{2/3}`, and therefore
`|E[AB] - E[A'B']| ≤ 2 L^{5/3} (a^{1/3} + b^{1/3})` if the `L⁴` norms are at most `L`, `E|A - A'| ≤ a` and `E|B - B'| ≤ b`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Dependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `‖u‖₂ ≤ ‖u‖₁^{1/3} ‖u‖₄^{2/3}`. -/
private theorem eLpNorm_two_le {u : Ω → ℝ} (hu : AEStronglyMeasurable u P) : eLpNorm u 2 P ≤ eLpNorm u 1 P ^ (1 / 3 : ℝ) * eLpNorm u 4 P ^ (2 / 3 : ℝ) := by
  have hv : AEMeasurable (fun ω => ‖u ω‖ₑ) P := hu.enorm
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 3 / 2) (q := 3) (by norm_num [Real.holderConjugate_iff])
    (f := fun ω => ‖u ω‖ₑ ^ (2 / 3 : ℝ)) (g := fun ω => ‖u ω‖ₑ ^ (4 / 3 : ℝ)) (hv.pow_const _) (hv.pow_const _)
  have h1 : ∫⁻ ω, ‖u ω‖ₑ ^ (2 : ℝ) ∂P ≤ (∫⁻ ω, ‖u ω‖ₑ ∂P) ^ (2 / 3 : ℝ) * (∫⁻ ω, ‖u ω‖ₑ ^ (4 : ℝ) ∂P) ^ (1 / 3 : ℝ) := by
    simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg (2 / 3) (4 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 4 / 3), ← ENNReal.rpow_mul] at hh
    convert hh using 1 <;> norm_num
  rw [eLpNorm_one_eq_lintegral_enorm hu, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  convert h2 using 3 <;> norm_num

/-- The distance in `L²` of two functions that are close in `L¹` and bounded in `L⁴`. -/
private theorem eLpNorm_sub_le' {A A' : Ω → ℝ} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hA : MemLp A 4 P) (hA' : MemLp A' 4 P) (nA : eLpNorm A 4 P ≤ .ofReal L)
    (nA' : eLpNorm A' 4 P ≤ .ofReal L) (hi : Integrable (fun ω => A ω - A' ω) P) (h : ∫ ω, |A ω - A' ω| ∂P ≤ a) :
    eLpNorm (A - A') 2 P ≤ .ofReal (a ^ (1 / 3 : ℝ) * (2 * L) ^ (2 / 3 : ℝ)) := by
  have h1 : eLpNorm (A - A') 1 P ≤ .ofReal a := by
    refine (eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable).trans_le ?_
    refine (ofReal_integral_norm_eq_lintegral_enorm hi).symm.trans_le ?_
    exact ENNReal.ofReal_le_ofReal h
  have h4 : eLpNorm (A - A') 4 P ≤ .ofReal (2 * L) := by
    refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add nA nA').trans_eq ?_)
    rw [← ENNReal.ofReal_add hL hL, two_mul]
  refine (eLpNorm_two_le (hA.aestronglyMeasurable.sub hA'.aestronglyMeasurable)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  gcongr

/-- Cauchy–Schwarz with bounds of the norms. -/
private theorem abs_integral_mul_le {f g : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (nf : eLpNorm f 2 P ≤ .ofReal a)
    (ng : eLpNorm g 2 P ≤ .ofReal b) : |∫ ω, f ω * g ω ∂P| ≤ a * b := by
  have hm := hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h1 : ∫⁻ ω, ‖f ω * g ω‖ₑ ∂P ≤ .ofReal (a * b) := by
    have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg.aestronglyMeasurable hf.aestronglyMeasurable
    rw [smul_eq_mul, mul_comm g f, eLpNorm_one_eq_lintegral_enorm hm] at h2
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul ha]
    exact (mul_comm _ _).trans_le (mul_le_mul' nf ng)
  refine abs_integral_le_integral_abs.trans ?_
  have h3 := integral_norm_eq_lintegral_enorm hm
  change ∫ ω, |f ω * g ω| ∂P = _ at h3
  rw [h3]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ha hb) h1

/-- **The distance of two products** (lines 6689–6692). -/
theorem abs_integral_mul_sub_le [IsProbabilityMeasure P] {A A' B B' : Ω → ℝ} {L a b : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : MemLp A 4 P) (hA' : MemLp A' 4 P)
    (hB : MemLp B 4 P) (hB' : MemLp B' 4 P) (nA : eLpNorm A 4 P ≤ .ofReal L) (nA' : eLpNorm A' 4 P ≤ .ofReal L) (nB : eLpNorm B 4 P ≤ .ofReal L) (nB' : eLpNorm B' 4 P ≤ .ofReal L)
    (h1 : ∫ ω, |A ω - A' ω| ∂P ≤ a) (h2 : ∫ ω, |B ω - B' ω| ∂P ≤ b) :
    |∫ ω, A ω * B ω ∂P - ∫ ω, A' ω * B' ω ∂P| ≤ (2 * L) ^ (2 / 3 : ℝ) * L * (a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ)) := by
  have h24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have m2 {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp f 2 P := hf.mono_exponent h24
  have n2 {f : Ω → ℝ} (hf : MemLp f 4 P) (nf : eLpNorm f 4 P ≤ .ofReal L) : eLpNorm f 2 P ≤ .ofReal L :=
    (eLpNorm_le_eLpNorm_of_exponent_le h24).trans nf
  have i1 : Integrable (fun ω => A ω - A' ω) P := (hA.sub hA').integrable h14
  have i2 : Integrable (fun ω => B ω - B' ω) P := (hB.sub hB').integrable h14
  have e1 := abs_integral_mul_le (by positivity) hL (m2 (hA.sub hA')) (m2 hB) (eLpNorm_sub_le' hL ha hA hA' nA nA' i1 h1) (n2 hB nB)
  have e2 := abs_integral_mul_le hL (by positivity) (m2 hA') (m2 (hB.sub hB')) (n2 hA' nA') (eLpNorm_sub_le' hL hb hB hB' nB nB' i2 h2)
  have j1 : Integrable (fun ω => (A - A') ω * B ω) P := (m2 (hA.sub hA')).integrable_mul (m2 hB)
  have j2 : Integrable (fun ω => A' ω * (B - B') ω) P := (m2 hA').integrable_mul (m2 (hB.sub hB'))
  have e : ∫ ω, A ω * B ω ∂P - ∫ ω, A' ω * B' ω ∂P = ∫ ω, (A - A') ω * B ω ∂P + ∫ ω, A' ω * (B - B') ω ∂P := by
    refine (integral_sub ((m2 hA).integrable_mul (m2 hB)) ((m2 hA').integrable_mul (m2 hB'))).symm.trans ?_
    rw [← integral_add j1 j2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change A ω * B ω - A' ω * B' ω = (A ω - A' ω) * B ω + A' ω * (B ω - B' ω)
    ring
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add e1 e2)).trans_eq ?_
  ring

end Phi44Eps.Proofs.Dependence
