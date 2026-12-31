module

public import SigmaModel.Proofs.Loc.FreeMoment.Bayes
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.GCongr

/-! Measurability and bounds for the extended score in `LocFreeMoment` (L3082–L3083). -/

@[expose] public section

namespace SigmaModel.LocFreeMoment

open Bg MeasureTheory

noncomputable section

theorem scoreMeasurable {G H : Type*} [Fintype G] [Fintype H] {n : ℕ}
    (s : ℝ) (c : G → ℝ) {e : Config H n → Sph n} {d : Config H n → Amb n}
    (he : Measurable e) (hd : Measurable d)
    {F : (G → Amb n) × (H → Amb n) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF₀ : ∀ (q : Config G n) (V : Config H n), 0 < F (ambientConfig q, ambientConfig V)) :
    Measurable (fun p : Config H n × Config G n =>
      ∑ j, extendedScore s (c j) (e p.1) (d p.1) j (fun q =>
        negativeLogGradient (fun z => F (z, ambientConfig p.1)) q j
          (spinGenerator (e p.1 : Amb n) (d p.1) (q j))) p.2) := by
  apply Finset.measurable_sum
  intro j _
  have he' : Measurable (fun p : Config H n × Config G n => (e p.1 : Amb n)) :=
    continuous_subtype_val.measurable.comp (he.comp measurable_fst)
  have hd' : Measurable (fun p : Config H n × Config G n => d p.1) := hd.comp measurable_fst
  have hq : Measurable (fun p : Config H n × Config G n => (p.2 j : Amb n)) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have hx : Measurable (fun p : Config H n × Config G n =>
      inner ℝ (e p.1 : Amb n) (p.2 j : Amb n)) := he'.inner hq
  have hA : Measurable (fun p : Config H n × Config G n =>
      spinGenerator (e p.1 : Amb n) (d p.1) (p.2 j)) := by
    simp only [spinGenerator_apply]
    exact (hx.smul hd').sub ((hd'.inner (𝕜 := ℝ) hq).smul he')
  have hGrad := (jointGradient_continuous hF hF₀ j).measurable.comp
    (measurable_snd.prodMk (measurable_fst.prodMk hA))
  exact measurable_const.mul
    (((chartReciprocal_smooth.continuous.measurable.comp hx).mul hGrad).add
      (((measurable_deriv chartReciprocal).comp hx).mul (hd'.inner hq)))

theorem driverMeasurable {G H : Type*} [Fintype G] {n : ℕ}
    (a c : G → ℝ) {e : Config H n → Sph n} {d : Config H n → Amb n}
    (he : Measurable e) (hd : Measurable d) :
    Measurable (fun p : Config H n × Config G n =>
      ∑ j, extendedDriver (c j) (a j) (e p.1) (d p.1) j p.2) := by
  apply Finset.measurable_sum
  intro j _
  have he' : Measurable (fun p : Config H n × Config G n => (e p.1 : Amb n)) :=
    continuous_subtype_val.measurable.comp (he.comp measurable_fst)
  have hq : Measurable (fun p : Config H n × Config G n => (p.2 j : Amb n)) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have hx : Measurable (fun p : Config H n × Config G n =>
      inner ℝ (e p.1 : Amb n) (p.2 j : Amb n)) := he'.inner hq
  exact measurable_const.mul (((chartReciprocal_smooth.continuous.measurable.comp hx).mul hx).mul
    ((hd.comp measurable_fst).norm.pow_const _))

theorem extendedTestsBounds {G : Type*} [Fintype G] {n : ℕ}
    {s : ℝ} (hs : 1 ≤ s) (a c : G → ℝ) (e : Sph n) (d : Amb n)
    (q : Config G n) (D : G → Config G n → ℝ)
    {K B R : ℝ} (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hD : ∀ j, |D j q| ≤ R) (hc : ∑ j, |c j| ≤ B) (ha : ∀ j, |a j| ≤ 1)
    (hchart : ∀ j,
      let ξ := inner ℝ (e : Amb n) (q j : Amb n)
      |chartReciprocal ξ| ≤ K ∧
      |deriv chartReciprocal ξ * inner ℝ d (q j : Amb n)| ≤ K ∧
      |chartReciprocal ξ * ξ * ‖d‖ ^ 2| ≤ K) :
    |∑ j, extendedScore s (c j) e d j (D j) q| ≤ B * (K * (R + 1)) ∧
    |∑ j, extendedDriver (c j) (a j) e d j q| ≤ B * K := by
  have hs' : 0 ≤ s := zero_le_one.trans hs
  have hK' : 0 ≤ K := zero_le_one.trans hK
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (j : G) : |extendedScore s (c j) e d j (D j) q| ≤ |c j| * (K * (R + 1)) := by
      let ξ := inner ℝ (e : Amb n) (q j : Amb n)
      let η := inner ℝ d (q j : Amb n)
      obtain ⟨h₁, h₂, _⟩ := hchart j
      rw [extendedScore, abs_mul, abs_div, abs_of_nonneg hs']
      have hh : |chartReciprocal ξ * D j q + deriv chartReciprocal ξ * η| ≤ K * (R + 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have hm := mul_le_mul h₁ (hD j) (abs_nonneg _) hK'
        linarith
      exact mul_le_mul (div_le_self (abs_nonneg _) hs) hh (abs_nonneg _) (abs_nonneg _)
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (j : G) : |extendedDriver (c j) (a j) e d j q| ≤ |c j| * K := by
      rw [extendedDriver, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (ha j))
        (hchart j).2.2 (abs_nonneg _) (abs_nonneg _)
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hc hK'

end

end SigmaModel.LocFreeMoment

