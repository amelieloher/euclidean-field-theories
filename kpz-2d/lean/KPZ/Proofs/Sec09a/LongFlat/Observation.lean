module

import KPZ.Proofs.Sec09a.Attachment.Arith
public import KPZ.Proofs.Sec09a.LongFlat.ObservationScales
public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Forecast
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.DoublingPassage
import KPZ.Proofs.Sec09a.LongFlat.NewMaxPassage
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two choices of observation parameters

The subpower and positive lower-power cases in
Step 3 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.LongFlat

/-- The subpower branch of Step 3 uses the unit mesh and (h=(log T)^2). -/
theorem observationOfSubpower (htest : LocalTest.Stmt) (hconc : Concentration.Stmt)
    (hfore : Forecast.partI.Stmt) (hdef : Deficit.Stmt) (hrough : RoughBounds.Stmt)
    (hpaths : SampledPathTails.Stmt) (η : Mollifier) (Cw δ κ H : ℝ) (hCw : 1 ≤ Cw) (hκ : 0 < κ)
    (Tmin : ℕ) (hsub : ¬ ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, UniformLowerPower η Cw ζ N)
    (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P ∧
        ∃ (d v : ℝ) (T : ℕ), TwoSidedWindow Cw d v ∧ Tmin ≤ T ∧ 4 ≤ T ∧
          ObservationBounds η d v P ξ δ κ H T 1 0 (Real.log T ^ 2) := by
  obtain ⟨K, hK, hfast⟩ := fastGrowthPassage htest hconc hfore hdef hrough hpaths η Cw hCw
  obtain ⟨c, hc⟩ := eventually_atTop.1 (eventuallySubpowerScales (H := H) hκ hK)
  let N := max (max Tmin 4) ⌈c⌉₊
  have hn : ¬ UniformLowerPower η Cw δ N := fun h => hsub ⟨δ, hδ, N, h⟩
  unfold UniformLowerPower at hn
  push Not at hn
  obtain ⟨Ω, mΩ, P, hP, ξ, hξ, d, v, hw, T, hNT, hcap⟩ := hn
  let h := Real.log (T : ℝ) ^ 2
  have hTc : c ≤ (T : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast (le_max_right _ _).trans hNT)
  obtain ⟨hlog, hH, hbudget, hfastLog⟩ := hc T hTc
  have hT : 4 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hNT
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have h₁ : 1 ≤ h := (le_max_left _ _).trans hH
  obtain ⟨j, hj, hjh, hjLog⟩ := hfast Ω P ξ hξ d v hw (256 * h) (by linarith)
  have hjT : (j : ℝ) ≤ (T : ℝ) ^ (0.01 : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hT₀ _)).1
    rw [Real.log_rpow hT₀]
    exact hjLog.trans hfastLog
  have hA : twoEndedGrowthSize η d v P ξ T ≤ (T : ℝ) ^ δ :=
    ((le_max_left (twoEndedGrowthSize η d v P ξ T) _).trans (le_hatGrowthSizeMax hT le_rfl)).trans hcap.le
  refine ⟨Ω, mΩ, P, hP, ξ, hξ, d, v, T, hw, ((le_max_left _ _).trans (le_max_left _ _)).trans hNT,
    hT, ?_⟩
  refine ⟨le_rfl, hH, ?_, ?_, ⟨j, hj, by simpa only [Nat.cast_one, one_mul] using hjT, hjh⟩,
    ?_, ?_, Or.inl ⟨rfl, rfl, by simpa only [one_mul] using hA⟩⟩
  · simpa only [one_mul] using hbudget
  · intro j hj hj'
    omega
  · simp only [one_mul]
    exact hcap.le.trans (le_mul_of_one_le_left (Real.rpow_nonneg hT₀.le _) h₁)
  · simp only [one_mul, pow_zero, inv_one]
    rw [Real.rpow_add hT₀, Real.rpow_one]
    have he := mul_le_mul_of_nonneg_left hA hT₀.le
    have hg : (0 : ℝ) ≤ (T : ℝ) * (T : ℝ) ^ δ := by positivity
    linarith only [he, hg]

private theorem eventuallyPowerBudget {δ κ H : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∀ᶠ r : ℝ in atTop, max 1 H ≤ (r / 4) ^ δ ∧ 2 * Real.log r ≤ κ * (r / 4) ^ δ := by
  have ht : Tendsto (fun r : ℝ => (r / 4) ^ δ) atTop atTop := by
    apply (tendsto_rpow_atTop hδ).comp
    simp only [div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (by norm_num) tendsto_id
  have hlog := (isLittleO_log_rpow_atTop hδ).bound
    (div_pos hκ (show 0 < 2 * (4 : ℝ) ^ δ by positivity))
  filter_upwards [ht.eventually_ge_atTop (max 1 H), hlog, eventually_ge_atTop (1 : ℝ)]
    with r hh hl hr
  refine ⟨hh, ?_⟩
  have hlog₀ : 0 ≤ Real.log r := Real.log_nonneg hr
  have hrp : 0 ≤ r ^ δ := Real.rpow_nonneg (by linarith) _
  have hx : Real.log r ≤ κ / (2 * (4 : ℝ) ^ δ) * r ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog₀, abs_of_nonneg hrp] using hl
  have h4 : 0 < (4 : ℝ) ^ δ := by positivity
  have hp := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2 * (4 : ℝ) ^ δ by positivity)
  have he : κ / (2 * (4 : ℝ) ^ δ) * r ^ δ * (2 * (4 : ℝ) ^ δ) = κ * r ^ δ := by field_simp
  rw [he] at hp
  rw [Real.div_rpow (by linarith : 0 ≤ r) (by norm_num), ← mul_div_assoc]
  apply (le_div_iff₀ h4).2
  convert hp using 1
  ring

/-- Given a late observation with an early ratio maximum, the positive-power branch uses the
mesh of `r*Â(r)`. -/
theorem observationOfRatioMax (hconc : Concentration.Stmt) (hhigh : HighValueAtNewMax.Stmt)
    (η : Mollifier) (Cw δ κ H : ℝ) (hCw : 1 ≤ Cw) (hδ : 0 < δ) (hδ' : δ < 1 / 100) (hκ : 0 < κ) :
    ∃ T₀ : ℕ, 4 ≤ T₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T r : ℕ, T₀ ≤ T → T ≤ r →
    IsRatioMax η d v P ξ δ r (r * T : ℕ) →
    ∃ i : ℕ, ObservationBounds η d v P ξ δ κ H T r i (hatGrowthSize η d v P ξ r) := by
  obtain ⟨C, R, hC, hR, hpass⟩ := passageAfterRatioMax hconc hhigh η Cw δ hCw hδ hδ'
  obtain ⟨u, hu⟩ := eventually_atTop.1 (eventuallyPowerBudget (H := H) hδ hκ)
  obtain ⟨w, hw⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).eventually_ge_atTop C)
  let T₀ := max 4 ⌈max R (max u w)⌉₊
  refine ⟨T₀, le_max_left _ _, ?_⟩
  intro Ω _ P _ ξ hξ d v hwin T r hT hr hmax
  let h := hatGrowthSize η d v P ξ r
  let N : ℕ := r * T
  have hT₄ : 4 ≤ T := (le_max_left _ _).trans hT
  have hr₄ : 4 ≤ r := hT₄.trans hr
  have hTc : max R (max u w) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  have hrc : max R (max u w) ≤ (r : ℝ) := hTc.trans (Nat.cast_le.2 hr)
  have hRr := (le_max_left _ _).trans hrc
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hN₄ : 4 ≤ N := by
    exact hT₄.trans (by simpa only [one_mul] using Nat.mul_le_mul_right T (by omega : 1 ≤ r))
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN₄
  have hh : 1 ≤ h := one_le_hatGrowthSize _
  have hhr : (1 : ℝ) ≤ r * h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ r by omega)) hh
  have hhpow : ((r : ℝ) / 4) ^ δ ≤ h := pow_le_hatGrowthSize_ratioMax hmax
  obtain ⟨hH, hlog⟩ := hu r ((le_max_left _ _).trans ((le_max_right _ _).trans hrc))
  obtain ⟨i, hi, hi'⟩ := KPZ.AttachArith.exists_index _ hhr
  have hcap : hatGrowthSizeMax η d v P ξ N ≤ h * (T : ℝ) ^ δ := by
    obtain ⟨j, hj, hjN, hjmax⟩ := exists_hatGrowthSizeMax (P := P) (η := η) (ξ := ξ) (d := d) (v := v) hNr
    have hjr : (j : ℝ) / r ≤ T := (div_le_iff₀ hrpos).2 (by
      simpa only [N, Nat.cast_mul, mul_comm (T : ℝ)] using hjN)
    exact hjmax ▸ ((hatGrowthSize_le_at_ratioMax hmax hj hjN).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hjr hδ.le) (by linarith)))
  have hA := ((le_max_left (twoEndedGrowthSize η d v P ξ N) _).trans
    (le_hatGrowthSizeMax hN₄ le_rfl)).trans hcap
  have hlogN : Real.log (N : ℝ) ≤ κ * h := by
    simp only [N, Nat.cast_mul]
    rw [Real.log_mul hrpos.ne' hTpos.ne']
    have hhlog := Real.log_le_log hTpos (Nat.cast_le.2 hr)
    exact (by linarith only [hhlog] : Real.log (r : ℝ) + Real.log T ≤ 2 * Real.log r).trans
      (hlog.trans (mul_le_mul_of_nonneg_left hhpow hκ.le))
  have hrmax : IsRatioMax η d v P ξ δ r r := by
    refine ⟨hmax.1, le_rfl, fun j hj hjr => hmax.2.2 j hj (hjr.trans ?_)⟩
    exact_mod_cast (show r ≤ r * T by
      simpa only [mul_one] using Nat.mul_le_mul_left r (by omega : 1 ≤ T))
  obtain ⟨j, hj, hjr, hjh⟩ := hpass Ω P ξ hξ d v hwin r hRr hrmax
  have hmesh : ((4 : ℝ) ^ i)⁻¹ * (N : ℝ) * twoEndedGrowthSize η d v P ξ N ≤
      4 * (T : ℝ) ^ (1 + δ) := by
    have hinv : ((4 : ℝ) ^ i)⁻¹ * (r * h) ≤ 4 := by
      rw [pow_succ] at hi'
      have h := mul_le_mul_of_nonneg_left hi'.le (inv_nonneg.mpr (by positivity : 0 ≤ (4 : ℝ) ^ i))
      have he : ((4 : ℝ) ^ i)⁻¹ * ((4 : ℝ) ^ i * 4) = 4 := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (4 : ℝ) ^ i ≠ 0), one_mul]
      exact h.trans_eq he
    calc
      _ ≤ ((4 : ℝ) ^ i)⁻¹ * (N : ℝ) * (h * (T : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (((4 : ℝ) ^ i)⁻¹ * (r * h)) * (T : ℝ) ^ (1 + δ) := by
        simp only [N, Nat.cast_mul, Real.rpow_add hTpos, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (by positivity)
  refine ⟨i, by omega, hH.trans hhpow, hlogN, ?_, ⟨j, hj, ?_, hjh.le⟩, hcap, hmesh, ?_⟩
  · intro k hk hkr
    have hkN : (k : ℝ) ≤ N := (Nat.cast_le.2 hkr.le).trans (by
      exact_mod_cast (show r ≤ r * T by
        simpa only [mul_one] using Nat.mul_le_mul_left r (by omega : 1 ≤ T)))
    have hp : ((k : ℝ) / r) ^ δ < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one hrpos).2 (Nat.cast_lt.2 hkr)) hδ
    exact (hatGrowthSize_le_at_ratioMax hmax hk hkN).trans_lt
      (mul_lt_of_lt_one_right (by linarith : 0 < h) hp)
  · have hwT := hw T ((le_max_right _ _).trans ((le_max_right _ _).trans hTc))
    rw [mul_comm (r : ℝ)]
    exact hjr.trans (mul_le_mul_of_nonneg_right hwT hrpos.le)
  · exact Or.inr ⟨hr, hr₄, hmax, rfl, hi, hi'⟩

end KPZ.LongFlat
