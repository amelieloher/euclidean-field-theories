module

public import SigmaModel.Statements.Screen.Fixed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! l.scr.wave (L5974–L5988). Assembly from the estimate for one layer. -/

@[expose] public section

open MeasureTheory
open scoped ENat Interval

namespace SigmaModel

open FormCalc Bg

private theorem wave_mul_unique {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} {Φ : (Fin 1 → ι) → ℝ} {W V V' : FormSp ℂ ν 1}
    (h : IsLabelMul Φ W V) (h' : IsLabelMul Φ W V') : V = V' := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h, h'] with q hq hq'
  apply PiLp.ext
  intro I
  exact (hq I).trans (hq' I).symm

private theorem wave_integral_nonneg_time (t C : ℝ) (ht : 0 ≤ t) (m : ℕ)
    (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ u, 0 ≤ f u)
    (hb : ∀ u ∈ Set.Icc 0 t, f u ≤ C * |u| ^ m) :
    |∫ u in (0 : ℝ)..t, |t - u| * f u| ≤ C * (t ^ (m + 2) / ((m + 1) * (m + 2))) := by
  have hcont : Continuous (fun u : ℝ => |t - u| * f u) := by fun_prop
  have hpol : Continuous (fun u : ℝ => C * (t * u ^ m - u ^ (m + 1))) := by fun_prop
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) ht
    (f := fun u => |t - u| * f u) fun u _ => mul_nonneg (abs_nonneg _) (hf u)
  rw [abs_of_nonneg hnonneg]
  calc
    _ ≤ ∫ u in (0 : ℝ)..t, C * (t * u ^ m - u ^ (m + 1)) := by
      apply intervalIntegral.integral_mono_on ht
        (hcont.intervalIntegrable _ _) (hpol.intervalIntegrable _ _)
      intro u hu
      have hh := hb u hu
      rw [abs_of_nonneg hu.1] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
      calc
        _ ≤ (t - u) * (C * u ^ m) := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu.2)
        _ = _ := by rw [pow_succ]; ring
    _ = _ := by
      have ha : IntervalIntegrable (fun x : ℝ => t * x ^ m) volume 0 t :=
        (by fun_prop : Continuous (fun x : ℝ => t * x ^ m)).intervalIntegrable _ _
      have hb' : IntervalIntegrable (fun x : ℝ => x ^ (m + 1)) volume 0 t :=
        (by fun_prop : Continuous (fun x : ℝ => x ^ (m + 1))).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ha hb',
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one, sub_zero]
      rw [show m + 1 + 1 = m + 2 by omega, pow_succ t (m + 1)]
      field_simp
      ring

private theorem wave_integral_bound (t C : ℝ) (m : ℕ) (f : ℝ → ℝ) (hc : Continuous f)
    (hf : ∀ u, 0 ≤ f u) (hb : ∀ u ∈ Set.uIcc 0 t, f u ≤ C * |u| ^ m) :
    |∫ u in (0 : ℝ)..t, |t - u| * f u| ≤ C * (|t| ^ (m + 2) / ((m + 1) * (m + 2))) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact wave_integral_nonneg_time t C ht m f hc hf (by simpa [Set.uIcc_of_le ht] using hb)
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hn : 0 ≤ -t := neg_nonneg.mpr ht'
    rw [abs_of_nonpos ht', intervalIntegral.integral_symm, abs_neg]
    have he : (∫ u in (0 : ℝ)..(-t), |-t - u| * f (-u)) =
        ∫ u in t..(0 : ℝ), |t - u| * f u := by
      have hh := intervalIntegral.integral_comp_neg
        (a := (0 : ℝ)) (b := -t) (f := fun u => |t - u| * f u)
      rw [neg_neg, neg_zero] at hh
      rw [← hh]
      apply intervalIntegral.integral_congr
      intro u _
      change |-t - u| * f (-u) = |t - -u| * f (-u)
      rw [show -t - u = -(t - -u) by ring, abs_neg]
    rw [← he]
    apply wave_integral_nonneg_time (-t) C hn m (fun u => f (-u))
      (hc.comp continuous_neg) (fun u => hf (-u))
    intro u hu
    rw [← abs_neg u]
    apply hb
    rw [Set.uIcc_of_ge ht']
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- L5987: the layer estimate iterates with the factorial in either time direction. -/
theorem screenWave_assembly (layer : ScreenWaveLayer.Stmt) : ScreenWave.Stmt := by
  intro ι _ n β h hn hβ hh c g hsym hdegree ρ hρ ν x v F Z hx hv hF hZ
  have hLayer := layer ι n β h hn hβ hh c g hsym hdegree ρ hρ x v F Z hx hv hF hZ
  intro j t V hV
  let S := sSup ((fun u => ‖Z u‖) '' Set.uIcc 0 t)
  have hbounded : BddAbove ((fun u => ‖Z u‖) '' Set.uIcc 0 t) :=
    ((isCompact_uIcc.image hZ.cont.norm).bddAbove)
  have hS (u : ℝ) (hu : u ∈ Set.uIcc 0 t) : ‖Z u‖ ≤ S :=
    le_csSup hbounded ⟨u, hu, rfl⟩
  have estimate : ∀ m : ℕ, ∀ u ∈ Set.uIcc 0 t, ∀ W : FormSp ℂ ν 1,
      IsLabelMul (fun l => if (m : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z u) W →
      ‖W‖ ≤ (4 * h ^ 2) ^ m * |u| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * S := by
    intro m
    induction m with
    | zero =>
      intro u hu W hW
      obtain ⟨Z₀, _, hproj, hcontract, _⟩ := hLayer 0
      rw [wave_mul_unique hW (hproj u)]
      simpa using (hcontract u).trans (hS u hu)
    | succ m ih =>
      intro u hu W hW
      obtain ⟨Zₘ, hcont, hproj, _, hstep⟩ := hLayer m
      have hb (z : ℝ) (hz : z ∈ Set.uIcc 0 u) :
          ‖Zₘ z‖ ≤ ((4 * h ^ 2) ^ m / (Nat.factorial (2 * m) : ℝ) * S) * |z| ^ (2 * m) := by
        have hzt : z ∈ Set.uIcc 0 t := Set.uIcc_subset_uIcc_left hu hz
        convert ih z hzt (Zₘ z) (hproj z) using 1
        ring
      refine (hstep u W hW).trans ((mul_le_mul_of_nonneg_left
        (wave_integral_bound u _ (2 * m) (fun z => ‖Zₘ z‖) hcont.norm (fun _ => norm_nonneg _) hb)
        (by positivity)).trans_eq ?_)
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ (2 * m + 1),
        Nat.factorial_succ (2 * m), pow_succ]
      push_cast
      field_simp
      ring
  exact estimate j t Set.right_mem_uIcc V hV

end SigmaModel
