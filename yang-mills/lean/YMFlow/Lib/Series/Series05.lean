module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02

/-!
# YMFlow.Lib.Series.Series05

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Localisation.Gauss`
- `YMFlow.M2.Proofs.TaylorRules.CSeries`
- `YMFlow.M2.Proofs.LaplaceRadius.QHess`
- `YMFlow.M2.Proofs.Covariant.Symbol`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem tsum_exp_ldist_le {ρ : ℝ} (hρ : 0 < ρ) (e : Link ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(ρ * ldist e f))) ≤ ENNReal.ofReal (Sρ ρ) := by
  set K := (⌈(4 : ℝ)⌉₊.factorial : ℝ) * (4 / ρ) ^ ⌈(4 : ℝ)⌉₊ * Real.exp (ρ / 4) with hKdef
  have hK : 0 ≤ K := by positivity
  have h1 : ∀ f : Link ℤ, ENNReal.ofReal (Real.exp (-(ρ * ldist e f))) =
      ∑' d : ℕ, if d = ldist e f then ENNReal.ofReal (Real.exp (-(ρ * d))) else 0 := fun f => by
    rw [tsum_ite_eq (ldist e f) (fun d : ℕ => ENNReal.ofReal (Real.exp (-(ρ * d))))]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  have hpt : ∀ d : ℕ, (∑' f : Link ℤ, if d = ldist e f then ENNReal.ofReal (Real.exp (-(ρ * d))) else 0)
      ≤ if (0 : ℝ) ≤ d then ENNReal.ofReal (K * Real.exp (ρ * d / 2)) *
        ENNReal.ofReal (4 * Real.exp (-(ρ * d))) else 0 := by
    intro d
    rw [if_pos (Nat.cast_nonneg d)]
    calc _ ≤ ∑' f : Link ℤ, ((YMFlow.Lib.Gaussian.box e d : Set (Link ℤ))).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(ρ * d)))) f := by
          refine ENNReal.tsum_le_tsum fun f => ?_
          split_ifs with h
          · rw [Set.indicator_of_mem (by exact YMFlow.Lib.Gaussian.mem_box h.ge)]
          · exact zero_le
      _ = ∑ f ∈ YMFlow.Lib.Gaussian.box e d, ENNReal.ofReal (Real.exp (-(ρ * d))) := by
          rw [← tsum_subtype, Finset.tsum_subtype' (YMFlow.Lib.Gaussian.box e d) (fun _ => ENNReal.ofReal (Real.exp (-(ρ * d))))]
      _ = ENNReal.ofReal ((YMFlow.Lib.Gaussian.box e d).card * Real.exp (-(ρ * d))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [card_box]
          have := one_add_rpow_le_exp hρ 4 (Nat.cast_nonneg (α := ℝ) d)
          have hE := Real.exp_pos (-(ρ * d))
          calc 4 * (1 + 2 * (d : ℝ)) ^ (4 : ℝ) * Real.exp (-(ρ * d)) ≤
              4 * (K * Real.exp (ρ * d / 2)) * Real.exp (-(ρ * d)) := by gcongr
            _ = _ := by ring
  refine (ENNReal.tsum_le_tsum hpt).trans ((geom_sum_le hK (by norm_num : (0 : ℝ) ≤ 4) hρ).trans
    (le_of_eq ?_))
  unfold Sρ
  rw [hKdef]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.M2 Metric
variable {N : ℕ}

theorem exp_neg_le_one {c : ℝ} (hc : 0 ≤ c) (d : ℕ) : Real.exp (-(c * (d : ℝ))) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (Nat.cast_nonneg _)))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable (K : Construction N ε)
variable {K}

/-- `Σ_f |Σ_e T(f, e) D_e|² = Σ_{e, e'} (Σ_f T(f, e) T(f, e')) ⟨D_e, D_e'⟩`. -/
theorem sum_norm_sq_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (T : κ → ι → ℝ) (D : ι → Lie N) :
    ∑ f, ‖∑ e, T f e • D e‖ ^ 2 =
      ∑ e, ∑ e', (∑ f, T f e * T f e') * inner ℝ (D e) (D e') := by
  have h : ∀ f, ‖∑ e, T f e • D e‖ ^ 2 = ∑ e, ∑ e', T f e * T f e' * inner ℝ (D e) (D e') := by
    intro f
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

/-- Exponential decay of a sequence of matrices. -/
def ED (a : Pt ℤ → Matrix ι ι' ℂ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ z i j, ‖a z i j‖ ≤ C * Real.exp (-(c * pdist z 0))

/-- The symbol. -/
def sym (a : Pt ℤ → Matrix ι ι' ℂ) (k : Dir → ℝ) : Matrix ι ι' ℂ :=
  fun i j => ∑' z, a z i j * ewave k z

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series.ED

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem summable {a : Pt ℤ → Matrix ι ι' ℂ} (h : ED a) (k : Dir → ℝ) (i : ι) (j : ι') :
    Summable fun z => ‖a z i j * ewave k z‖ := by
  obtain ⟨c, C, hc, hC, hb⟩ := h
  refine Summable.of_nonneg_of_le (fun z => norm_nonneg _) (fun z => ?_)
    ((summable_exp_pt hc).mul_left C)
  rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one]; exact hb z i j

theorem summable' {a : Pt ℤ → Matrix ι ι' ℂ} (h : ED a) (i : ι) (j : ι') :
    Summable fun z => ‖a z i j‖ := by
  have := h.summable 0 i j
  simpa [norm_mul, YMFlow.Lib.Misc.norm_wave] using this

theorem add {a b : Pt ℤ → Matrix ι ι' ℂ} (ha : ED a) (hb : ED b) : ED (a + b) := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := ha
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := hb
  refine ⟨min c1 c2, C1 + C2, lt_min hc1 hc2, by positivity, fun z i j => ?_⟩
  simp only [Pi.add_apply, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have e1 := YMFlow.Lib.Misc.exp_mono (min_le_left c1 c2) (pdist_nonneg' z 0)
  have e2 := YMFlow.Lib.Misc.exp_mono (min_le_right c1 c2) (pdist_nonneg' z 0)
  have := h1 z i j; have := h2 z i j
  nlinarith

theorem smul {a : Pt ℤ → Matrix ι ι' ℂ} (c : ℂ) (ha : ED a) : ED (c • a) := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := ha
  refine ⟨c1, ‖c‖ * C1, hc1, by positivity, fun z i j => ?_⟩
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, norm_mul]
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 z i j) (norm_nonneg _)

theorem neg {a : Pt ℤ → Matrix ι ι' ℂ} (ha : ED a) : ED (-a) := by
  simpa using ha.smul (-1)

theorem mul_left [Fintype ι] {a : Pt ℤ → Matrix ι ι' ℂ} (A : Matrix ι ι ℂ) (ha : ED a) :
    ED fun z => A * a z := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := ha
  refine ⟨c1, YMFlow.Lib.Misc.mb A * C1, hc1, by have := YMFlow.Lib.Misc.mb_nonneg A; positivity, fun z i j => ?_⟩
  rw [mul_assoc]
  exact YMFlow.Lib.Misc.mul_entry_le A (a z) (by positivity) (fun k l => h1 z k l) i j

theorem wt {a : Pt ℤ → Matrix ι ι' ℂ} (j : Dir) (ha : ED a) : ED (YMFlow.Lib.Misc.wt j a) := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := ha
  refine ⟨c1 / 2, C1 * powA 1 c1, by positivity, by have := powA_nonneg 1 hc1; positivity,
    fun z i l => ?_⟩
  simp only [YMFlow.Lib.Misc.wt, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hz := YMFlow.Lib.LatticeSym.abs_le_pdist z j
  have e := pow_exp_le 1 hc1 (pdist_nonneg' z 0)
  calc |(z j : ℝ)| * ‖a z i l‖ ≤ (1 + pdist z 0) * (C1 * Real.exp (-(c1 * pdist z 0))) :=
        mul_le_mul (by linarith) (h1 z i l) (norm_nonneg _) (by positivity)
    _ = C1 * ((1 + (pdist z 0 : ℝ)) ^ 1 * Real.exp (-(c1 * pdist z 0))) := by ring
    _ ≤ C1 * (powA 1 c1 * Real.exp (-(c1 / 2 * pdist z 0))) := mul_le_mul_of_nonneg_left e hC1
    _ = _ := by ring

end YMFlow.Lib.Series.ED
