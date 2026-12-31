module

public import YMFlow.M1.Proofs.Covariance.Tilde2

/-!
# Covariance: the approximation of every finite combination, and its variance bound
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} {W : Ω → Field ℤ (Lie N)} {Y : Kern}

theorem appr_add (g g' : Link ℤ →₀ ℝ) (a : LieIdx N) (n : ℕ) (ω : Ω) :
    appr W (g + g') a n ω = appr W g a n ω + appr W g' a n ω := by
  simp only [appr, Sn_add, actF_add, gcomb_add]

theorem appr_zero (a : LieIdx N) (n : ℕ) (ω : Ω) : appr W 0 a n ω = 0 := by
  simp only [appr, Sn_zero, actF_zero, gcomb_zero]

theorem appr_single (e : Link ℤ) (c : ℝ) (a : LieIdx N) (n : ℕ) (ω : Ω) :
    appr W (Finsupp.single e c) a n ω = c * appr W (Finsupp.single e 1) a n ω := by
  have : (Finsupp.single e c : Link ℤ →₀ ℝ) = c • Finsupp.single e 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [appr, this, Sn_smul, actF_smul, gcomb_smul]

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_appr (hW : Measurable W) (g : Link ℤ →₀ ℝ) (a : LieIdx N) (n : ℕ) :
    Measurable (appr W g a n) := measurable_gcomb hW _ _

theorem approx_lim [IsProbabilityMeasure P] (S : Setup P W Y) {L : Link ℤ → LieIdx N → Ω → ℝ}
    (hm : ∀ e a, Measurable (L e a))
    (ht : ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
      atTop (𝓝 0)) (g : Link ℤ →₀ ℝ) (a : LieIdx N) :
    Tendsto (fun n => eLpNorm (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) 2 P) atTop (𝓝 0) := by
  have hT := measurable_tfield hm
  induction g using Finsupp.induction_linear with
  | zero =>
    have : ∀ n, (fun ω => appr W (0 : Link ℤ →₀ ℝ) a n ω - gcomb (tfield L) 0 a ω) = 0 := fun n => by
      funext ω
      simp [appr_zero, gcomb_zero]
    simp only [this, eLpNorm_zero]
    exact tendsto_const_nhds
  | add f g hf hg =>
    have hb : ∀ n, eLpNorm (fun ω => appr W (f + g) a n ω - gcomb (tfield L) (f + g) a ω) 2 P ≤
        eLpNorm (fun ω => appr W f a n ω - gcomb (tfield L) f a ω) 2 P +
          eLpNorm (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) 2 P := by
      intro n
      have h1 : (fun ω => appr W (f + g) a n ω - gcomb (tfield L) (f + g) a ω) =
          (fun ω => appr W f a n ω - gcomb (tfield L) f a ω) +
            (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) := by
        funext ω
        simp only [appr_add, gcomb_add, Pi.add_apply]
        ring
      rw [h1]
      exact eLpNorm_add_le (((measurable_appr S.hW.1 f a n).sub (measurable_gcomb hT f a)).aestronglyMeasurable)
        (((measurable_appr S.hW.1 g a n).sub (measurable_gcomb hT g a)).aestronglyMeasurable) (by norm_num)
    have := hf.add hg
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => bot_le) hb
  | single e c =>
    have hb : ∀ n, eLpNorm (fun ω => appr W (Finsupp.single e c) a n ω -
        gcomb (tfield L) (Finsupp.single e c) a ω) 2 P ≤
        ‖c‖ₑ * eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P := by
      intro n
      have h1 : (fun ω => appr W (Finsupp.single e c) a n ω -
          gcomb (tfield L) (Finsupp.single e c) a ω) =
          c • (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) := by
        funext ω
        rw [appr_single, gcomb_single, yc_tfield]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1]
      exact eLpNorm_const_smul_le
    have := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (ht e a) (Or.inr enorm_ne_top)
    rw [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => bot_le) hb

end YMFlow.M1.Covariance
