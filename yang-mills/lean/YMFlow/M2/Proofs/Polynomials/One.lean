module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import YMFlow.Lib.OneStep.OneStep04

/-!
# Polynomials, helper: the last claim (`PartOne`)

`1 - ⟨1⟩ = 𝓔_V[1 - χ] ≥ 0` and `1 - χ ≤ 1_bad` on `𝒰`, so `‖⟨1⟩ - 1‖_{p,𝒰}` is at most the norm of
`𝓔_V[1_bad]`, which x.jensen `PartBad` bounds by `exp((log β_m)^D - (log β_m)^{D+1})^{1/p}` (09:260).

`0 ≤ χ ≤ 1`, `1 - χ ≤ 1_bad` and the measurability of `χ` come from `YMFlow.Lib.OneStep` and
`YMFlow.Lib.Misc`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε}

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-! ## The cut-off -/

theorem integrable_chi (S : EventSetting F m hm1 c₁ χ₀ D) (hL : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V)
      (F.condLaw m hm1 V) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
  · exact ((YMFlow.Lib.Misc.measurable_chi_joint hL hχ.1.continuous S).comp
      ((measurable_fst.comp measurable_id).prodMk measurable_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (YMFlow.Lib.OneStep.chi_nonneg S hχ _ _)]
    exact YMFlow.Lib.OneStep.chi_le_one S hχ _ _

private theorem avg_one_eq (S : EventSetting F m hm1 c₁ χ₀ D)
    (V : Field (Torus (F.side (m + 1))) (SU N)) :
    S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, S.chi p.1 V ∂(F.condLaw m hm1 V) := by
  simp [EventSetting.avg]

/-- `‖⟨1⟩(V) - 1‖ₑ ≤ 𝓔_V[1_bad]` on `𝒰` (M1 PolyZero `enorm_avg_one_sub`). -/
private theorem enorm_avg_one_sub (S : EventSetting F m hm1 c₁ χ₀ D) (hL : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (hlog : 0 < Real.log (F.βs m)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hV : V ∈ S.𝒰) :
    ‖S.avg (fun _ _ => (1 : ℝ)) V - 1‖ₑ ≤
      F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  have hint := integrable_chi S hL hχ V
  have h2 : 1 - S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, (1 - S.chi p.1 V) ∂(F.condLaw m hm1 V) := by
    rw [avg_one_eq, integral_sub (integrable_const _) hint]
    simp
  have h3 : 0 ≤ ∫ p, (1 - S.chi p.1 V) ∂(F.condLaw m hm1 V) :=
    integral_nonneg fun p => sub_nonneg.2 (YMFlow.Lib.OneStep.chi_le_one S hχ _ _)
  have h4 : ‖S.avg (fun _ _ => (1 : ℝ)) V - 1‖ₑ =
      ENNReal.ofReal (∫ p, (1 - S.chi p.1 V) ∂(F.condLaw m hm1 V)) := by
    rw [← h2, ← ofReal_norm, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [h2, h3])]
  have hi : Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      1 - S.chi p.1 V) (F.condLaw m hm1 V) := (integrable_const (1 : ℝ)).sub hint
  rw [h4, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun p => sub_nonneg.2 (YMFlow.Lib.OneStep.chi_le_one S hχ _ _))]
  exact lintegral_mono fun p => YMFlow.Lib.OneStep.one_sub_chi_le_bad S hχ hlog p.1 V hV

private theorem measurable_avg_one (S : EventSetting F m hm1 c₁ χ₀ D) (hL : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) : Measurable (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) := by
  have hj : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.chi q.1.1 q.2) :=
    (YMFlow.Lib.Misc.measurable_chi_joint hL hχ.1.continuous S).comp
      (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (q.1.1, q.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable fun V => ∫ q, S.chi q.1 V ∂(F.condLaw m hm1 V) :=
    YMFlow.Lib.Misc.measurable_integral_condLaw F m hm1 _ hj
  have he : (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) =
      fun V => (∫ q, S.chi q.1 V ∂(F.condLaw m hm1 V)) - 1 := funext fun V => by rw [avg_one_eq]
  rw [he]
  exact h.sub measurable_const

/-! ## The arithmetic -/

/-- `exp((L^D - L^{D+1})/p) ≤ exp(p(v+1/p)²/4) β^{-v}` for `L = log β ≥ 1`, `D ≥ 1`, `p ≥ 1`. -/
private theorem exp_arith {β L D p v : ℝ} (hβ : 0 < β) (hLβ : L = Real.log β) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hp : 1 ≤ p) :
    Real.exp ((L ^ D - L ^ (D + 1)) / p) ≤ Real.exp (p * (v + 1 / p) ^ 2 / 4) * β ^ (-v) := by
  have hp0 : 0 < p := by linarith
  have hLD : L ≤ L ^ D := Real.self_le_rpow_of_one_le hL hD
  have hD1 : L ^ (D + 1) = L ^ D * L := Real.rpow_add_one (by linarith) D
  have hβv : β ^ (-v) = Real.exp (-v * L) := by
    rw [Real.rpow_def_of_pos hβ, hLβ, mul_comm]
  rw [hβv, ← Real.exp_add, Real.exp_le_exp, hD1]
  have h1 : (L ^ D - L ^ D * L) / p ≤ (L - L * L) / p := by
    apply div_le_div_of_nonneg_right _ hp0.le
    nlinarith
  have h2 : (L - L * L) / p ≤ p * (v + 1 / p) ^ 2 / 4 + -v * L := by
    rw [div_le_iff₀ hp0]
    have : 0 ≤ (L - p * (v + 1 / p) / 2) ^ 2 := sq_nonneg _
    have hpp : p * (1 / p) = 1 := by field_simp
    nlinarith
  linarith

/-! ## The last claim -/

/-- **l.polynomials, the last claim** (`PartOne`, 09:256-257, 09:260): from x.jensen `PartBad`. -/
theorem partOne (hJ : M2.JensenP.Stmt N ε K) : M2.Polynomials.PartOne N ε K := by
  intro c₁ hL χ₀ hχ D hD
  obtain ⟨A₁, hA₁⟩ := hJ.2.2 c₁ hL χ₀ D hD
  refine ⟨max A₁ (Real.exp 1), fun p hp v => ⟨Real.exp (p * (v + 1 / p) ^ 2 / 4),
    fun F m hm1 S hβ => ?_⟩⟩
  have hβe : Real.exp 1 ≤ F.βs m := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < F.βs m := lt_of_lt_of_le (Real.exp_pos 1) hβe
  have hlog1 : 1 ≤ Real.log (F.βs m) := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  have hlog : 0 < Real.log (F.βs m) := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨fun V _ => ?_, (measurable_avg_one S hL hχ).aemeasurable, ?_⟩
  · simpa [AvgIntegrable] using integrable_chi S hL hχ V
  have hB := hA₁ p hp F m hm1 S (le_trans (le_max_left _ _) hβ)
  have hmono : (∫⁻ V in S.𝒰, ‖S.avg (fun _ _ => (1 : ℝ)) V - 1‖ₑ ^ p ∂(F.law (m + 1) hm1)) ≤
      ∫⁻ V in S.𝒰, F.condAvgNN m hm1
        (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V ^ p ∂(F.law (m + 1) hm1) :=
    setLIntegral_mono' S.𝒰_meas fun V hV =>
      ENNReal.rpow_le_rpow (enorm_avg_one_sub S hL hχ hlog V hV) hp0.le
  have hq := (ENNReal.div_le_div_right hmono _).trans hB
  unfold normPU
  calc ((∫⁻ V in S.𝒰, ‖S.avg (fun _ _ => (1 : ℝ)) V - 1‖ₑ ^ p ∂(F.law (m + 1) hm1)) /
        F.law (m + 1) hm1 S.𝒰) ^ (1 / p)
      ≤ (ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hq (by positivity)
    _ = ENNReal.ofReal (Real.exp ((Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)) / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
        congr 2
        field_simp
    _ ≤ ENNReal.ofReal (Real.exp (p * (v + 1 / p) ^ 2 / 4) * F.βs m ^ (-v)) :=
        ENNReal.ofReal_le_ofReal (exp_arith hβ0 rfl hlog1 (by linarith) hp)

end YMFlow.M2.Proofs.Polynomials
