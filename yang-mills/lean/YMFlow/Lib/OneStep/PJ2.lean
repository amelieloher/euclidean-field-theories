module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Algebra.MvPolynomial
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Paper.Defs.S9

/-!
# YMFlow.Lib.OneStep.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Polynomials.Avg`: `norm_Afld_le`
- `YMFlow.M2.Proofs.Polynomials.AvgAlg`: `avgIntegrable_of_continuous`, `avg_add`, `avg_sub`, `avg_const_mul`, `avgIntegrable_add`, `avgIntegrable_sub`, `avgIntegrable_const_mul`, `avg_sum`, `avgIntegrable_sum`, `avg_congr`, `avgIntegrable_congr`
- `YMFlow.M2.Proofs.Polynomials.NormPU`: `muU`, `normPU_eq`, `aestronglyMeasurable_muU`, `normPU_add_le`, `normPU_sub_le`, `normPU_mono`, `normPU_congr`, `normPU_const_mul`, `normPU_le_of_bound`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.OneStep

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `|A_e(U,V)| ≤ 2|s⁻¹|`. -/
theorem norm_Afld_le (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Link (Torus (F.side m))) : ‖S.Afld U V e‖ ≤ 2 * |S.s⁻¹| := by
  classical
  have h2 : (0 : ℝ) ≤ 2 * |S.s⁻¹| := by positivity
  unfold EventSetting.Afld
  split_ifs with h1 h3
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := (hL.2.2.1 _ h3).2.2
    have hpi : Real.pi / 2 * absSU (gaugeAct (S.gPrime U V) U e) ≤ Real.pi / 2 * c₁ :=
      mul_le_mul_of_nonneg_left h3.le (by positivity)
    nlinarith [Real.pi_le_four, hL.2.1, hL.1]
  · rw [norm_smul, S.Xstar_norm, Real.norm_eq_abs]
    linarith [abs_nonneg S.s⁻¹]
  · simp only [norm_zero]; exact h2

end YMFlow.Lib.OneStep
end
end

section

noncomputable section

namespace YMFlow.Lib.OneStep

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **`⟨g⟩` is a genuine conditional expectation for `g` continuous in the fine field.** -/
theorem avgIntegrable_of_continuous (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) {g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hg : Continuous fun A => g A (S.Bfld V)) :
    M2.AvgIntegrable S g V := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  set r : ℝ := 2 * |S.s⁻¹|
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Field (Torus (F.side m)) (Lie N)) r).exists_bound_of_continuousOn
    hg.continuousOn
  have hA : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.Afld p.1 V) :=
    (YMFlow.Lib.Misc.measurable_Afld_joint hL S).comp
      (f := fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => (p.1, V))
      (measurable_fst.prodMk measurable_const)
  have hc : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V) :=
    (YMFlow.Lib.Misc.measurable_chi_joint hL hχ.1.continuous S).comp
      (f := fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => (p.1, V))
      (measurable_fst.prodMk measurable_const)
  unfold M2.AvgIntegrable
  refine Integrable.of_bound (hc.smul (hg.measurable.comp hA)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => ?_)
  have hball : S.Afld p.1 V ∈ Metric.closedBall (0 : Field (Torus (F.side m)) (Lie N)) r := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => norm_Afld_le hL S p.1 V e
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (YMFlow.Lib.OneStep.chi_nonneg S hχ _ _)]
  calc S.chi p.1 V * ‖g (S.Afld p.1 V) (S.Bfld V)‖ ≤ 1 * M :=
        mul_le_mul (YMFlow.Lib.OneStep.chi_le_one S hχ _ _) (hM _ hball) (norm_nonneg _) zero_le_one
    _ = M := one_mul M

variable (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))

theorem avg_add {g h : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : M2.AvgIntegrable S g V) (hh : M2.AvgIntegrable S h V) :
    S.avg (fun A B => g A B + h A B) V = S.avg g V + S.avg h V := by
  unfold EventSetting.avg
  simp_rw [smul_add]
  exact integral_add hg hh

theorem avg_sub {g h : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : M2.AvgIntegrable S g V) (hh : M2.AvgIntegrable S h V) :
    S.avg (fun A B => g A B - h A B) V = S.avg g V - S.avg h V := by
  unfold EventSetting.avg
  simp_rw [smul_sub]
  exact integral_sub hg hh

theorem avg_const_mul (c : ℝ) (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) :
    S.avg (fun A B => c * g A B) V = c * S.avg g V := by
  unfold EventSetting.avg
  simp_rw [smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

theorem avgIntegrable_add {g h : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : M2.AvgIntegrable S g V) (hh : M2.AvgIntegrable S h V) :
    M2.AvgIntegrable S (fun A B => g A B + h A B) V := by
  unfold M2.AvgIntegrable at *
  simp_rw [smul_add]
  exact hg.add hh

theorem avgIntegrable_const_mul (c : ℝ)
    {g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : M2.AvgIntegrable S g V) : M2.AvgIntegrable S (fun A B => c * g A B) V := by
  unfold M2.AvgIntegrable at *
  simp_rw [smul_eq_mul, mul_left_comm _ c]
  exact hg.const_mul c

theorem avg_sum {ι : Type} (s : Finset ι)
    {g : ι → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : ∀ i ∈ s, M2.AvgIntegrable S (g i) V) :
    S.avg (fun A B => ∑ i ∈ s, g i A B) V = ∑ i ∈ s, S.avg (g i) V := by
  unfold EventSetting.avg
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum s hg

theorem avgIntegrable_sum {ι : Type} (s : Finset ι)
    {g : ι → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : ∀ i ∈ s, M2.AvgIntegrable S (g i) V) :
    M2.AvgIntegrable S (fun A B => ∑ i ∈ s, g i A B) V := by
  unfold M2.AvgIntegrable at *
  simp_rw [Finset.smul_sum]
  exact integrable_finsetSum s hg

/-- Two functions which agree at the fields `(A(U,V), B(V))` have the same average. -/
theorem avg_congr {g h : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hgh : ∀ U, g (S.Afld U V) (S.Bfld V) = h (S.Afld U V) (S.Bfld V)) : S.avg g V = S.avg h V := by
  unfold EventSetting.avg
  simp_rw [hgh]

theorem avgIntegrable_congr {g h : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hgh : ∀ U, g (S.Afld U V) (S.Bfld V) = h (S.Afld U V) (S.Bfld V)) (hg : M2.AvgIntegrable S g V) :
    M2.AvgIntegrable S h V := by
  unfold M2.AvgIntegrable at *
  simp_rw [← hgh]
  exact hg

end YMFlow.Lib.OneStep
end
end

section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.Lib.OneStep

variable {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} {p : ℝ}

/-- The measure `P(𝒰)⁻¹ P|_𝒰` of the norm. -/
def muU (P : Measure X) (𝒰 : Set X) : Measure X := (P 𝒰)⁻¹ • P.restrict 𝒰

theorem normPU_eq (Z : X → ℝ) : normPU P 𝒰 p Z = eLpNorm' Z p (muU P 𝒰) := by
  unfold normPU eLpNorm' muU
  rw [lintegral_smul_measure, div_eq_mul_inv, mul_comm]
  rfl

theorem aestronglyMeasurable_muU {Z : X → ℝ} (h : AEMeasurable Z (P.restrict 𝒰)) :
    AEStronglyMeasurable Z (muU P 𝒰) :=
  (h.smul_measure _).aestronglyMeasurable

/-- **Minkowski's inequality** for `‖·‖_{p,𝒰}`. -/
theorem normPU_add_le (hp : 1 ≤ p) {f g : X → ℝ} (hf : AEMeasurable f (P.restrict 𝒰))
    (hg : AEMeasurable g (P.restrict 𝒰)) :
    normPU P 𝒰 p (fun V => f V + g V) ≤ normPU P 𝒰 p f + normPU P 𝒰 p g := by
  rw [normPU_eq, normPU_eq, normPU_eq]
  exact eLpNorm'_add_le (aestronglyMeasurable_muU hf) (aestronglyMeasurable_muU hg) hp

theorem normPU_sub_le (hp : 1 ≤ p) {f g : X → ℝ} (hf : AEMeasurable f (P.restrict 𝒰))
    (hg : AEMeasurable g (P.restrict 𝒰)) :
    normPU P 𝒰 p (fun V => f V - g V) ≤ normPU P 𝒰 p f + normPU P 𝒰 p g := by
  have h := normPU_add_le (P := P) (𝒰 := 𝒰) hp hf (g := fun V => -g V) hg.neg
  have e : normPU P 𝒰 p (fun V => -g V) = normPU P 𝒰 p g := by
    rw [normPU_eq, normPU_eq]
    exact eLpNorm'_congr_norm_ae (Filter.Eventually.of_forall fun V => norm_neg _)
  rw [e] at h
  simpa only [← sub_eq_add_neg] using h

theorem normPU_mono (hp : 0 ≤ p) (h𝒰 : MeasurableSet 𝒰) {f g : X → ℝ} (h : ∀ V ∈ 𝒰, |f V| ≤ |g V|) :
    normPU P 𝒰 p f ≤ normPU P 𝒰 p g := by
  rw [normPU_eq, normPU_eq]
  refine eLpNorm'_mono_ae hp ?_
  unfold muU
  refine Measure.ae_smul_measure ((ae_restrict_iff' h𝒰).2 ?_) _
  exact Filter.Eventually.of_forall fun V hV => by
    simpa only [Real.norm_eq_abs] using h V hV

theorem normPU_congr (h𝒰 : MeasurableSet 𝒰) {f g : X → ℝ} (h : ∀ V ∈ 𝒰, f V = g V) :
    normPU P 𝒰 p f = normPU P 𝒰 p g := by
  unfold normPU
  congr 2
  exact setLIntegral_congr_fun h𝒰 fun V hV => by rw [h V hV]

theorem normPU_const_mul (hp : 0 < p) (c : ℝ) (f : X → ℝ) :
    normPU P 𝒰 p (fun V => c * f V) = ENNReal.ofReal |c| * normPU P 𝒰 p f := by
  rw [normPU_eq, normPU_eq]
  have := eLpNorm'_const_smul (f := f) (μ := muU P 𝒰) c hp
  rw [show (fun V => c * f V) = c • f from rfl, this, ← ofReal_norm, Real.norm_eq_abs]

/-- **A bounded function**: `|Z| ≤ M` on `𝒰` gives `‖Z‖_{p,𝒰} ≤ M` (for `0 < P(𝒰) < ∞`). -/
theorem normPU_le_of_bound (hp : 0 < p) (h𝒰 : MeasurableSet 𝒰) (h0 : P 𝒰 ≠ 0) (hT : P 𝒰 ≠ ∞)
    {Z : X → ℝ} {M : ℝ} (hb : ∀ V ∈ 𝒰, |Z V| ≤ M) :
    normPU P 𝒰 p Z ≤ ENNReal.ofReal M := by
  unfold normPU
  have h1 : ∫⁻ V in 𝒰, ‖Z V‖ₑ ^ p ∂P ≤ ∫⁻ _ in 𝒰, ENNReal.ofReal M ^ p ∂P := by
    refine setLIntegral_mono' h𝒰 fun V hV => ?_
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hb V hV)
  rw [setLIntegral_const] at h1
  have h2 : (∫⁻ V in 𝒰, ‖Z V‖ₑ ^ p ∂P) / P 𝒰 ≤ ENNReal.ofReal M ^ p := by
    rw [ENNReal.div_le_iff h0 hT]
    exact h1
  calc ((∫⁻ V in 𝒰, ‖Z V‖ₑ ^ p ∂P) / P 𝒰) ^ (1 / p) ≤ (ENNReal.ofReal M ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h2 (by positivity)
    _ = ENNReal.ofReal M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end YMFlow.Lib.OneStep
end
end
