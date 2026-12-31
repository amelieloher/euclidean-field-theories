module

public import YMFlow.M1.Proofs.ManySteps.Part
public import YMFlow.M1.Proofs.ManySteps.Growth
public import YMFlow.M1.Proofs.ManySteps.Expect
public import YMFlow.M1.Defs.Cstar
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Series.Series03

/-!
# The forms `R^k` of the shifted polynomial

For a polynomial `P` and a centred field `Z̃` with bounded moments, `R^k(e_1..e_k)` is the multilinear
map `x ↦ Σ_r C(k+r,k) Σ_{e'_1..e'_r} E[P^{k+r}(e,e')[x, Z̃_{e'}]]`; here it is a Bochner integral of
multilinear maps. Its weighted norm is at most a constant times `‖P‖°_ν`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {d : ℕ}

/-- `E[F(·, Z̃_{e'})]` as a multilinear map of the first `k` arguments. -/
def Rterm (μ : Measure Ω₀) (Zt : Ω₀ → Field ℤ (Lie N)) {k r : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) (es2 : Fin r → Link ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ :=
  ∫ ω, partR F (fun s => Zt ω (es2 s)) ∂μ

/-- The bound for the expectation of a product of `r` norms of values. -/
def mprod (M : ℕ → ℝ) (r : ℕ) : ℝ := 1 + r * 2 ^ r * (0 ^ r + M r)

theorem mprod_nonneg {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) (r : ℕ) : 0 ≤ mprod M r := by
  unfold mprod
  have := hM r
  positivity

theorem integrable_part {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)}
    (hZm : Measurable Zt) {M : ℕ → ℝ} (hM : MomBound μ Zt M) {k r : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) (es2 : Fin r → Link ℤ) :
    Integrable (fun ω => partR F (fun s => Zt ω (es2 s))) μ ∧
      ‖Rterm μ Zt F es2‖ ≤ ‖F‖ * mprod M r := by
  obtain ⟨hInt, hle⟩ := prod_moment hZm hM (le_refl (0 : ℝ)) es2
  have hmeas : Measurable fun ω => fun s : Fin r => Zt ω (es2 s) :=
    measurable_pi_lambda _ fun s => measurable_Y_apply hZm _
  have hsm : AEStronglyMeasurable (fun ω => partR F (fun s => Zt ω (es2 s))) μ :=
    (continuous_partR F).comp_aestronglyMeasurable hmeas.aestronglyMeasurable
  have hbd : ∀ ω, ‖partR F (fun s => Zt ω (es2 s))‖ ≤ ‖F‖ * ∏ s, (0 + ‖Zt ω (es2 s)‖) := by
    intro ω
    simpa only [zero_add] using norm_partR_apply_le F (fun s => Zt ω (es2 s))
  have hg : Integrable (fun ω => ‖F‖ * ∏ s, (0 + ‖Zt ω (es2 s)‖)) μ := hInt.const_mul _
  refine ⟨hg.mono' hsm (Filter.Eventually.of_forall fun ω => hbd ω), ?_⟩
  unfold Rterm
  calc ‖∫ ω, partR F (fun s => Zt ω (es2 s)) ∂μ‖
      ≤ ∫ ω, ‖F‖ * ∏ s, (0 + ‖Zt ω (es2 s)‖) ∂μ :=
        norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hbd)
    _ = ‖F‖ * ∫ ω, ∏ s, (0 + ‖Zt ω (es2 s)‖) ∂μ := integral_const_mul _ _
    _ ≤ ‖F‖ * mprod M r := by
        unfold mprod
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

theorem Rterm_apply {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)}
    (hZm : Measurable Zt) {M : ℕ → ℝ} (hM : MomBound μ Zt M) {k r : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) (es2 : Fin r → Link ℤ)
    (x : Fin k → Lie N) :
    Rterm μ Zt F es2 x = ∫ ω, F (Fin.append x (fun s => Zt ω (es2 s))) ∂μ := by
  have h := ContinuousLinearMap.integral_comp_comm (evalL x) (integrable_part hZm hM F es2).1
  simp only [evalL_apply, partR_apply] at h
  exact h.symm

/-- The form `R^k` of the polynomial `P` and the field `Z̃`:
`R^k(e) = Σ_{r ≤ d} C(k+r,k) Σ_{e'} E[P^{k+r}(e,e')[·, Z̃_{e'}]]`. -/
def Rk (μ : Measure Ω₀) (Zt : Ω₀ → Field ℤ (Lie N)) (P : Poly N d) (k : ℕ) : Form N k :=
  fun es1 => ∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) •
    ∑' es2 : Fin r → Link ℤ, Rterm μ Zt (P.coef (k + r) (Fin.append es1 es2)) es2

theorem tupleRadius_append_left {k r : ℕ} (es1 : Fin k → Link ℤ) (es2 : Fin r → Link ℤ) :
    tupleRadius es1 ≤ tupleRadius (Fin.append es1 es2) := by
  unfold tupleRadius
  refine Finset.sup_le fun i _ => ?_
  have := Lib.Laplace.tupleRadius_ge (Fin.append es1 es2) (Fin.castAdd r i)
  rw [Fin.append_left] at this
  exact this

theorem summable_fiber {k r : ℕ} (f : (Fin (k + r) → Link ℤ) → ℝ) (hf : Summable f)
    (es1 : Fin k → Link ℤ) : Summable fun es2 : Fin r → Link ℤ => f (Fin.append es1 es2) := by
  have h : Summable fun p : (Fin k → Link ℤ) × (Fin r → Link ℤ) => f (Fin.append p.1 p.2) :=
    (Fin.appendEquiv k r).summable_iff.2 hf
  exact h.prod_factor es1

theorem tsum_append_ennreal {k r : ℕ} (f : (Fin (k + r) → Link ℤ) → ℝ≥0∞) :
    ∑' es1 : Fin k → Link ℤ, ∑' es2 : Fin r → Link ℤ, f (Fin.append es1 es2) = ∑' es, f es := by
  rw [← ENNReal.tsum_prod]
  exact (Fin.appendEquiv k r).tsum_eq f

theorem summable_norm_coef {P : Poly N d} {ν : ℝ} (hν : 0 ≤ ν) (hP : P.wnorm ν ≠ ⊤) (l : ℕ) :
    Summable fun es : Fin l → Link ℤ => ‖P.coef l es‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun es => ?_) (Lib.Series.summable_wnorm hP l)
  have : 1 ≤ Real.exp (ν * (tupleRadius es : ℝ)) := Real.one_le_exp (by positivity)
  nlinarith [norm_nonneg (P.coef l es)]

section Rk

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d}

theorem summable_norm_Rterm (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν)
    (hP : P.wnorm ν ≠ ⊤) (k r : ℕ) (es1 : Fin k → Link ℤ) :
    Summable fun es2 : Fin r → Link ℤ =>
      ‖Rterm μ Zt (P.coef (k + r) (Fin.append es1 es2)) es2‖ :=
  Summable.of_nonneg_of_le (fun _ => ContinuousMultilinearMap.opNorm_nonneg _) (fun es2 => by
    have := (integrable_part hZm hM (P.coef (k + r) (Fin.append es1 es2)) es2).2
    rwa [mul_comm] at this)
    ((summable_fiber _ (summable_norm_coef hν hP (k + r)) es1).mul_left (mprod M r))

theorem Rk_apply (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν) (hP : P.wnorm ν ≠ ⊤)
    (k : ℕ) (es1 : Fin k → Link ℤ) (x : Fin k → Lie N) :
    Rk μ Zt P k es1 x = ∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) *
      ∑' es2 : Fin r → Link ℤ,
        ∫ ω, P.coef (k + r) (Fin.append es1 es2) (Fin.append x (fun s => Zt ω (es2 s))) ∂μ := by
  have h1 : ∀ r : ℕ, (∑' es2 : Fin r → Link ℤ,
      Rterm μ Zt (P.coef (k + r) (Fin.append es1 es2)) es2) x =
      ∑' es2 : Fin r → Link ℤ,
        ∫ ω, P.coef (k + r) (Fin.append es1 es2) (Fin.append x (fun s => Zt ω (es2 s))) ∂μ := by
    intro r
    rw [cmlm_tsum_apply (summable_norm_Rterm hZm hM hν hP k r es1)]
    exact tsum_congr fun es2 => Rterm_apply hZm hM _ es2 x
  show (∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) •
    ∑' es2 : Fin r → Link ℤ, Rterm μ Zt (P.coef (k + r) (Fin.append es1 es2)) es2) x = _
  rw [sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_apply, smul_eq_mul, h1]

theorem norm_Rk_le (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν) (hP : P.wnorm ν ≠ ⊤)
    (k : ℕ) (es1 : Fin k → Link ℤ) :
    ‖Rk μ Zt P k es1‖ ≤ ∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) *
      (mprod M r * ∑' es2 : Fin r → Link ℤ, ‖P.coef (k + r) (Fin.append es1 es2)‖) := by
  unfold Rk
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, Real.norm_natCast]
  gcongr
  have hs := summable_norm_Rterm hZm hM hν hP k r es1
  have hs2 := (summable_fiber _ (summable_norm_coef hν hP (k + r)) es1).mul_left (mprod M r)
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum (fun es2 => by
      have := (integrable_part hZm hM (P.coef (k + r) (Fin.append es1 es2)) es2).2
      rwa [mul_comm] at this) hs hs2)

theorem enorm_Rk_le (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν) (hP : P.wnorm ν ≠ ⊤)
    (k : ℕ) (es1 : Fin k → Link ℤ) :
    ENNReal.ofReal (Real.exp (ν * tupleRadius es1)) * (‖Rk μ Zt P k es1‖₊ : ℝ≥0∞) ≤
      ∑ r ∈ Finset.range (d + 1), ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
        ∑' es2 : Fin r → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius (Fin.append es1 es2))) *
          (‖P.coef (k + r) (Fin.append es1 es2)‖₊ : ℝ≥0∞) := by
  have hm0 := mprod_nonneg (fun n => momBound_nonneg hM n)
  have h1 : (‖Rk μ Zt P k es1‖₊ : ℝ≥0∞) ≤ ∑ r ∈ Finset.range (d + 1),
      ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
        ∑' es2 : Fin r → Link ℤ, (‖P.coef (k + r) (Fin.append es1 es2)‖₊ : ℝ≥0∞) := by
    have e1 : ∀ {E : Type} [NormedAddCommGroup E] (x : E), (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ :=
      fun x => by rw [ofReal_norm]; rfl
    rw [e1]
    refine (ENNReal.ofReal_le_ofReal (norm_Rk_le hZm hM hν hP k es1)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => by have := hm0 r; positivity)]
    refine Finset.sum_le_sum fun r _ => le_of_eq ?_
    have hsn := summable_fiber _ (summable_norm_coef hν hP (k + r)) es1
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (hm0 r)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsn]
    simp [e1]
  calc ENNReal.ofReal (Real.exp (ν * tupleRadius es1)) * (‖Rk μ Zt P k es1‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal (Real.exp (ν * tupleRadius es1)) * ∑ r ∈ Finset.range (d + 1),
        ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
          ∑' es2 : Fin r → Link ℤ, (‖P.coef (k + r) (Fin.append es1 es2)‖₊ : ℝ≥0∞) := by gcongr
    _ = ∑ r ∈ Finset.range (d + 1), ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
          ∑' es2 : Fin r → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es1)) *
            (‖P.coef (k + r) (Fin.append es1 es2)‖₊ : ℝ≥0∞) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun es2 => ?_) _
        gcongr
        exact tupleRadius_append_left es1 es2

theorem onorm_Rk_le (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν) (hP : P.wnorm ν ≠ ⊤)
    (k : ℕ) :
    (Rk μ Zt P k).onorm ν ≤
      ENNReal.ofReal (∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) * mprod M r) * P.wnorm ν := by
  have hm0 := mprod_nonneg (fun n => momBound_nonneg hM n)
  unfold Form.onorm
  calc ∑' es1 : Fin k → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es1)) *
        (‖Rk μ Zt P k es1‖₊ : ℝ≥0∞)
      ≤ ∑' es1 : Fin k → Link ℤ, ∑ r ∈ Finset.range (d + 1),
        ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
        ∑' es2 : Fin r → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius (Fin.append es1 es2))) *
          (‖P.coef (k + r) (Fin.append es1 es2)‖₊ : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun es1 => enorm_Rk_le hZm hM hν hP k es1
    _ = ∑ r ∈ Finset.range (d + 1), ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
        ∑' es : Fin (k + r) → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
          (‖P.coef (k + r) es‖₊ : ℝ≥0∞) := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_append_ennreal fun es => ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
          (‖P.coef (k + r) es‖₊ : ℝ≥0∞)
    _ ≤ ∑ r ∈ Finset.range (d + 1), ENNReal.ofReal (((k + r).choose k : ℝ) * mprod M r) *
        P.wnorm ν := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _
        by_cases hr : k + r ≤ d
        · unfold Poly.wnorm
          exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
            ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
            (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
        · have h0 : P.coef (k + r) = 0 := P.coef_eq_zero _ (by omega)
          simp [h0]
    _ = _ := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun r _ => by
          have := hm0 r; positivity)]

end Rk

end YMFlow.M1.ManySteps
