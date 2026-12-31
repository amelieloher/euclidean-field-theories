module

public import Phi44Eps.Defs.S20.Trial
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Means of functionals of polynomial growth and their derivatives

Paper `paper/phi44eps.tex`, line 8660 and the proof of Lemma 20.2(i), lines 8681–8686. Let `Ψ` be a function on a separable normed space `E` that is locally Lipschitz with a constant of polynomial growth (`PolyLip`), `L` a linear map from
a finite dimensional space to `E`, and `ν` a law on `E` with all moments. Then `k ↦ ∫ Ψ(Lk + v) ν(dv)` is in the same class (`polyLipschitz_mean`), and for almost every `k` its derivative in the direction `e` is the mean of the derivative
of `Ψ` in the direction `L e` (`ae_lineDeriv_mean`). The derivatives exist almost everywhere by Rademacher's theorem in `k` for fixed `v`, and Fubini's theorem.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace Phi44Eps.Proofs.LowerChainPath

variable {X : Type*} [Fintype X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `|Ψ(f) - Ψ(f')| ≤ C (1 + ‖f‖ + ‖f'‖)^m ‖f - f'‖`. -/
@[expose] def PolyLip (C : ℝ) (m : ℕ) (Ψ : E → ℝ) : Prop := 0 ≤ C ∧ ∀ f f' : E, |Ψ f - Ψ f'| ≤ C * (1 + ‖f‖ + ‖f'‖) ^ m * ‖f - f'‖

variable {C : ℝ} {m : ℕ} {Ψ : E → ℝ}

omit [NormedSpace ℝ E] in
theorem PolyLip.on_ball (h : PolyLip C m Ψ) {B : ℝ} {f f' : E} (hf : ‖f‖ ≤ B) (hf' : ‖f'‖ ≤ B) : |Ψ f - Ψ f'| ≤ C * (1 + 2 * B) ^ m * ‖f - f'‖ := by
  refine (h.2 f f').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) h.1) (norm_nonneg _))
  linarith

omit [NormedSpace ℝ E] in
theorem PolyLip.locallyLipschitz (h : PolyLip C m Ψ) : LocallyLipschitz Ψ := by
  intro f
  refine ⟨(C * (1 + 2 * (‖f‖ + 1)) ^ m).toNNReal, Metric.ball f 1, Metric.ball_mem_nhds f one_pos, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  have hB {a : E} (ha : a ∈ Metric.ball f 1) : ‖a‖ ≤ ‖f‖ + 1 := by
    have h1 := norm_le_norm_add_norm_sub' a f
    rw [Metric.mem_ball, dist_eq_norm] at ha
    linarith
  have h0 := h.1
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  exact h.on_ball (hB ha) (hB hb)

omit [NormedSpace ℝ E] in
theorem PolyLip.growth (h : PolyLip C m Ψ) (f : E) : |Ψ f| ≤ (|Ψ 0| + C) * (1 + ‖f‖) ^ (m + 1) := by
  have h0 := h.1
  have h1 := h.2 f 0
  rw [norm_zero, add_zero, sub_zero] at h1
  have h2 : |Ψ f| ≤ |Ψ 0| + |Ψ f - Ψ 0| := by
    have := abs_add_le (Ψ 0) (Ψ f - Ψ 0)
    rwa [add_sub_cancel] at this
  have h3 : 1 ≤ (1 + ‖f‖) ^ (m + 1) := one_le_pow₀ (by linarith [norm_nonneg f])
  have h4 : (1 + ‖f‖) ^ m * ‖f‖ ≤ (1 + ‖f‖) ^ (m + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc |Ψ f| ≤ |Ψ 0| + C * ((1 + ‖f‖) ^ m * ‖f‖) := by linarith
    _ ≤ |Ψ 0| * (1 + ‖f‖) ^ (m + 1) + C * (1 + ‖f‖) ^ (m + 1) := add_le_add (le_mul_of_one_le_right (abs_nonneg _) h3) (mul_le_mul_of_nonneg_left h4 h0)
    _ = _ := by ring

/-- The derivatives grow at most polynomially. -/
theorem PolyLip.abs_lineDeriv_le (h : PolyLip C m Ψ) (f c : E) : |lineDeriv ℝ Ψ f c| ≤ C * 3 ^ m * ‖c‖ * (1 + ‖f‖) ^ m := by
  have h0 := h.1
  have h1 : ‖lineDeriv ℝ Ψ f c‖ ≤ C * (1 + 2 * (‖f‖ + 1)) ^ m * ‖c‖ := by
    refine norm_lineDeriv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds f one_pos] with a ha
    have h2 := norm_le_norm_add_norm_sub' a f
    rw [Metric.mem_ball, dist_eq_norm] at ha
    exact h.on_ball (by linarith) (by linarith)
  refine h1.trans ?_
  have h3 : (1 + 2 * (‖f‖ + 1)) ^ m ≤ 3 ^ m * (1 + ‖f‖) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg f]) m
  calc C * (1 + 2 * (‖f‖ + 1)) ^ m * ‖c‖ ≤ C * (3 ^ m * (1 + ‖f‖) ^ m) * ‖c‖ := by gcongr
    _ = _ := by ring

/-! ### The mean -/

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [IsProbabilityMeasure ν]

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
/-- All moments of `a + ‖v‖`. -/
theorem integrable_add_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {u : Ω → ℝ} (hu0 : ∀ ω, 0 ≤ u ω) (hum : AEStronglyMeasurable u P)
    (hu : ∀ n : ℕ, Integrable (fun ω => u ω ^ n) P) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Integrable (fun ω => (a + u ω) ^ n) P := by
  refine (((integrable_const (a ^ n)).add (hu n)).const_mul (2 ^ (n - 1))).mono' ((aestronglyMeasurable_const.add hum).pow n) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg ha (hu0 ω)) n)]
  exact add_pow_le ha (hu0 ω) n

variable (L : (X → ℝ) →L[ℝ] E)

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem integrable_shift (h : PolyLip C m Ψ) (hν : ∀ n : ℕ, Integrable (fun v => ‖v‖ ^ n) ν) (f : E) : Integrable (fun v => Ψ (f + v)) ν := by
  have h0 := h.1
  refine ((integrable_add_pow (fun v => norm_nonneg v) continuous_norm.aestronglyMeasurable hν (a := 1 + ‖f‖) (by positivity) (m + 1)).const_mul (|Ψ 0| + C)).mono'
    (h.locallyLipschitz.continuous.comp (continuous_const_add f)).aestronglyMeasurable (.of_forall fun v => (h.growth _).trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  linarith [norm_add_le f v]

omit [SecondCountableTopology E] in
/-- The mean is in the class of functions that are locally Lipschitz with a constant of polynomial growth. -/
theorem polyLipschitz_mean (h : PolyLip C m Ψ) (hν : ∀ n : ℕ, Integrable (fun v => ‖v‖ ^ n) ν) : PolyLipschitz fun k => ∫ v, Ψ (L k + v) ∂ν := by
  have h0 := h.1
  have hi := integrable_add_pow (fun v => norm_nonneg v) continuous_norm.aestronglyMeasurable hν (a := 1) zero_le_one m
  have hp (v : E) : 0 ≤ (1 + ‖v‖) ^ m := by positivity
  refine ⟨C * (2 * (1 + ‖L‖)) ^ m * (∫ v, (1 + ‖v‖) ^ m ∂ν) * ‖L‖, m, fun k k' => ?_⟩
  have h1 (v : E) : ‖Ψ (L k + v) - Ψ (L k' + v)‖ ≤ C * (2 * (1 + ‖L‖)) ^ m * (1 + ‖k‖ + ‖k'‖) ^ m * ‖L‖ * ‖k - k'‖ * (1 + ‖v‖) ^ m := by
    have h2 := h.2 (L k + v) (L k' + v)
    rw [add_sub_add_right_eq_sub, ← map_sub] at h2
    have h3 : 1 + ‖L k + v‖ + ‖L k' + v‖ ≤ 2 * (1 + ‖L‖) * (1 + ‖k‖ + ‖k'‖) * (1 + ‖v‖) := by
      have a1 := (norm_add_le (L k) v).trans (add_le_add_left (L.le_opNorm k) _)
      have a2 := (norm_add_le (L k') v).trans (add_le_add_left (L.le_opNorm k') _)
      have b1 : 0 ≤ ‖L‖ := norm_nonneg _
      have b2 : 0 ≤ ‖k‖ + ‖k'‖ := by positivity
      have b3 : 0 ≤ ‖v‖ := norm_nonneg _
      have b4 : 0 ≤ ‖L‖ * (‖k‖ + ‖k'‖) := by positivity
      have b5 : 0 ≤ (‖L‖ + (‖k‖ + ‖k'‖) + ‖L‖ * (‖k‖ + ‖k'‖)) * ‖v‖ := by positivity
      nlinarith
    calc ‖Ψ (L k + v) - Ψ (L k' + v)‖ ≤ C * (2 * (1 + ‖L‖) * (1 + ‖k‖ + ‖k'‖) * (1 + ‖v‖)) ^ m * (‖L‖ * ‖k - k'‖) :=
          h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 m) h0) (L.le_opNorm _) (norm_nonneg _) (by positivity))
      _ = _ := by rw [mul_pow, mul_pow]; ring
  rw [← integral_sub (integrable_shift h hν _) (integrable_shift h hν _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall h1)).trans_eq ?_
  rw [integral_const_mul]
  ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- For fixed `v` the derivative of `Ψ` at `Lk + v` in the direction `L e` exists for almost every `k` (Rademacher). -/
theorem ae_lineDifferentiableAt (h : PolyLip C m Ψ) (e : X → ℝ) (v : E) : ∀ᵐ k : X → ℝ, LineDifferentiableAt ℝ Ψ (L k + v) (L e) := by
  have h1 : LocallyLipschitz fun k : X → ℝ => Ψ (L k + v) := h.locallyLipschitz.comp ((L.lipschitzWith.add (LipschitzWith.const v)).locallyLipschitz)
  filter_upwards [FormDomain.ae_differentiableAt_of_locallyLipschitz h1] with k hk
  have h2 : DifferentiableAt ℝ (fun t : ℝ => Ψ (L (k + t • e) + v)) 0 := hk.lineDifferentiableAt
  have e1 : (fun t : ℝ => Ψ (L (k + t • e) + v)) = fun t : ℝ => Ψ (L k + v + t • L e) := by
    funext t
    rw [map_add, map_smul]
    congr 1
    abel
  rw [e1] at h2
  exact h2

theorem ae_ae_lineDifferentiableAt (h : PolyLip C m Ψ) (e : X → ℝ) : ∀ᵐ k : X → ℝ, ∀ᵐ v ∂ν, LineDifferentiableAt ℝ Ψ (L k + v) (L e) := by
  have hms : MeasurableSet {p : (X → ℝ) × E | LineDifferentiableAt ℝ Ψ (L p.1 + p.2) (L e)} :=
    (by fun_prop : Continuous fun p : (X → ℝ) × E => L p.1 + p.2).measurable (measurableSet_lineDifferentiableAt h.locallyLipschitz.continuous)
  exact (Measure.ae_ae_comm hms).2 (.of_forall fun v => ae_lineDifferentiableAt L h e v)

omit [Fintype X] [SecondCountableTopology E] in
/-- The derivative passes under the mean (line 8684). -/
theorem lineDeriv_mean (h : PolyLip C m Ψ) (hν : ∀ n : ℕ, Integrable (fun v => ‖v‖ ^ n) ν) (e k : X → ℝ) (hk : ∀ᵐ v ∂ν, LineDifferentiableAt ℝ Ψ (L k + v) (L e)) :
    lineDeriv ℝ (fun k => ∫ v, Ψ (L k + v) ∂ν) k e = ∫ v, lineDeriv ℝ Ψ (L k + v) (L e) ∂ν := by
  have h0 := h.1
  let b : E → ℝ := fun v => C * 2 ^ m * ((1 + ‖L k‖ + ‖L e‖) + ‖v‖) ^ m * ‖L e‖
  have hb : Integrable b ν := ((integrable_add_pow (fun v => norm_nonneg v) continuous_norm.aestronglyMeasurable hν (by positivity) m).const_mul _).mul_const _
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := ν) (F := fun (t : ℝ) v => Ψ (L k + v + t • L e)) (F' := fun v => lineDeriv ℝ Ψ (L k + v) (L e)) (x₀ := 0)
    (bound := b) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => (h.locallyLipschitz.continuous.comp (by fun_prop : Continuous fun v : E => L k + v + t • L e)).aestronglyMeasurable)
    (by simpa using integrable_shift h hν (L k))
    ((measurable_lineDeriv h.locallyLipschitz.continuous).comp (measurable_const_add (L k))).aestronglyMeasurable
    (.of_forall fun v => LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_) hb (hk.mono fun v hv => hv.hasLineDerivAt)
  · have e1 : lineDeriv ℝ (fun k => ∫ v, Ψ (L k + v) ∂ν) k e = deriv (fun t : ℝ => ∫ v, Ψ (L k + v + t • L e) ∂ν) 0 := by
      unfold lineDeriv
      congr 1
      funext t
      refine integral_congr_ae (.of_forall fun v => ?_)
      simp only [map_add, map_smul]
      congr 1
      abel
    rw [e1]
    exact hd.2.deriv
  · have hB {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) : ‖L k + v + t • L e‖ ≤ ‖L k‖ + ‖v‖ + ‖L e‖ := by
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
      rw [norm_smul]
      rw [mem_ball_zero_iff] at ht
      exact mul_le_of_le_one_left (norm_nonneg _) ht.le
    have hbn : 0 ≤ b v := by positivity
    rw [Real.coe_nnabs, abs_of_nonneg hbn, Real.dist_eq, Real.dist_eq]
    refine (h.on_ball (hB ht) (hB hs)).trans ?_
    have e2 : L k + v + t • L e - (L k + v + s • L e) = (t - s) • L e := by rw [sub_smul]; abel
    rw [e2, norm_smul, Real.norm_eq_abs]
    have h3 : (1 + 2 * (‖L k‖ + ‖v‖ + ‖L e‖)) ^ m ≤ 2 ^ m * ((1 + ‖L k‖ + ‖L e‖) + ‖v‖) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    calc C * (1 + 2 * (‖L k‖ + ‖v‖ + ‖L e‖)) ^ m * (|t - s| * ‖L e‖) ≤ C * (2 ^ m * ((1 + ‖L k‖ + ‖L e‖) + ‖v‖) ^ m) * (|t - s| * ‖L e‖) := by gcongr
      _ = b v * |t - s| := by simp only [b]; ring

end Phi44Eps.Proofs.LowerChainPath
