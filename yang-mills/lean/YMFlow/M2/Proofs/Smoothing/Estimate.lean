module

public import YMFlow.M2.Proofs.Smoothing.Near
public import YMFlow.M2.Proofs.Smoothing.Shift
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import YMFlow.Lib.Haar.Haar02

/-!
# l.smoothing: the main estimate (10:118-131)

For fields `A`, `A'` with `A = A'` on the tree:
`‖E[D³𝓡(A+Z)] - E[D³𝓡(A'+Z)]‖_{e,D} ≤ 2(q)^{1/2} (‖Φ(A+Z)‖_{L²} + ‖Φ(A'+Z)‖_{L²}) + |L|³ E[far]`,
with `Φ` the row sum of the near part (`nearRow`), `q ≤ |Y_f| max_{Y}|A - A'|² / c` the exponent of the
change of measure (`gauss_shift`) on the free links `Y_f` of `Y_m(e)`, and `far` the termwise row sums
of the far terms at `A + Z` and `A' + Z`. The paper differentiates in `s` and applies Cauchy-Schwarz
(10:118-129); here the likelihood ratio of the two endpoints is used, and the case `q > 1` is bounded
directly.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Sums of integrals -/

theorem swap_sum {X : Type} [MeasurableSpace X] (μ : Measure X) (w : (Fin 2 → Link ℤ) → ℝ≥0∞)
    (F : (Fin 2 → Link ℤ) → (Fin 3 → LieIdx N) → X → ℝ≥0∞) (hF : ∀ es' as, Measurable (F es' as)) :
    ∑' es', w es' * ∑ as, ∫⁻ x, F es' as x ∂μ = ∫⁻ x, ∑' es', w es' * ∑ as, F es' as x ∂μ := by
  rw [lintegral_tsum (f := fun es' x => w es' * ∑ as, F es' as x) fun es' =>
    (measurable_const.mul (Finset.measurable_fun_sum _ fun as _ => hF es' as)).aemeasurable]
  refine tsum_congr fun es' => ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun as _ => hF es' as),
    lintegral_finsetSum _ fun as _ => hF es' as]

/-- `∫ f ≤ (∫ f²)^{1/2}` on a probability space. -/
theorem lintegral_le_sqrt {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa using h

/-! ## The exponent of the change of measure -/

theorem norm_coordOn_sq (S : Finset (Link ℤ)) (X : Field ℤ (Lie N)) :
    ‖Lib.Haar.coordOn S X‖ ^ 2 = ∑ s : S, ‖X s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (lieBasis N).sum_sq_inner_right (X s)]
  simp [Lib.Haar.coordOn]

theorem fieldSup_sub_comm (A A' : Field ℤ (Lie N)) (S : Set (Link ℤ)) :
    fieldSup (A - A') S = fieldSup (A' - A) S := by
  unfold fieldSup
  congr 1; funext f; congr 1; funext _
  rw [Pi.sub_apply, Pi.sub_apply, ← nnnorm_neg, neg_sub]

theorem two_sqrt_le {S : Finset (Link ℤ)} {Y : Set (Link ℤ)} (hSY : ∀ f ∈ S, f ∈ Y)
    {X : Field ℤ (Lie N)} {c q : ℝ} (hc : 0 < c) (hq0 : 0 ≤ q) (hq : c * q ≤ ‖Lib.Haar.coordOn S X‖ ^ 2) :
    ENNReal.ofReal (2 * Real.sqrt q) ≤
      ENNReal.ofReal (2 * Real.sqrt (S.card / c)) * fieldSup X Y := by
  by_cases htop : fieldSup X Y = ∞
  · rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hS : S = ∅ := Finset.card_eq_zero.1 h0
      subst hS
      have : ‖Lib.Haar.coordOn (∅ : Finset (Link ℤ)) X‖ ^ 2 = 0 := by rw [norm_coordOn_sq]; simp
      have hq' : q = 0 := le_antisymm (by nlinarith) hq0
      simp [hq']
    · rw [htop, ENNReal.mul_top]
      · exact le_top
      · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        have : (0 : ℝ) < S.card / c := div_pos (by exact_mod_cast hpos) hc
        positivity
  · set δ := (fieldSup X Y).toReal
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hle : ∀ f ∈ S, ‖X f‖ ≤ δ := fun f hf => by
      have h1 : (‖X f‖₊ : ℝ≥0∞) ≤ fieldSup X Y :=
        le_iSup₂ (f := fun f (_ : f ∈ Y) => (‖X f‖₊ : ℝ≥0∞)) f (hSY f hf)
      have h2 := ENNReal.toReal_mono htop h1
      simpa using h2
    have hv : ‖Lib.Haar.coordOn S X‖ ^ 2 ≤ S.card * δ ^ 2 := by
      rw [norm_coordOn_sq]
      calc ∑ s : S, ‖X s‖ ^ 2 ≤ ∑ _s : S, δ ^ 2 :=
            Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hle s s.2) 2
        _ = S.card * δ ^ 2 := by simp
    have hq' : q ≤ S.card / c * δ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
    have hsq : Real.sqrt q ≤ Real.sqrt (S.card / c) * δ := by
      calc Real.sqrt q ≤ Real.sqrt (S.card / c * δ ^ 2) := Real.sqrt_le_sqrt hq'
        _ = Real.sqrt (S.card / c) * δ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0]
    calc ENNReal.ofReal (2 * Real.sqrt q) ≤ ENNReal.ofReal (2 * Real.sqrt (S.card / c) * δ) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop]

/-- `min(a (e^q - 1)^{1/2}, a + a') ≤ 2 q^{1/2} (a + a')`. -/
theorem min_bound {a a' : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) {x : ℝ≥0∞}
    (h1 : x ≤ a * ENNReal.ofReal (Real.exp q - 1) ^ (1 / 2 : ℝ)) (h2 : x ≤ a + a') :
    x ≤ ENNReal.ofReal (2 * Real.sqrt q) * (a + a') := by
  by_cases hq1 : q ≤ 1
  · refine h1.trans ?_
    rw [mul_comm (ENNReal.ofReal _)]
    gcongr
    · exact le_self_add
    · rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [Real.add_one_le_exp q]) (by norm_num),
        ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := Real.abs_exp_sub_one_sub_id_le (x := q) (by rw [abs_of_nonneg hq]; exact hq1)
      have he : Real.exp q - 1 ≤ 4 * q := by
        have := (abs_le.1 hb).2; nlinarith
      calc Real.sqrt (Real.exp q - 1) ≤ Real.sqrt (4 * q) := Real.sqrt_le_sqrt he
        _ = 2 * Real.sqrt q := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · refine h2.trans ?_
    calc a + a' = 1 * (a + a') := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 1 ≤ Real.sqrt q := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
        linarith

end YMFlow.M2.Proofs.Smoothing
