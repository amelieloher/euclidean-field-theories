module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import SigmaModel.Proofs.Grad.CompactLift.Approx

/-!
The potential of a smooth vector field on a finite coordinate space, by averaging the line
integrals which start in the unit ball. Its gradient differs from the field by an average of
the antisymmetric derivative, and both averaging maps are bounded in `L²` on balls.

It is used to prove that the response in `GradCompactLift.Stmt` (the target of this part,
Paper 2) is unique, so that it agrees with the response of the conditional coupling.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Smooth parameter integrals over compact sets -/

theorem hasFDerivAt_setIntegral_param {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
    [BorelSpace P] [SecondCountableTopology P] (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {G : E × P → ℝ} (hG : ContDiff ℝ 1 G) (x₀ : E) :
    HasFDerivAt (fun x => ∫ q in K, G (x, q) ∂μ)
      (∫ q in K, (fderiv ℝ G (x₀, q)).comp (ContinuousLinearMap.inl ℝ E P) ∂μ) x₀ := by
  have hd : Continuous fun p : E × P => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E P) :=
    (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hc (x : E) : Continuous fun q : P => G (x, q) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := closedBall x₀ 1)
    (bound := fun _ => C)
    (F' := fun x q => (fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inl ℝ E P))
    (closedBall_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc x₀).continuousOn.integrableOn_compact hK)
    ((hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    (integrableOn_const hK.measure_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with q hq x hx
    exact hC (x, q) ⟨hx, hq⟩
  · refine Eventually.of_forall fun q x _ => ?_
    exact ((hG.differentiable one_ne_zero) (x, q)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x q)

theorem fderiv_setIntegral_param {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
    [BorelSpace P] [SecondCountableTopology P] (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {G : E × P → ℝ} (hG : ContDiff ℝ 1 G) (x v : E) :
    fderiv ℝ (fun x => ∫ q in K, G (x, q) ∂μ) x v = ∫ q in K, fderiv ℝ G (x, q) (v, 0) ∂μ := by
  have hd : Continuous fun q : P =>
      (fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inl ℝ E P) :=
    ((hG.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  rw [(hasFDerivAt_setIntegral_param μ hK hG x).fderiv,
    ContinuousLinearMap.integral_apply (hd.continuousOn.integrableOn_compact hK)]
  rfl

theorem contDiff_setIntegral_param {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
    [BorelSpace P] [SecondCountableTopology P] (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {G : E × P → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => ∫ q in K, G (x, q) ∂μ) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have key : ∀ (n : ℕ) (G : E × P → ℝ), ContDiff ℝ ∞ G →
      ContDiff ℝ n (fun x => ∫ q in K, G (x, q) ∂μ) := by
    intro n
    induction n with
    | zero =>
      intro G hG
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x =>
        (hasFDerivAt_setIntegral_param μ hK (hG.of_le (by simp)) x).continuousAt
    | succ n ih =>
      intro G hG
      have h1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x => (hasFDerivAt_setIntegral_param μ hK h1 x).differentiableAt,
        fun h => absurd h (by simp), fun y => ?_⟩
      have he : (fun x => fderiv ℝ (fun x => ∫ q in K, G (x, q) ∂μ) x y) =
          fun x => ∫ q in K, fderiv ℝ G (x, q) (y, 0) ∂μ :=
        funext fun x => fderiv_setIntegral_param μ hK h1 x y
      rw [he]
      exact ih (fun p => fderiv ℝ G p (y, 0))
        ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  exact contDiff_infty.mpr fun n => key n G hG

/-! ## The paths from the unit ball -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The parameters of the paths: a starting point in the unit ball and a time. -/
@[expose] def pathBox (κ : Type*) [Fintype κ] : Set ((κ → ℝ) × ℝ) :=
  closedBall (0 : κ → ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The point at time `q.2` on the segment from `q.1` to `x`. -/
@[expose] def pathPoint (x : κ → ℝ) (q : (κ → ℝ) × ℝ) : κ → ℝ :=
  q.1 + q.2 • (x - q.1)

omit [DecidableEq κ] in
theorem isCompact_pathBox : IsCompact (pathBox κ) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

omit [DecidableEq κ] in
theorem lintegral_affine (t : ℝ) (ht : t ≠ 0) (w : κ → ℝ) (F : (κ → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ x, F (t • x + w) = ENNReal.ofReal |(t ^ Fintype.card κ)⁻¹| * ∫⁻ x, F x := by
  have h1 : Measurable fun z => F (z + w) := hF.comp (measurable_add_const w)
  have h2 := lintegral_map (μ := (volume : Measure (κ → ℝ))) h1 (measurable_const_smul t)
  rw [Measure.map_addHaar_smul volume ht, lintegral_smul_measure,
    Module.finrank_fintype_fun_eq_card] at h2
  rw [← h2, lintegral_add_right_eq_self, smul_eq_mul]

omit [DecidableEq κ] in
private theorem affine_le {t : ℝ} (ht : 1 / 2 ≤ t) (w : κ → ℝ) (F : (κ → ℝ) → ℝ≥0∞)
    (hF : Measurable F) {s S : Set (κ → ℝ)} (hs : MeasurableSet s) (hS : MeasurableSet S)
    (hm : ∀ x ∈ s, t • x + w ∈ S) :
    ∫⁻ x in s, F (t • x + w) ≤ 2 ^ Fintype.card κ * ∫⁻ z in S, F z := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h1 : ∫⁻ x in s, F (t • x + w) ≤ ∫⁻ x, S.indicator F (t • x + w) := by
    rw [← lintegral_indicator hs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (hm x hx)]
    · rw [indicator_of_notMem hx]
      exact zero_le
  rw [lintegral_affine t ht0.ne' w _ (hF.indicator hS), lintegral_indicator hS] at h1
  refine h1.trans (mul_le_mul_left ?_ _)
  have h2 : |(t ^ Fintype.card κ)⁻¹| ≤ 2 ^ Fintype.card κ := by
    rw [abs_of_nonneg (by positivity), ← inv_pow]
    have h3 : t⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ ht0 two_pos]
      simpa using ht
    exact pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) h3 _
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

omit [DecidableEq κ] in
private theorem pathPoint_norm_le {R : ℝ} {x y : κ → ℝ} {t : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : y + t • (x - y) ∈ closedBall (0 : κ → ℝ) (max R 1) := by
  have he : y + t • (x - y) = (1 - t) • y + t • x := by module
  rw [he]
  exact (convex_closedBall (0 : κ → ℝ) (max R 1))
    (mem_closedBall_zero_iff.mpr (hy.trans (le_max_right _ _)))
    (mem_closedBall_zero_iff.mpr (hx.trans (le_max_left _ _)))
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

omit [DecidableEq κ] in
/-- The paths from the unit ball to a ball spread mass by a bounded factor. -/
theorem lintegral_path_le (R : ℝ) (F : (κ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x in closedBall (0 : κ → ℝ) R, ∫⁻ q in pathBox κ, F (pathPoint x q) ≤
      (2 ^ Fintype.card κ * (volume (closedBall (0 : κ → ℝ) 1) +
        volume (closedBall (0 : κ → ℝ) R))) * ∫⁻ z in closedBall (0 : κ → ℝ) (max R 1), F z := by
  set B := closedBall (0 : κ → ℝ) R with hB
  set Q := closedBall (0 : κ → ℝ) 1 with hQ
  set S := closedBall (0 : κ → ℝ) (max R 1) with hS
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have hQm : MeasurableSet Q := isClosed_closedBall.measurableSet
  have hSm : MeasurableSet S := isClosed_closedBall.measurableSet
  have hm : Measurable fun p : (κ → ℝ) × ((κ → ℝ) × ℝ) => F (pathPoint p.1 p.2) := by
    refine hF.comp (Continuous.measurable ?_)
    unfold pathPoint
    fun_prop
  have hrestr : (volume : Measure ((κ → ℝ) × ℝ)).restrict (pathBox κ) =
      (volume.restrict Q).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict]
    rfl
  have hswap : ∫⁻ x in B, ∫⁻ q in pathBox κ, F (pathPoint x q) =
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ x in B, F (pathPoint x (y, t)) := by
    rw [lintegral_lintegral_swap hm.aemeasurable, hrestr, lintegral_prod_symm]
    exact hm.lintegral_prod_left'.aemeasurable
  rw [hswap]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ x in B, F (pathPoint x (y, t)) ≤
      (2 ^ Fintype.card κ * (volume Q + volume B)) * ∫⁻ z in S, F z := by
    intro t ht
    rcases le_total (1 / 2) t with h | h
    · have h1 : ∀ y ∈ Q, ∫⁻ x in B, F (pathPoint x (y, t)) ≤
          2 ^ Fintype.card κ * ∫⁻ z in S, F z := by
        intro y hy
        have he (x : κ → ℝ) : pathPoint x (y, t) = t • x + (1 - t) • y := by
          simp only [pathPoint]
          module
        simp only [he]
        refine affine_le h _ F hF hBm hSm fun x hx => ?_
        have := pathPoint_norm_le (mem_closedBall_zero_iff.mp hx)
          (mem_closedBall_zero_iff.mp hy) ht
        rwa [show y + t • (x - y) = t • x + (1 - t) • y by module] at this
      refine (setLIntegral_mono measurable_const h1).trans ?_
      rw [setLIntegral_const, mul_right_comm]
      exact mul_le_mul_left (mul_le_mul_right le_self_add _) _
    · have h1 : ∀ x ∈ B, ∫⁻ y in Q, F (pathPoint x (y, t)) ≤
          2 ^ Fintype.card κ * ∫⁻ z in S, F z := by
        intro x hx
        have he (y : κ → ℝ) : pathPoint x (y, t) = (1 - t) • y + t • x := by
          simp only [pathPoint]
          module
        simp only [he]
        refine affine_le (by linarith) _ F hF hQm hSm fun y hy => ?_
        have := pathPoint_norm_le (mem_closedBall_zero_iff.mp hx)
          (mem_closedBall_zero_iff.mp hy) ht
        rwa [show y + t • (x - y) = (1 - t) • y + t • x by module] at this
      have hm' : Measurable fun p : (κ → ℝ) × (κ → ℝ) => F (pathPoint p.2 (p.1, t)) := by
        refine hF.comp (Continuous.measurable ?_)
        unfold pathPoint
        fun_prop
      rw [lintegral_lintegral_swap hm'.aemeasurable]
      refine (setLIntegral_mono measurable_const h1).trans ?_
      rw [setLIntegral_const, mul_right_comm]
      exact mul_le_mul_left (mul_le_mul_right le_add_self _) _
  refine (setLIntegral_mono measurable_const hbound).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

omit [DecidableEq κ] in
private theorem sq_setIntegral_le {P : Type*} [MeasurableSpace P] [TopologicalSpace P]
    [OpensMeasurableSpace P] [T2Space P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {g : P → ℝ} (hg : Continuous g) :
    (∫ q in K, g q ∂μ) ^ 2 ≤ μ.real K * ∫ q in K, g q ^ 2 ∂μ := by
  have i1 : IntegrableOn g K μ := hg.continuousOn.integrableOn_compact hK
  have i2 : IntegrableOn (fun q => g q ^ 2) K μ := (hg.pow 2).continuousOn.integrableOn_compact hK
  have i3 : IntegrableOn (fun _ => (1 : ℝ)) K μ := integrableOn_const hK.measure_lt_top.ne
  set m : ℝ := μ.real K with hm
  set I : ℝ := ∫ q in K, g q ∂μ with hI
  have h0 : 0 ≤ ∫ q in K, (m * g q - I) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have he : (fun q => (m * g q - I) ^ 2) =
      fun q => (m ^ 2 * g q ^ 2 - (2 * m * I) * g q) + I ^ 2 * 1 := by
    funext q
    ring
  have j1 := i2.const_mul (m ^ 2)
  have j2 := i1.const_mul (2 * m * I)
  have j3 := i3.const_mul (I ^ 2)
  have j12 : Integrable (fun q => m ^ 2 * g q ^ 2 - (2 * m * I) * g q) (μ.restrict K) :=
    j1.sub j2
  rw [he, integral_add j12 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, ← hm, ← hI] at h0
  rcases eq_or_lt_of_le (show 0 ≤ m from measureReal_nonneg) with hz | hpos
  · have hμ : μ K = 0 := by
      have h1 : μ.real K = 0 := hz.symm
      exact (measureReal_eq_zero_iff hK.measure_lt_top.ne).mp h1
    rw [hI, setIntegral_measure_zero g hμ, ← hz]
    simp
  · have h1 : 0 ≤ m * (m * (∫ q in K, g q ^ 2 ∂μ) - I ^ 2) := by
      nlinarith
    have h2 := nonneg_of_mul_nonneg_right h1 hpos
    linarith

omit [DecidableEq κ] in
/-- The `L²` bound for an average along the paths of functions controlled by a field. -/
theorem setIntegral_sq_path_le (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ A : κ → (κ → ℝ) → ℝ, (∀ a, Continuous (A a)) → ∀ h : (κ → ℝ) → (κ → ℝ) × ℝ → ℝ,
    Continuous (Function.uncurry h) →
    (∀ x ∈ closedBall (0 : κ → ℝ) R, ∀ q ∈ pathBox κ,
      |h x q| ≤ (R + 1) * ∑ a, |A a (pathPoint x q)|) →
    ∫ x in closedBall (0 : κ → ℝ) R, (∫ q in pathBox κ, h x q) ^ 2 ≤
      C * ∑ a, ∫ z in closedBall (0 : κ → ℝ) (max R 1), A a z ^ 2 := by
  set B := closedBall (0 : κ → ℝ) R with hB
  set S := closedBall (0 : κ → ℝ) (max R 1) with hS
  set L : ℝ≥0∞ := 2 ^ Fintype.card κ * (volume (closedBall (0 : κ → ℝ) 1) + volume B) with hL
  have hLt : L ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.add_ne_top.mpr ?_)
    exact ⟨(isCompact_closedBall _ _).measure_lt_top.ne,
      (isCompact_closedBall _ _).measure_lt_top.ne⟩
  set c : ℝ := volume.real (pathBox κ) * (R + 1) ^ 2 * Fintype.card κ with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (mul_nonneg measureReal_nonneg (sq_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨c * L.toReal, mul_nonneg hc0 ENNReal.toReal_nonneg, fun A hA h hh hbd => ?_⟩
  set F : (κ → ℝ) → ℝ := fun z => ∑ a, A a z ^ 2 with hF
  have hFc : Continuous F := continuous_finsetSum _ fun a _ => (hA a).pow 2
  have hF0 (z : κ → ℝ) : 0 ≤ F z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpath : Continuous fun p : (κ → ℝ) × ((κ → ℝ) × ℝ) => F (pathPoint p.1 p.2) := by
    refine hFc.comp ?_
    unfold pathPoint
    fun_prop
  have hFx (x : κ → ℝ) : Continuous fun q => F (pathPoint x q) :=
    hpath.comp (continuous_const.prodMk continuous_id)
  have hK := isCompact_pathBox (κ := κ)
  -- the pointwise bound
  have hpt : ∀ x ∈ B, (∫ q in pathBox κ, h x q) ^ 2 ≤
      c * ∫ q in pathBox κ, F (pathPoint x q) := by
    intro x hx
    have hhx : Continuous (h x) := hh.comp (continuous_const.prodMk continuous_id)
    refine (sq_setIntegral_le hK hhx).trans ?_
    have h2 : ∫ q in pathBox κ, h x q ^ 2 ≤
        ∫ q in pathBox κ, ((R + 1) ^ 2 * Fintype.card κ) * F (pathPoint x q) := by
      refine setIntegral_mono_on ((hhx.pow 2).continuousOn.integrableOn_compact hK)
        ((continuous_const.mul (hFx x)).continuousOn.integrableOn_compact hK)
        hK.measurableSet fun q hq => ?_
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx q hq) 2
      rw [sq_abs, mul_pow] at h3
      refine h3.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun a => |A a (pathPoint x q)|)
      simpa only [sq_abs, Finset.card_univ] using h4
    rw [integral_const_mul] at h2
    refine (mul_le_mul_of_nonneg_left h2 measureReal_nonneg).trans_eq ?_
    rw [hc]
    ring
  have hI : Continuous fun x => ∫ q in pathBox κ, h x q :=
    continuous_parametric_integral_of_continuous hh hK
  have hIF : Continuous fun x => ∫ q in pathBox κ, F (pathPoint x q) :=
    continuous_parametric_integral_of_continuous hpath hK
  have h5 : ∫ x in B, (∫ q in pathBox κ, h x q) ^ 2 ≤
      c * ∫ x in B, ∫ q in pathBox κ, F (pathPoint x q) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      ((hI.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      ((continuous_const.mul hIF).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      isClosed_closedBall.measurableSet hpt
  -- pass to Lebesgue integrals
  have h6 : ∫ x in B, ∫ q in pathBox κ, F (pathPoint x q) ≤ L.toReal * ∫ z in S, F z := by
    have e1 : ENNReal.ofReal (∫ x in B, ∫ q in pathBox κ, F (pathPoint x q)) =
        ∫⁻ x in B, ∫⁻ q in pathBox κ, ENNReal.ofReal (F (pathPoint x q)) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (hIF.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (Eventually.of_forall fun x => integral_nonneg fun q => hF0 _)]
      refine lintegral_congr fun x => ?_
      exact ofReal_integral_eq_lintegral_ofReal ((hFx x).continuousOn.integrableOn_compact hK)
        (Eventually.of_forall fun q => hF0 _)
    have e2 : ENNReal.ofReal (∫ z in S, F z) = ∫⁻ z in S, ENNReal.ofReal (F z) :=
      ofReal_integral_eq_lintegral_ofReal
        (hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (Eventually.of_forall hF0)
    have h7 := lintegral_path_le (κ := κ) R (fun z => ENNReal.ofReal (F z))
      (ENNReal.measurable_ofReal.comp hFc.measurable)
    rw [← hB, ← hS, ← hL, ← e1, ← e2] at h7
    have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top hLt ENNReal.ofReal_ne_top) h7
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (integral_nonneg fun x => integral_nonneg fun q => hF0 _),
      ENNReal.toReal_ofReal (integral_nonneg hF0)] at h8
  have h9 : ∫ z in S, F z = ∑ a, ∫ z in S, A a z ^ 2 :=
    integral_finsetSum _ fun a _ =>
      ((hA a).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine h5.trans ?_
  rw [← h9, mul_assoc c L.toReal]
  exact mul_le_mul_of_nonneg_left h6 hc0

/-! ## The potential of a field -/

/-- The average over the unit ball of the line integrals of `v` ending at `x`. -/
@[expose] noncomputable def potential (v : κ → (κ → ℝ) → ℝ) (x : κ → ℝ) : ℝ :=
  (∫ q in pathBox κ, ∑ a, v a (pathPoint x q) * (x a - q.1 a)) /
    volume.real (closedBall (0 : κ → ℝ) 1)

omit [DecidableEq κ] in
private theorem smooth_integrand {v : κ → (κ → ℝ) → ℝ} (hv : ∀ a, ContDiff ℝ ∞ (v a)) :
    ContDiff ℝ ∞ (fun p : (κ → ℝ) × ((κ → ℝ) × ℝ) =>
      ∑ a, v a (pathPoint p.1 p.2) * (p.1 a - p.2.1 a)) := by
  have h1 : ContDiff ℝ ∞ (fun p : (κ → ℝ) × ((κ → ℝ) × ℝ) => pathPoint p.1 p.2) :=
    contDiff_snd.fst.add (contDiff_snd.snd.smul (contDiff_fst.sub contDiff_snd.fst))
  exact ContDiff.sum fun a _ => ((hv a).comp h1).mul
    (((contDiff_apply ℝ ℝ a).comp contDiff_fst).sub
      ((contDiff_apply ℝ ℝ a).comp contDiff_snd.fst))

omit [DecidableEq κ] in
theorem contDiff_potential {v : κ → (κ → ℝ) → ℝ} (hv : ∀ a, ContDiff ℝ ∞ (v a)) :
    ContDiff ℝ ∞ (potential v) :=
  (contDiff_setIntegral_param volume isCompact_pathBox (smooth_integrand hv)).div_const _

private theorem fderiv_eq_sum_coordDeriv (f : (κ → ℝ) → ℝ) (z w : κ → ℝ) :
    fderiv ℝ f z w = ∑ a, w a * Bg.coordDeriv a f z := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_smul, smul_eq_mul]
    rfl

/-- The part of the derivative of the potential which sees only the antisymmetric part. -/
@[expose] noncomputable def potentialError (v : κ → (κ → ℝ) → ℝ) (c : κ) (x : κ → ℝ) : ℝ :=
  ∫ q in pathBox κ, q.2 * ∑ a, (Bg.coordDeriv c (v a) (pathPoint x q) -
    Bg.coordDeriv a (v c) (pathPoint x q)) * (x a - q.1 a)

theorem coordDeriv_potential {v : κ → (κ → ℝ) → ℝ} (hv : ∀ a, ContDiff ℝ ∞ (v a)) (c : κ)
    (x : κ → ℝ) : Bg.coordDeriv c (potential v) x =
      v c x + potentialError v c x / volume.real (closedBall (0 : κ → ℝ) 1) := by
  set V : ℝ := volume.real (closedBall (0 : κ → ℝ) 1) with hV
  have hV0 : V ≠ 0 := by
    have h1 : 0 < volume (closedBall (0 : κ → ℝ) 1) := measure_closedBall_pos volume 0 one_pos
    exact (ENNReal.toReal_pos h1.ne' (isCompact_closedBall _ _).measure_lt_top.ne).ne'
  have hK := isCompact_pathBox (κ := κ)
  set G : (κ → ℝ) × ((κ → ℝ) × ℝ) → ℝ := fun p =>
    ∑ a, v a (pathPoint p.1 p.2) * (p.1 a - p.2.1 a) with hG
  have hGs : ContDiff ℝ 1 G := (smooth_integrand hv).of_le (by exact_mod_cast le_top)
  have hdv (a b : κ) : Continuous (Bg.coordDeriv a (v b)) :=
    (contDiff_coordDeriv (hv b) a).continuous
  have hp (x : κ → ℝ) : Continuous fun q : (κ → ℝ) × ℝ => pathPoint x q := by
    unfold pathPoint
    fun_prop
  have hxa (a : κ) : Continuous fun q : (κ → ℝ) × ℝ => x a - q.1 a :=
    continuous_const.sub ((continuous_apply a).comp continuous_fst)
  -- the derivative of the integrand
  have hdG (q : (κ → ℝ) × ℝ) : fderiv ℝ G (x, q) (Pi.single c 1, 0) =
      v c (pathPoint x q) +
        q.2 * ∑ a, Bg.coordDeriv c (v a) (pathPoint x q) * (x a - q.1 a) := by
    have h1 : fderiv ℝ G (x, q) (Pi.single c 1, 0) =
        fderiv ℝ (fun x => G (x, q)) x (Pi.single c 1) := by
      have h0 : HasFDerivAt (fun e : κ → ℝ => (e, q))
          (ContinuousLinearMap.inl ℝ (κ → ℝ) ((κ → ℝ) × ℝ)) x := hasFDerivAt_prodMk_left x q
      have h2 : HasFDerivAt (fun x => G (x, q)) ((fderiv ℝ G (x, q)).comp
          (ContinuousLinearMap.inl ℝ (κ → ℝ) ((κ → ℝ) × ℝ))) x :=
        HasFDerivAt.comp (g := G) x ((hGs.differentiable one_ne_zero) (x, q)).hasFDerivAt h0
      rw [h2.fderiv]
      rfl
    have hpd : HasFDerivAt (fun x => pathPoint x q) (q.2 • ContinuousLinearMap.id ℝ (κ → ℝ)) x :=
      (((hasFDerivAt_id x).sub_const q.1).const_smul q.2).const_add q.1
    have h3 (a : κ) : HasFDerivAt (fun x => v a (pathPoint x q) * (x a - q.1 a))
        (v a (pathPoint x q) • ContinuousLinearMap.proj a +
          (x a - q.1 a) • (fderiv ℝ (v a) (pathPoint x q)).comp
            (q.2 • ContinuousLinearMap.id ℝ (κ → ℝ))) x :=
      (((hv a).differentiable (by simp) _).hasFDerivAt.comp x hpd).mul
        ((hasFDerivAt_apply a x).sub_const (q.1 a))
    have h4 : HasFDerivAt (fun x => G (x, q))
        (∑ a, (v a (pathPoint x q) • ContinuousLinearMap.proj a +
          (x a - q.1 a) • (fderiv ℝ (v a) (pathPoint x q)).comp
            (q.2 • ContinuousLinearMap.id ℝ (κ → ℝ)))) x :=
      HasFDerivAt.fun_sum fun a _ => h3 a
    rw [h1, h4.fderiv]
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single c]
      · rw [Pi.single_eq_same, mul_one]
      · intro a _ ha
        rw [Pi.single_eq_of_ne ha, mul_zero]
      · exact fun h => absurd (Finset.mem_univ c) h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show fderiv ℝ (v a) (pathPoint x q) (Pi.single c 1) =
        Bg.coordDeriv c (v a) (pathPoint x q) from rfl]
      ring
  -- the fundamental theorem of calculus along one path
  set H : (κ → ℝ) × ℝ → ℝ := fun q => v c (pathPoint x q) +
    q.2 * ∑ a, Bg.coordDeriv a (v c) (pathPoint x q) * (x a - q.1 a) with hH
  have hHc : Continuous H :=
    ((hv c).continuous.comp (hp x)).add (continuous_snd.mul
      (continuous_finsetSum _ fun a _ => ((hdv a c).comp (hp x)).mul (hxa a)))
  have hftc (y : κ → ℝ) : ∫ t in Icc (0 : ℝ) 1, H (y, t) = v c x := by
    have hd (t : ℝ) : HasDerivAt (fun t => t * v c (y + t • (x - y))) (H (y, t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
      have h2 := (((hv c).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1)
      have h3 := (hasDerivAt_id t).mul h2
      refine h3.congr_deriv ?_
      simp only [hH, pathPoint, id_eq, one_mul, Function.comp_apply]
      rw [fderiv_eq_sum_coordDeriv]
      congr 2
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.sub_apply, mul_comm]
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hd t)
      ((hHc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h4]
    simp
  have hHK : ∫ q in pathBox κ, H q = V * v c x := by
    have h1 : ∫ q in pathBox κ, H q =
        ∫ y in closedBall (0 : κ → ℝ) 1, ∫ t in Icc (0 : ℝ) 1, H (y, t) :=
      setIntegral_prod H (hHc.continuousOn.integrableOn_compact hK)
    rw [h1]
    simp only [hftc]
    rw [setIntegral_const, smul_eq_mul]
  -- assemble
  have hE : potentialError v c x = (∫ q in pathBox κ, fderiv ℝ G (x, q) (Pi.single c 1, 0)) -
      ∫ q in pathBox κ, H q := by
    have i1 : IntegrableOn (fun q => fderiv ℝ G (x, q) (Pi.single c 1, 0)) (pathBox κ) := by
      refine Continuous.continuousOn ?_ |>.integrableOn_compact hK
      exact ((hGs.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    rw [← integral_sub i1 (hHc.continuousOn.integrableOn_compact hK)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hdG, hH, sub_mul, Finset.sum_sub_distrib]
    ring
  have h5 : Bg.coordDeriv c (potential v) x =
      (∫ q in pathBox κ, fderiv ℝ G (x, q) (Pi.single c 1, 0)) / V := by
    have h6 := hasFDerivAt_setIntegral_param volume hK hGs x
    have h7 : HasFDerivAt (potential v) (V⁻¹ • ∫ q in pathBox κ,
        (fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inl ℝ (κ → ℝ) ((κ → ℝ) × ℝ))) x := by
      have h8 := h6.const_mul V⁻¹
      refine h8.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      change potential v y = V⁻¹ * ∫ q in pathBox κ, G (y, q)
      rw [inv_mul_eq_div]
      rfl
    unfold Bg.coordDeriv
    rw [h7.fderiv, smul_apply, smul_eq_mul, inv_mul_eq_div,
      ← (hasFDerivAt_setIntegral_param volume hK hGs x).fderiv,
      fderiv_setIntegral_param volume hK hGs]
  rw [h5, hE, hHK]
  field_simp
  ring

omit [DecidableEq κ] in
theorem potential_sub {v w : κ → (κ → ℝ) → ℝ} (hv : ∀ a, Continuous (v a))
    (hw : ∀ a, Continuous (w a)) (x : κ → ℝ) :
    potential v x - potential w x = potential (fun a z => v a z - w a z) x := by
  have hp : Continuous fun q : (κ → ℝ) × ℝ => pathPoint x q := by
    unfold pathPoint
    fun_prop
  have hi (u : κ → (κ → ℝ) → ℝ) (hu : ∀ a, Continuous (u a)) :
      IntegrableOn (fun q => ∑ a, u a (pathPoint x q) * (x a - q.1 a)) (pathBox κ) := by
    refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_pathBox
    exact continuous_finsetSum _ fun a _ => ((hu a).comp hp).mul
      (continuous_const.sub ((continuous_apply a).comp continuous_fst))
  unfold potential
  rw [div_sub_div_same, ← integral_sub (hi v hv) (hi w hw)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq κ] in
private theorem abs_path_le {R : ℝ} {x : κ → ℝ} {q : (κ → ℝ) × ℝ}
    (hx : x ∈ closedBall (0 : κ → ℝ) R) (hq : q ∈ pathBox κ) (u : κ → ℝ) :
    |∑ a, u a * (x a - q.1 a)| ≤ (R + 1) * ∑ a, |u a| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |x a| ≤ R := (norm_le_pi_norm x a).trans (mem_closedBall_zero_iff.mp hx)
  have h2 : |q.1 a| ≤ 1 := (norm_le_pi_norm q.1 a).trans (mem_closedBall_zero_iff.mp hq.1)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The `L²` bounds on balls for the potential and for its error term. -/
theorem potential_L2 (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ v : κ → (κ → ℝ) → ℝ, (∀ a, Continuous (v a)) →
      ∫ x in closedBall (0 : κ → ℝ) R, potential v x ^ 2 ≤
        C * ∑ a, ∫ z in closedBall (0 : κ → ℝ) (max R 1), v a z ^ 2) ∧
    ∀ v : κ → (κ → ℝ) → ℝ, (∀ a, ContDiff ℝ ∞ (v a)) → ∀ c,
      ∫ x in closedBall (0 : κ → ℝ) R,
          (potentialError v c x / volume.real (closedBall (0 : κ → ℝ) 1)) ^ 2 ≤
        C * ∑ a, ∫ z in closedBall (0 : κ → ℝ) (max R 1),
          (Bg.coordDeriv c (v a) z - Bg.coordDeriv a (v c) z) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := setIntegral_sq_path_le (κ := κ) R
  set V : ℝ := volume.real (closedBall (0 : κ → ℝ) 1) with hV
  have hp : Continuous fun p : (κ → ℝ) × ((κ → ℝ) × ℝ) => pathPoint p.1 p.2 := by
    unfold pathPoint
    fun_prop
  have hxa (a : κ) : Continuous fun p : (κ → ℝ) × ((κ → ℝ) × ℝ) => p.1 a - p.2.1 a :=
    ((continuous_apply a).comp continuous_fst).sub
      ((continuous_apply a).comp continuous_snd.fst)
  have hdiv (f : (κ → ℝ) → ℝ) : ∫ x in closedBall (0 : κ → ℝ) R, (f x / V) ^ 2 =
      (∫ x in closedBall (0 : κ → ℝ) R, f x ^ 2) / V ^ 2 := by
    simp only [div_pow]
    rw [integral_div]
  refine ⟨C / V ^ 2, div_nonneg hC0 (sq_nonneg _), fun v hv => ?_, fun v hv c => ?_⟩
  · have h1 := hC v hv (fun x q => ∑ a, v a (pathPoint x q) * (x a - q.1 a))
      (continuous_finsetSum _ fun a _ => ((hv a).comp hp).mul (hxa a))
      (fun x hx q hq => abs_path_le hx hq _)
    have he : (fun x => potential v x ^ 2) = fun x =>
        ((∫ q in pathBox κ, ∑ a, v a (pathPoint x q) * (x a - q.1 a)) / V) ^ 2 := rfl
    rw [he, hdiv, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  · have hdv (a b : κ) : Continuous (Bg.coordDeriv a (v b)) :=
      (contDiff_coordDeriv (hv b) a).continuous
    have h1 := hC (fun a z => Bg.coordDeriv c (v a) z - Bg.coordDeriv a (v c) z)
      (fun a => (hdv c a).sub (hdv a c))
      (fun x q => q.2 * ∑ a, (Bg.coordDeriv c (v a) (pathPoint x q) -
        Bg.coordDeriv a (v c) (pathPoint x q)) * (x a - q.1 a))
      (continuous_snd.snd.mul (continuous_finsetSum _ fun a _ =>
        (((hdv c a).comp hp).sub ((hdv a c).comp hp)).mul (hxa a)))
      (fun x hx q hq => by
        rw [abs_mul]
        have ht : |q.2| ≤ 1 := by
          rw [abs_of_nonneg hq.2.1]
          exact hq.2.2
        refine (mul_le_mul ht (abs_path_le hx hq _) (abs_nonneg _) zero_le_one).trans_eq ?_
        rw [one_mul])
    rw [hdiv, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)

end SigmaModel.GradCompactLift
