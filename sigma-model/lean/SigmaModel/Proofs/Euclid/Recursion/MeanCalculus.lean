module

public import SigmaModel.Proofs.Euclid.Recursion.Calculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating a finite-time mean from local moment bounds
P2:L2625–2635. Uniform integrable second partials give an integrated
quadratic Taylor remainder by Fubini; no pointwise supremum is needed.
-/

public section

open MeasureTheory Finset Filter
open scoped Topology

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem coordinate_expansion (L : (κ → ℝ) →L[ℝ] ℝ) (v : κ → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have he : v = ∑ i, v i • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply, sum_ite_eq]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem line_derivative {U : Set (κ → ℝ)} (hU : IsOpen U)
    {f : (κ → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (x v : κ → ℝ) (s : ℝ) (hs : x + s • v ∈ U) :
    HasDerivAt (fun r : ℝ => f (x + r • v))
      (∑ i, v i * Bg.coordDeriv i f (x + s • v)) s := by
  have hd := (hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have hline := ((hasDerivAt_id s).smul_const v).const_add x
  have h := hd.hasFDerivAt.comp_hasDerivAt s hline
  simpa only [one_smul, coordinate_expansion (fderiv ℝ f (x + s • v)) v,
    Bg.coordDeriv, Function.comp_def, id_eq] using h

private theorem line_remainder (U : Set (κ → ℝ)) (hU : IsOpen U)
    {f : (κ → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (x v : κ → ℝ) (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • v ∈ U) :
    f (x+v) - f x - ∑ i, v i * Bg.coordDeriv i f x =
      ∫ s in 0..1, (1-s) * ∑ i, ∑ j, (v i * v j) *
        euclidParamPartial f [j,i] (x+s • v) := by
  let g (s : ℝ) := f (x+s • v)
  let g' (s : ℝ) := ∑ i, v i * Bg.coordDeriv i f (x+s • v)
  let g'' (s : ℝ) := ∑ i, ∑ j, (v i * v j) * euclidParamPartial f [j,i] (x+s • v)
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (g' s) s :=
    line_derivative hU hf x v s (hseg s hs)
  have hd' (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g' (g'' s) s := by
    apply HasDerivAt.fun_sum
    intro i _
    have hi : ContDiffOn ℝ (⊤ : ℕ∞) (Bg.coordDeriv i f) U :=
      partial_smooth hU hf [i]
    have h := (line_derivative hU hi x v s (hseg s hs)).const_mul (v i)
    simpa only [euclidParamPartial, mul_sum, mul_assoc] using h
  have hFTC (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => g s + (1-s) * g' s) ((1-s) * g'' s) s := by
    have hh := (hd s hs).add (((hasDerivAt_const s (1 : ℝ)).sub
      (hasDerivAt_id s)).mul (hd' s hs))
    change HasDerivAt (fun t => g t + (1-t) * g' t) _ s at hh
    convert hh using 1
    simp only [Pi.sub_apply, id_eq]
    ring
  have hcont : ContinuousOn g'' (Set.Icc 0 1) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact continuousOn_const.mul ((partial_smooth hU hf [j,i]).continuousOn.comp
      (by fun_prop) hseg)
  have hi : IntervalIntegrable (fun s => (1-s) * g'' s) volume 0 1 :=
    (continuousOn_const.sub continuousOn_id).mul hcont |>.intervalIntegrable_of_Icc
      (by norm_num)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s hs => hFTC s (by simpa [Set.uIcc_of_le zero_le_one] using hs)) hi
  simp only [g,g',g'', one_smul,zero_smul,add_zero,sub_self,zero_mul,
    sub_zero,one_mul] at h
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The pointwise Taylor remainder can be integrated using only a uniform
L¹ bound for each second coordinate derivative on the segment. -/
private theorem mean_remainder {U : Set (κ → ℝ)} (hU : IsOpen U)
    (F : (κ → ℝ) → Ω → ℝ) (hs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (F · z) U)
    (hm : ∀ y ∈ U, Measurable (F y))
    (hfi : ∀ y ∈ U, Integrable (F y) μ)
    (hdi : ∀ y ∈ U, ∀ i, Integrable (fun z => Bg.coordDeriv i (F · z) y) μ)
    (C : κ → κ → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (hsecond : ∀ y ∈ U, ∀ i j,
      Integrable (fun z => euclidParamPartial (F · z) [j,i] y) μ ∧
      (∫ z, |euclidParamPartial (F · z) [j,i] y| ∂μ) ≤ C i j)
    (x v : κ → ℝ) (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x+s • v ∈ U) :
    |(∫ z, F (x+v) z ∂μ) - (∫ z, F x z ∂μ) -
      ∑ i, v i * (∫ z, Bg.coordDeriv i (F · z) x ∂μ)| ≤
      ‖v‖ ^ 2 * ∑ i, ∑ j, C i j := by
  let clamp (s : ℝ) := max 0 (min 1 s)
  have hc (s : ℝ) : clamp s ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hce (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp s = s := by
    simp [clamp,min_eq_right hs.2,max_eq_right hs.1]
  let H (s : ℝ) (z : Ω) := (1-s) * ∑ i, ∑ j, (v i * v j) *
    euclidParamPartial (F · z) [j,i] (x+clamp s • v)
  let ρ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let B := ‖v‖ ^ 2 * ∑ i, ∑ j, C i j
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg
    fun j _ => hC i j)
  have hHm : Measurable (Function.uncurry H) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      apply Continuous.mul (by fun_prop)
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      apply Continuous.mul continuous_const
      exact (partial_smooth hU (hs z) [j,i]).continuousOn.comp_continuous
        (by dsimp [clamp]; fun_prop) (fun s => hseg _ (hc s))
    · intro s
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i _
      apply Finset.measurable_sum
      intro j _
      exact (partial_measurable hU F hm hs [j,i] _ (hseg _ (hc s))).const_mul _
  have hHi (s : ℝ) : Integrable (H s) μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (hsecond _ (hseg _ (hc s)) i j).1.const_mul _
  have hb (s : ℝ) (ht : s ∈ Set.Ioc (0 : ℝ) 1) : (∫ z, ‖H s z‖ ∂μ) ≤ B := by
    have hpoint (z : Ω) : ‖H s z‖ ≤
        ∑ i, ∑ j, ‖v‖ ^ 2 * |euclidParamPartial (F · z) [j,i] (x+clamp s • v)| := by
      have hfac : |1-s| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
      unfold H
      rw [norm_mul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_le_pi_norm v i)
        (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    refine (integral_mono (hHi s).norm (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => ((hsecond _ (hseg _ (hc s)) i j).1.abs).const_mul _)
      hpoint).trans ?_
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      ((hsecond _ (hseg _ (hc s)) i j).1.abs).const_mul _)]
    simp_rw [integral_finsetSum _ (fun j _ =>
      ((hsecond _ (hseg _ (hc s)) _ j).1.abs).const_mul _), integral_const_mul, B, mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hsecond _ (hseg _ (hc s)) i j).2 (sq_nonneg _)
  have hInt : Integrable (Function.uncurry H) (ρ.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hHi, (integrable_const B).mono'
      hHm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ‖∫ z, ‖H s z‖ ∂μ‖ ≤ B
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb s hs
  have h0 : x ∈ U := by simpa using hseg 0 (by simp)
  have h1 : x+v ∈ U := by simpa using hseg 1 (by simp)
  have hEq (z : Ω) : F (x+v) z - F x z -
      ∑ i, v i * Bg.coordDeriv i (F · z) x = ∫ s, H s z ∂ρ := by
    rw [line_remainder U hU (hs z) x v hseg, intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [H,hce s ⟨hs.1.le,hs.2⟩]
  have hiSum : Integrable (fun z => ∑ i, v i * Bg.coordDeriv i (F · z) x) μ :=
    integrable_finsetSum _ fun i _ => (hdi x h0 i).const_mul _
  rw [← show (∫ z, ∑ i, v i * Bg.coordDeriv i (F · z) x ∂μ) =
      ∑ i, v i * (∫ z, Bg.coordDeriv i (F · z) x ∂μ) by
        rw [integral_finsetSum _ (fun i _ => (hdi x h0 i).const_mul _)]
        simp_rw [integral_const_mul],
    ← integral_sub (hfi _ h1) (hfi _ h0)]
  have hiDiff : Integrable (fun z => F (x+v) z - F x z) μ := (hfi _ h1).sub (hfi _ h0)
  rw [← integral_sub hiDiff hiSum]
  simp_rw [hEq]
  change |∫ z, ∫ s, Function.uncurry H (s,z) ∂ρ ∂μ| ≤ B
  rw [← integral_prod_symm _ hInt, integral_prod _ hInt]
  refine abs_integral_le_integral_abs.trans ?_
  have hin := hInt.norm.integral_prod_left
  refine (integral_mono_ae hInt.integral_prod_left.abs hin
    (Filter.Eventually.of_forall fun _ => abs_integral_le_integral_abs)).trans ?_
  have hbound := integral_mono_ae hin (integrable_const B)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb s hs)
  simpa [ρ, B, Real.volume_Ioc] using hbound

private theorem mean_fderiv {U : Set (κ → ℝ)} (hU : IsOpen U)
    (F : (κ → ℝ) → Ω → ℝ) (hs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (F · z) U)
    (hm : ∀ y ∈ U, Measurable (F y))
    (hfi : ∀ y ∈ U, Integrable (F y) μ)
    (hdi : ∀ y ∈ U, ∀ i, Integrable (fun z => Bg.coordDeriv i (F · z) y) μ)
    (C : κ → κ → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (hsecond : ∀ y ∈ U, ∀ i j,
      Integrable (fun z => euclidParamPartial (F · z) [j,i] y) μ ∧
      (∫ z, |euclidParamPartial (F · z) [j,i] y| ∂μ) ≤ C i j)
    (x : κ → ℝ) (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ z, F y z ∂μ)
      (∑ i, (∫ z, Bg.coordDeriv i (F · z) x ∂μ) •
        (ContinuousLinearMap.proj (R := ℝ) i : (κ → ℝ) →L[ℝ] ℝ)) x := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.2
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let K := ∑ i, ∑ j, C i j
  have hK : 0 ≤ K := sum_nonneg fun i _ => sum_nonneg fun j _ => hC i j
  let r := min δ (ε / (1+K))
  have hr : 0 < r := lt_min hδ (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : κ → ℝ) hr] with v hv
  have hvn : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hvδ : ‖v‖ < δ := hvn.trans_le (min_le_left _ _)
  have hseg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : x+s • v ∈ U := by
    apply hδU
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hvδ
  have hR := mean_remainder hU F hs hm hfi hdi C hC hsecond x v hseg
  simp only [_root_.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs] at *
  simp_rw [mul_comm (∫ z, Bg.coordDeriv _ (F · z) x ∂μ)] at *
  refine hR.trans ?_
  have hvε := hvn.trans_le (min_le_right δ (ε/(1+K)))
  have hk := (lt_div_iff₀ (by linarith : 0 < 1+K)).mp hvε
  have hvK : ‖v‖ * K ≤ ε := by nlinarith [norm_nonneg v]
  calc
    ‖v‖ ^ 2 * ∑ i, ∑ j, C i j = (‖v‖ * K) * ‖v‖ := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hvK (norm_nonneg _)

private theorem partial_append (F : (κ → ℝ) → ℝ) (J J' : List κ) :
    euclidParamPartial F (J ++ J') = euclidParamPartial (euclidParamPartial F J') J := by
  induction J with
  | nil => rfl
  | cons k J ih => simp only [List.cons_append, euclidParamPartial, ih]

/-- All ordered coordinate derivatives commute with integration if every
local coordinate derivative has a uniform integrable absolute moment. -/
theorem partial_integral {U : Set (κ → ℝ)} (hU : IsOpen U)
    (F : (κ → ℝ) → Ω → ℝ)
    (hs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (F · z) U)
    (hm : ∀ y ∈ U, Measurable (F y))
    (hMom : ∀ J : List κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U,
      Integrable (fun z => euclidParamPartial (F · z) J y) μ ∧
      (∫ z, |euclidParamPartial (F · z) J y| ∂μ) ≤ C)
    (J : List κ) (x : κ → ℝ) (hx : x ∈ U) :
    euclidParamPartial (fun y => ∫ z, F y z ∂μ) J x =
      ∫ z, euclidParamPartial (F · z) J x ∂μ := by
  induction J generalizing x with
  | nil => rfl
  | cons i J ih =>
    let G (y : κ → ℝ) (z : Ω) := euclidParamPartial (F · z) J y
    have he : euclidParamPartial (fun y => ∫ z, F y z ∂μ) J =ᶠ[𝓝 x]
        (fun y => ∫ z, G y z ∂μ) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    have hGs (z : Ω) := partial_smooth hU (hs z) J
    have hGm (y : κ → ℝ) (hy : y ∈ U) := partial_measurable hU F hm hs J y hy
    choose C hC hBound using hMom
    have hMomG (J' : List κ) (y : κ → ℝ) (hy : y ∈ U) :
        Integrable (fun z => euclidParamPartial (G · z) J' y) μ ∧
        (∫ z, |euclidParamPartial (G · z) J' y| ∂μ) ≤ C (J' ++ J) := by
      simpa only [partial_append] using hBound (J' ++ J) y hy
    have hd := mean_fderiv hU G hGs hGm
      (fun y hy => (hMomG [] y hy).1)
      (fun y hy j => (hMomG [j] y hy).1)
      (fun i j => C ([j,i] ++ J)) (fun i j => hC _) (fun y hy i j => hMomG [j,i] y hy) x hx
    change fderiv ℝ (euclidParamPartial (fun y => ∫ z, F y z ∂μ) J) x (Pi.single i 1) = _
    rw [he.fderiv_eq, hd.fderiv]
    simp only [_root_.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, ite_true]
    rfl

end

end SigmaModel.EuclidRecursion


