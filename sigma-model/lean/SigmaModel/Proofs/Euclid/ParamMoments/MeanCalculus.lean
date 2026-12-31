module

public import SigmaModel.Proofs.Euclid.ParamMoments.ParameterJets
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiation under uniform integral moment bounds

P2:L2635. Integrate the fundamental theorem along parameter segments.
Used for EuclidParamMeanLimit.
-/

public section

open MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace SigmaModel.ParamMoments

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A slice derivative is its coordinate expression along a parameter line. -/
theorem hasDerivAt_line {f : (κ → ℝ) → ℝ} {x v : κ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (x + s • v)) :
    HasDerivAt (fun r : ℝ => f (x + r • v))
      (∑ k, v k * Bg.coordDeriv k f (x+s • v)) s := by
  have hline : HasDerivAt (fun r : ℝ => x + r • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hd := hf.hasFDerivAt.comp_hasDerivAt s hline
  convert hd using 1
  · rfl
  · unfold Bg.coordDeriv
    let L := fderiv ℝ f (x+s • v)
    change (∑ k, v k * L (Pi.single k 1)) = L v
    have heq : (∑ k, v k • Pi.single k (1 : ℝ)) = v := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = L (∑ k, v k • Pi.single k 1) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = L v := congrArg L heq

/-- Uniform L1 bounds on the derivatives give an integrable joint
space/segment function and the exact fundamental theorem for the mean. -/
theorem integral_line_identity {U K : Set (κ → ℝ)} {F : (κ → ℝ) → Ω → ℝ}
    (hU : IsOpen U) (hK : Convex ℝ K) (hKU : K ⊆ U)
    (hF : ∀ ω, ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun θ => F θ ω) U)
    (hm : ∀ θ ∈ K, ∀ k, Measurable (fun ω => Bg.coordDeriv k (fun t => F t ω) θ))
    (hi : ∀ θ ∈ K, Integrable (F θ) μ)
    (hb : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ K,
      Integrable (fun ω => Bg.coordDeriv k (fun t => F t ω) θ) μ ∧
        (∫ ω, ‖Bg.coordDeriv k (fun t => F t ω) θ‖ ∂μ) ≤ C)
    (x y : κ → ℝ) (hx : x ∈ K) (hy : y ∈ K) :
    let I := fun θ => ∫ ω, F θ ω ∂μ
    let D := fun (k : κ) θ => ∫ ω, Bg.coordDeriv k (fun t => F t ω) θ ∂μ
    I y - I x = ∫ s in (0:ℝ)..1, ∑ k, (y-x) k * D k (x+s • (y-x)) := by
  classical
  let v := y-x
  let z : ℝ → κ → ℝ := fun s => x + s • v
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl s : cl s ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : cl s = s := by
    dsimp [cl]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hz {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : z s ∈ K := hK.add_smul_sub_mem hx hy hs
  have hzcont : Continuous z := by fun_prop
  let G (k : κ) : ℝ × Ω → ℝ :=
    fun q => Bg.coordDeriv k (fun t => F t q.2) (z (cl q.1))
  have hGm k : Measurable (G k) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun s ω =>
      Bg.coordDeriv k (fun t => F t ω) (z (cl s))) ?_ ?_
    · intro ω
      exact (coordDeriv_contDiffOn hU (hF ω) k).continuousOn.comp_continuous
        (hzcont.comp (by fun_prop)) (fun s => hKU (hz (hcl s)))
    · intro s
      exact hm _ (hz (hcl s)) k
  let η := volume.restrict (Ioc (0:ℝ) 1)
  have hGi k : Integrable (G k) (η.prod μ) := by
    obtain ⟨C,hC,hbC⟩ := hb k
    apply (integrable_prod_iff (hGm k).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun s => (hbC _ (hz (hcl s))).1, ?_⟩
    apply (integrable_const C).mono
    · exact ((hGm k).norm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    · filter_upwards [] with s
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg hC]
      exact (hbC _ (hz (hcl s))).2
  let H : ℝ × Ω → ℝ := fun q => ∑ k, v k * G k q
  have hHi : Integrable H (η.prod μ) := integrable_finsetSum _ fun k _ =>
    (hGi k).const_mul (v k)
  have hFTC (ω : Ω) : ∫ s, H (s,ω) ∂η = F y ω - F x ω := by
    let D : ℝ → ℝ := fun s => ∑ k, v k * Bg.coordDeriv k (fun t => F t ω) (z s)
    have hDc : ContinuousOn D (uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      apply continuousOn_finsetSum _ fun k _ =>
        continuousOn_const.mul ((coordDeriv_contDiffOn hU (hF ω) k).continuousOn.comp
          hzcont.continuousOn (fun s hs => hKU (hz hs)))
    have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun s => F (z s) ω) (D s) s :=
      hasDerivAt_line (((hF ω).contDiffAt (hU.mem_nhds
        (hKU (hz (by simpa [Set.uIcc_of_le zero_le_one] using hs))))).differentiableAt (by simp))
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hDc.intervalIntegrable
    rw [intervalIntegral.integral_of_le zero_le_one] at heq
    have heq' : (∫ s, H (s,ω) ∂η) = ∫ s in Ioc (0:ℝ) 1, D s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      simp only [H, G, D, hcl_eq ⟨hs.1.le, hs.2⟩]
    rw [heq', heq]
    simp [z, v]
  change (∫ ω, F y ω ∂μ) - (∫ ω, F x ω ∂μ) = _
  rw [← integral_sub (hi y hy) (hi x hx)]
  calc
    _ = ∫ ω, ∫ s, H (s,ω) ∂η ∂μ := integral_congr_ae (.of_forall fun ω => (hFTC ω).symm)
    _ = ∫ s : ℝ, ∫ ω, H (s,ω) ∂μ ∂η :=
      (integral_prod_symm H hHi).symm.trans (integral_prod H hHi)
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      dsimp [H]
      rw [integral_finsetSum _ (fun k _ => ((hb k).choose_spec.2 _ (hz (hcl s))).1.const_mul _)]
      simp only [integral_const_mul, hcl_eq ⟨hs.1.le, hs.2⟩, z, v, Pi.sub_apply]

/-- Smooth slices with local common L1 bounds on their coordinate derivatives. -/
structure IntegralFamily (μ : Measure Ω) (U : Set (κ → ℝ)) (F : (κ → ℝ) → Ω → ℝ) : Prop where
  openSet : IsOpen U
  smooth : ∀ ω, ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun θ => F θ ω) U
  measurable : ∀ θ ∈ U, Measurable (F θ)
  localBound : ∀ θ ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball θ r ⊆ U ∧
    ∀ J : List κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Metric.ball θ r,
      Integrable (fun ω => euclidParamPartial (fun u => F u ω) J t) μ ∧
      (∫ ω, ‖euclidParamPartial (fun u => F u ω) J t‖ ∂μ) ≤ C

@[expose] def meanJet (μ : Measure Ω) (F : (κ → ℝ) → Ω → ℝ)
    (J : List κ) (θ : κ → ℝ) : ℝ :=
  ∫ ω, euclidParamPartial (fun t => F t ω) J θ ∂μ

variable {U : Set (κ → ℝ)} {F : (κ → ℝ) → Ω → ℝ}

private theorem meanJet_line (h : IntegralFamily μ U F)
    {K : Set (κ → ℝ)} (hK : Convex ℝ K) (hKU : K ⊆ U)
    (hB : ∀ J : List κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K,
      Integrable (fun ω => euclidParamPartial (fun u => F u ω) J t) μ ∧
      (∫ ω, ‖euclidParamPartial (fun u => F u ω) J t‖ ∂μ) ≤ C)
    (J : List κ) {x y : κ → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    meanJet μ F J y - meanJet μ F J x =
      ∫ s in (0:ℝ)..1, ∑ k, (y-x) k * meanJet μ F (k::J) (x+s • (y-x)) :=
  integral_line_identity h.openSet hK hKU
    (fun ω => paramPartial_contDiffOn h.openSet (h.smooth ω) J)
    (fun t ht k => paramPartial_measurable h.openSet h.measurable h.smooth (k::J) t (hKU ht))
    (fun t ht => ((hB J).choose_spec.2 t ht).1) (fun k => hB (k::J)) x y hx hy

private theorem meanJet_lipschitz (h : IntegralFamily μ U F)
    {K : Set (κ → ℝ)} (hK : Convex ℝ K) (hKU : K ⊆ U)
    (hB : ∀ J : List κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K,
      Integrable (fun ω => euclidParamPartial (fun u => F u ω) J t) μ ∧
      (∫ ω, ‖euclidParamPartial (fun u => F u ω) J t‖ ∂μ) ≤ C)
    (J : List κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖meanJet μ F J y - meanJet μ F J x‖ ≤ C * ‖y-x‖ := by
  choose C hC hCb using fun k : κ => hB (k::J)
  refine ⟨∑ k, C k, sum_nonneg fun k _ => hC k, fun x hx y hy => ?_⟩
  rw [meanJet_line h hK hKU hB J hx hy]
  have hnorm (s : ℝ) (hs : s ∈ uIoc (0:ℝ) 1) :
      ‖∑ k, (y-x) k * meanJet μ F (k::J) (x+s • (y-x))‖ ≤
        (∑ k, C k) * ‖y-x‖ := by
    have ht := hK.add_smul_sub_mem hx hy
      (show s ∈ Icc (0:ℝ) 1 by simpa [Set.uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs)
    rw [sum_mul]
    apply (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul
      ((norm_integral_le_integral_norm _).trans (hCb k _ ht).2)
      (norm_le_pi_norm _ k) (norm_nonneg _) (hC k)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm

theorem meanJet_continuousOn (h : IntegralFamily μ U F) (J : List κ) :
    ContinuousOn (meanJet μ F J) U := by
  intro x hx
  obtain ⟨r,hr,hrU,hB⟩ := h.localBound x hx
  obtain ⟨C,hC,hLip⟩ := meanJet_lipschitz h (convex_ball x r) hrU hB J
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (C+1)), lt_min hr (div_pos hε (by linarith)), fun y hy => ?_⟩
  have hyK : y ∈ Metric.ball x r := lt_of_lt_of_le hy (min_le_left _ _)
  have hclose : dist y x < ε / (C+1) := hy.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hclose ⊢
  have h1 := hLip x (Metric.mem_ball_self hr) y hyK
  have h2 : ‖y-x‖ * (C+1) < ε := (lt_div_iff₀ (by linarith)).mp hclose
  nlinarith [norm_nonneg (y-x)]

theorem meanJet_hasFDerivAt (h : IntegralFamily μ U F) (J : List κ)
    (x : κ → ℝ) (hx : x ∈ U) :
    HasFDerivAt (meanJet μ F J)
      (∑ k, meanJet μ F (k::J) x • (ContinuousLinearMap.proj (R := ℝ) k : (κ → ℝ) →L[ℝ] ℝ)) x := by
  obtain ⟨r,hr,hrU,hB⟩ := h.localBound x hx
  choose C hC hLip using fun k : κ => meanJet_lipschitz h (convex_ball x r) hrU hB (k::J)
  let M := ∑ k, C k
  have hM : 0 ≤ M := sum_nonneg fun k _ => hC k
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x hr,
    Metric.ball_mem_nhds x (div_pos hε (show 0 < M+1 from by linarith))] with y hy hy'
  let v := y-x
  let z : ℝ → κ → ℝ := fun s => x+s • v
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      z s ∈ Metric.ball x r := (convex_ball x r).add_smul_sub_mem (Metric.mem_ball_self hr) hy hs
  have hzcont : Continuous z := by fun_prop
  let D : ℝ → ℝ := fun s => ∑ k, v k * meanJet μ F (k::J) (z s)
  let A : ℝ := ∑ k, v k * meanJet μ F (k::J) x
  have hD : ContinuousOn D (uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      ((meanJet_continuousOn h (k::J)).comp hzcont.continuousOn (fun s hs => hrU (hz s hs)))
  rw [meanJet_line h (convex_ball x r) hrU hB J (Metric.mem_ball_self hr) hy]
  rw [_root_.sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have heq : (∑ k, meanJet μ F (k::J) x * (y-x) k) = A := by
    dsimp [A,v]
    apply sum_congr rfl
    intro k _
    ring
  rw [heq]
  change ‖(∫ s in (0:ℝ)..1, D s) - A‖ ≤ ε * ‖v‖
  have hA : (∫ _ in (0:ℝ)..1, A) = A := by simp
  rw [← hA, ← intervalIntegral.integral_sub hD.intervalIntegrable (intervalIntegrable_const)]
  have hn (s : ℝ) (hs : s ∈ uIoc (0:ℝ) 1) :
      ‖D s - A‖ ≤ M * ‖v‖ ^ 2 := by
    have hs' : s ∈ Icc (0:ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs
    have hd : ‖z s - x‖ ≤ ‖v‖ := by
      dsimp [z]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs'.2
    dsimp [D,A,M]
    rw [← sum_sub_distrib, sum_mul]
    refine (norm_sum_le (s := univ) (f := fun k =>
      v k * meanJet μ F (k::J) (z s) - v k * meanJet μ F (k::J) x)).trans ?_
    apply sum_le_sum
    intro k _
    rw [← mul_sub, norm_mul, pow_two]
    have hk := (hLip k x (Metric.mem_ball_self hr) (z s) (hz s hs')).trans
      (mul_le_mul_of_nonneg_left hd (hC k))
    calc
      _ ≤ ‖v‖ * (C k * ‖v‖) :=
        mul_le_mul (norm_le_pi_norm v k) hk (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hn
  simp only [sub_zero, abs_one, mul_one] at hnorm
  have hyv : ‖v‖ < ε / (M+1) := by
    simpa only [Metric.mem_ball, dist_eq_norm, v] using hy'
  have hsmall : M * ‖v‖ ≤ ε := by
    have := (lt_div_iff₀ (show 0 < M+1 by linarith)).mp hyv
    nlinarith [norm_nonneg v]
  exact hnorm.trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))

theorem meanJet_smooth (h : IntegralFamily μ U F) (J : List κ) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (meanJet μ F J) U := by
  rw [contDiffOn_infty]
  suffices hn : ∀ n : ℕ, ∀ J : List κ, ContDiffOn ℝ n (meanJet μ F J) U by
    exact fun n => hn n J
  intro n
  induction n with
  | zero => exact fun J => contDiffOn_zero.mpr (meanJet_continuousOn h J)
  | succ n ih =>
    intro J
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen h.openSet]
    refine ⟨fun x hx => (meanJet_hasFDerivAt h J x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hs : ContDiffOn ℝ n
        (fun x : κ → ℝ => ∑ k, meanJet μ F (k::J) x •
          (ContinuousLinearMap.proj (R := ℝ) k : (κ → ℝ) →L[ℝ] ℝ)) U :=
      ContDiffOn.sum (fun k _ => by
        convert (ih (k::J)).smul (contDiffOn_const (c :=
          (ContinuousLinearMap.proj (R := ℝ) k : (κ → ℝ) →L[ℝ] ℝ))) using 1)
    exact hs.congr (fun x hx => (meanJet_hasFDerivAt h J x hx).fderiv)

theorem integral_partial_eq (h : IntegralFamily μ U F) (J : List κ)
    (x : κ → ℝ) (hx : x ∈ U) :
    euclidParamPartial (meanJet μ F []) J x = meanJet μ F J x := by
  induction J generalizing x with
  | nil => rfl
  | cons k J ih =>
    change Bg.coordDeriv k (euclidParamPartial (meanJet μ F []) J) x = _
    have heq : euclidParamPartial (meanJet μ F []) J =ᶠ[𝓝 x] meanJet μ F J :=
      Filter.mem_of_superset (h.openSet.mem_nhds hx) (fun y hy => ih y hy)
    rw [Bg.coordDeriv, heq.fderiv_eq, (meanJet_hasFDerivAt h J x hx).fderiv,
      _root_.sum_apply]
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

end

end SigmaModel.ParamMoments



