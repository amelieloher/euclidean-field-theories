module

public import SigmaModel.Statements.Bg.Gauss.ParamSmooth
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Measurability and integration of parameter jets

`IteratedFDerivMeasurable` and `ParametricIntegralJet` justify differentiation under
the integral with fixed physical tests and Gaussian domination (L1507–L1514),
with time and Gaussian domination (L3958–L3979), and for the complex parameter
at fixed Gaussian law (L6973–L6976).


-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace SigmaModel.Bg

variable {𝕜 V W Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [MeasurableSpace Ω]
  {μ : Measure Ω} {U : Set V}

private theorem aestronglyMeasurable_fderiv_apply {G : V → Ω → W} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) (hG : ∀ y ∈ U, AEStronglyMeasurable (G y) μ)
    (hdiff : ∀ᵐ z ∂μ, DifferentiableAt 𝕜 (G · z) x) (v : V) :
    AEStronglyMeasurable (fun z => fderiv 𝕜 (G · z) x v) μ := by
  have hc : Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜))
  have ht : Tendsto (fun n : ℕ => x + ((n : 𝕜) + 1)⁻¹ • v) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hc.smul_const v)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (hU.mem_nhds hx))
  let c (n : ℕ) : 𝕜 := ((n + N : ℕ) : 𝕜) + 1
  have hcn (n : ℕ) : ‖c n‖ = ((n + N : ℕ) : ℝ) + 1 := by
    rw [show c n = ((n + N + 1 : ℕ) : 𝕜) by simp [c], RCLike.norm_natCast]
    simp
  have hct : Tendsto (fun n => ‖c n‖) atTop atTop := by
    simp_rw [hcn]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n z => c n • (G (x + (c n)⁻¹ • v) z - G x z)) ?_ ?_
  · intro n
    exact ((hG _ (hN (n + N) (Nat.le_add_left _ _))).sub (hG x hx)).const_smul (c n)
  · exact hdiff.mono fun _ hz => hz.hasFDerivAt.lim v hct

private theorem aestronglyMeasurable_fderiv [FiniteDimensional 𝕜 V]
    {G : V → Ω → W} {x : V} (hU : IsOpen U) (hx : x ∈ U)
    (hG : ∀ y ∈ U, AEStronglyMeasurable (G y) μ)
    (hdiff : ∀ᵐ z ∂μ, DifferentiableAt 𝕜 (G · z) x) :
    AEStronglyMeasurable (fun z => fderiv 𝕜 (G · z) x) μ := by
  let b := Module.finBasis 𝕜 V
  have he : (fun z => fderiv 𝕜 (G · z) x) = fun z => ∑ i,
      ContinuousLinearMap.smulRightL 𝕜 V W (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv 𝕜 (G · z) x (b i)) := by
    funext z
    refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
    simp [Finsupp.single_apply]
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL 𝕜 V W _).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_apply hU hx hG hdiff (b i))

theorem IteratedFDerivMeasurable.proof : IteratedFDerivMeasurable.Stmt := by
  intro 𝕜 V W Ω _ _ _ _ _ _ _ μ r U F hU hF hs x hx j
  induction j generalizing x with
  | zero =>
    intro _
    exact (continuousMultilinearCurryFin0 𝕜 V W).symm.continuous.comp_aestronglyMeasurable
      (hF x hx)
  | succ j ih =>
    intro hj
    let G (y : V) (z : Ω) := iteratedFDeriv 𝕜 j (F · z) y
    have hG (y : V) (hy : y ∈ U) : AEStronglyMeasurable (G y) μ :=
      ih y hy (Nat.le_of_succ_le hj)
    have hdiff : ∀ᵐ z ∂μ, DifferentiableAt 𝕜 (G · z) x := by
      filter_upwards [hs] with z hz
      exact (hz.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast hj)
    let uncurry := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) => V) W).symm
    exact uncurry.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_fderiv hU hx hG hdiff)

variable {r : ℕ} {F : V → Ω → W} {B : Ω → ℝ}

private theorem hasFDerivAt_integralJet (hU : IsOpen U) (hB : Integrable B μ)
    (hm : ∀ y ∈ U, ∀ k ≤ r, AEStronglyMeasurable (fun z => iteratedFDeriv 𝕜 k (F · z) y) μ)
    (hs : ∀ᵐ z ∂μ, ContDiffOn 𝕜 r (F · z) U ∧
      ∀ y ∈ U, ∀ k ≤ r, ‖iteratedFDeriv 𝕜 k (F · z) y‖ ≤ B z)
    {j : ℕ} (hj : j < r) {x : V} (hx : x ∈ U) :
    letI (k : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => V) W) :=
      NormedSpace.restrictScalars ℝ 𝕜 _
    HasFDerivAt (fun y => ∫ z, iteratedFDeriv 𝕜 j (F · z) y ∂μ)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) => V) W
        (∫ z, iteratedFDeriv 𝕜 (j + 1) (F · z) x ∂μ)) x := by
  let (k : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => V) W) :=
    NormedSpace.restrictScalars ℝ 𝕜 _
  let : NormedSpace ℝ (V →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
    NormedSpace.restrictScalars ℝ 𝕜 _
  let c := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) => V) W
  have hInt : Integrable (fun z => iteratedFDeriv 𝕜 j (F · z) x) μ :=
    hB.mono' (hm x hx j hj.le) (hs.mono fun _ hz => hz.2 x hx j hj.le)
  have hDeriv : HasFDerivAt (fun y => ∫ z, iteratedFDeriv 𝕜 j (F · z) y ∂μ)
      (∫ z, c (iteratedFDeriv 𝕜 (j + 1) (F · z) x) ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := 𝕜)
      (F := fun y z => iteratedFDeriv 𝕜 j (F · z) y)
      (F' := fun y z => c (iteratedFDeriv 𝕜 (j + 1) (F · z) y)) (hU.mem_nhds hx)
      (Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hm y hy j hj.le) hInt
      (c.continuous.comp_aestronglyMeasurable (hm x hx (j + 1) hj)) ?_ hB ?_
    · exact hs.mono fun z hz y hy => by
        rw [c.norm_map]
        exact hz.2 y hy (j + 1) hj
    · exact hs.mono fun z hz y hy => by
        have hd := (hz.1.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
          (m := j) (by exact_mod_cast hj)
        exact hd.hasFDerivAt
  have hComm := ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (μ := μ)
    (F := V →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W)
    c.toContinuousLinearEquiv (fun z => iteratedFDeriv 𝕜 (j + 1) (F · z) x)
  change (∫ z, c (iteratedFDeriv 𝕜 (j + 1) (F · z) x) ∂μ) =
    c (∫ z, iteratedFDeriv 𝕜 (j + 1) (F · z) x ∂μ) at hComm
  rw [hComm] at hDeriv
  exact hDeriv

private theorem iteratedFDeriv_integral (hU : IsOpen U) (hB : Integrable B μ)
    (hm : ∀ y ∈ U, ∀ j ≤ r, AEStronglyMeasurable (fun z => iteratedFDeriv 𝕜 j (F · z) y) μ)
    (hs : ∀ᵐ z ∂μ, ContDiffOn 𝕜 r (F · z) U ∧
      ∀ y ∈ U, ∀ j ≤ r, ‖iteratedFDeriv 𝕜 j (F · z) y‖ ≤ B z) :
    letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
    letI (j : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
      NormedSpace.restrictScalars ℝ 𝕜 _
    ∀ j ≤ r, EqOn (iteratedFDeriv 𝕜 j (fun y => ∫ z, F y z ∂μ))
      (fun y => ∫ z, iteratedFDeriv 𝕜 j (F · z) y ∂μ) U := by
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  let (j : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
    NormedSpace.restrictScalars ℝ 𝕜 _
  intro j
  induction j with
  | zero =>
    intro _ x _
    let c := (continuousMultilinearCurryFin0 𝕜 V W).symm
    change c (∫ z, F x z ∂μ) = ∫ z, c (F x z) ∂μ
    exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (μ := μ)
      (F := ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 => V) W)
      c.toContinuousLinearEquiv (F x)).symm
  | succ j ih =>
    intro hj x hx
    have hd := (hasFDerivAt_integralJet hU hB hm hs hj hx).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hx) (ih (Nat.le_of_succ_le hj)))
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv,
      LinearIsometryEquiv.symm_apply_apply]

private theorem contDiffOn_integral (hU : IsOpen U) (hB : Integrable B μ)
    (hm : ∀ y ∈ U, ∀ j ≤ r, AEStronglyMeasurable (fun z => iteratedFDeriv 𝕜 j (F · z) y) μ)
    (hs : ∀ᵐ z ∂μ, ContDiffOn 𝕜 r (F · z) U ∧
      ∀ y ∈ U, ∀ j ≤ r, ‖iteratedFDeriv 𝕜 j (F · z) y‖ ≤ B z) :
    letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
    ContDiffOn 𝕜 r (fun x => ∫ z, F x z ∂μ) U := by
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  let (j : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
    NormedSpace.restrictScalars ℝ 𝕜 _
  have heq j (hj : j ≤ r) : EqOn (iteratedFDerivWithin 𝕜 j (fun x => ∫ z, F x z ∂μ) U)
      (fun y => ∫ z, iteratedFDeriv 𝕜 j (F · z) y ∂μ) U :=
    (iteratedFDerivWithin_of_isOpen j hU).trans (iteratedFDeriv_integral hU hB hm hs j hj)
  refine (contDiffOn_nat_iff_continuousOn_differentiableOn hU.uniqueDiffOn).2 ⟨?_, ?_⟩
  · intro j hj
    have hc : ContinuousOn (fun y => ∫ z, iteratedFDeriv 𝕜 j (F · z) y ∂μ) U := by
      refine continuousOn_of_dominated (fun y hy => hm y hy j hj)
        (fun y hy => hs.mono fun _ hz => hz.2 y hy j hj) hB ?_
      exact hs.mono fun z hz y hy =>
        ((hz.1.contDiffAt (hU.mem_nhds hy)).continuousAt_iteratedFDeriv
          (by exact_mod_cast hj)).continuousWithinAt
    exact hc.congr (heq j hj)
  · intro j hj x hx
    have hd := (hasFDerivAt_integralJet hU hB hm hs hj hx).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hx) (heq j hj.le))
    exact hd.differentiableAt.differentiableWithinAt

private theorem jetNormOver_le_integral {I : V → W} {x : V}
    (hi : ∀ j ≤ r, Integrable (fun z => iteratedFDeriv 𝕜 j (F · z) x) μ) :
    letI (j : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
      NormedSpace.restrictScalars ℝ 𝕜 _
    (∀ j ≤ r, iteratedFDeriv 𝕜 j I x = ∫ z, iteratedFDeriv 𝕜 j (F · z) x ∂μ) →
    Integrable (fun z => jetNormOver 𝕜 r (F · z) x) μ ∧
    jetNormOver 𝕜 r I x ≤ ∫ z, jetNormOver 𝕜 r (F · z) x ∂μ := by
  let (j : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
    NormedSpace.restrictScalars ℝ 𝕜 _
  intro heq
  have hterm (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      Integrable (fun z => (j.factorial : ℝ)⁻¹ * ‖iteratedFDeriv 𝕜 j (F · z) x‖) μ :=
    (hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).norm.const_mul _
  refine ⟨integrable_finsetSum _ hterm, ?_⟩
  unfold jetNormOver
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_const_mul, heq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

theorem ParametricIntegralJet.proof : ParametricIntegralJet.Stmt := by
  intro 𝕜 V W Ω _ _ _ _ _ _ _ μ r U F B hU hB hm hs
  refine ⟨contDiffOn_integral hU hB hm hs, fun x hx => ?_⟩
  have hi (j : ℕ) (hj : j ≤ r) : Integrable (fun z => iteratedFDeriv 𝕜 j (F · z) x) μ :=
    hB.mono' (hm x hx j hj) (hs.mono fun _ hz => hz.2 x hx j hj)
  have heq := fun j hj => iteratedFDeriv_integral hU hB hm hs j hj hx
  refine ⟨fun j hj => ⟨hi j hj, heq j hj⟩, ?_⟩
  exact jetNormOver_le_integral hi heq

end SigmaModel.Bg

