module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Integral
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-! Smooth kernel integrals against integrable functions (L7429–L7431).
Adapted from the bounded-function estimate in Bg/Sphere/Zonal/Smoothing.lean. -/

public section

open MeasureTheory Metric
open scoped Topology

namespace SigmaModel

section Parameters

variable {X P A E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [OpensMeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure A}

omit [FiniteDimensional ℝ X] in
private theorem smooth_slice {K : X × P → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (v : P) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => K (x, v)) :=
  hK.comp (contDiff_id.prodMk contDiff_const)

omit [FiniteDimensional ℝ X] in
private theorem continuous_partialJet {K : X × P → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (j : ℕ) :
    Continuous (fun p : X × P => iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1) := by
  let L := ContinuousLinearMap.inl ℝ X P
  have he (p : X × P) :
      iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1 =
        (iteratedFDeriv ℝ j K p).compContinuousLinearMap (fun _ => L) := by
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun a => K (a + (0, p.2))) :=
      hK.comp (contDiff_id.add contDiff_const)
    simpa only [L, ContinuousLinearMap.inl_apply, Function.comp_def, Prod.mk_add_mk,
      add_zero, zero_add, iteratedFDeriv_comp_add_right'] using
      L.iteratedFDeriv_comp_right ht p.1 (i := j) (by simp)
  simp_rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous.comp
    (hK.continuous_iteratedFDeriv (by simp))

/-- A smooth finite-dimensional kernel averaged against an integrable vector-valued
function on a compact parameter space is smooth in the free variable. -/
theorem smooth_integral_kernel {K : X × P → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    {b : A → P} (hb : Continuous b) {F : A → E} (hF : Integrable F μ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ v, K (x, b v) • F v ∂μ) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro r _
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let J := fun (j : ℕ) (p : X × A) => iteratedFDeriv ℝ j (fun y => K (y, b p.2)) p.1
  have hJ (j : ℕ) : Continuous (J j) :=
    (continuous_partialJet hK j).comp (continuous_fst.prodMk (hb.comp continuous_snd))
  have hj (j : ℕ) (y : X) (v : A) :
      iteratedFDeriv ℝ j (fun z => K (z, b v) • F v) y = (J j (y, v)).smulRight (F v) := by
    rw [iteratedFDeriv_smul_const_apply ((smooth_slice hK (b v)).of_le (by simp)).contDiffAt]
    rfl
  choose C hC using fun j : ℕ => Bg.Zonal.exists_local_bound
    (fun p => ‖J j p‖) (hJ j).norm x
  let B := ∑ j ∈ Finset.range (r + 1), max 0 (C j)
  have hterm (j : ℕ) (hj' : j ≤ r) : C j ≤ B :=
    (le_max_right _ _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (C i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')))
  have hs := (Bg.ParametricIntegralJet.proof (𝕜 := ℝ) μ r (ball x 1)
    (fun y v => K (y, b v) • F v) (fun v => B * ‖F v‖) isOpen_ball (hF.norm.const_mul B)
    (fun y _ j _ => by
      simp_rw [hj]
      let S := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => X) E
      have hc : Continuous (fun p : (X [×j]→L[ℝ] ℝ) × E => S p.1 p.2) :=
        (S.continuous.comp continuous_fst).clm_apply continuous_snd
      exact hc.comp_aestronglyMeasurable
        (((hJ j).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
          hF.aestronglyMeasurable))
    (ae_of_all _ fun v => ⟨
      (((smooth_slice hK (b v)).smul contDiff_const).of_le (by simp)).contDiffOn,
      fun y hy j hj' => by
        rw [hj, ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_right
          ((hC j y (ball_subset_closedBall hy) v).trans (hterm j hj')) (norm_nonneg _)⟩)).1
  exact hs.contDiffAt (ball_mem_nhds x zero_lt_one)

end Parameters

end SigmaModel


