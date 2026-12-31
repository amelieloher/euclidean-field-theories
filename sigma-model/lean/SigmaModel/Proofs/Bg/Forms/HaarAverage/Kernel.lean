module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The parameter kernel for `FormAverageSmooth` (L228–L231).
The partial-jet argument follows `SigmaModel/Proofs/Bg/Sphere/Zonal/Smoothing.lean`.
-/

public section

open Filter MeasureTheory Metric Set

namespace SigmaModel.Bg.HaarAverage

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

variable {X P β E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace β] [CompactSpace β] [SecondCountableTopology β]
  [MeasurableSpace β] [OpensMeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem smooth_slice {K : X × P → ℝ} (hK : ContDiff ℝ smoothOrder K) (v : P) :
    ContDiff ℝ smoothOrder (fun x => K (x, v)) :=
  hK.comp (contDiff_id.prodMk contDiff_const)

private theorem continuous_partialJet {K : X × P → ℝ} (hK : ContDiff ℝ smoothOrder K) (j : ℕ) :
    Continuous (fun p : X × P => iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1) := by
  let L := ContinuousLinearMap.inl ℝ X P
  have he (p : X × P) : iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1 =
      (iteratedFDeriv ℝ j K p).compContinuousLinearMap (fun _ => L) := by
    have ht : ContDiff ℝ smoothOrder (fun a => K (a + (0, p.2))) :=
      hK.comp (contDiff_id.add contDiff_const)
    simpa only [L, ContinuousLinearMap.inl_apply, Function.comp_def, Prod.mk_add_mk,
      add_zero, zero_add, iteratedFDeriv_comp_add_right'] using
      L.iteratedFDeriv_comp_right ht p.1 (i := j) (by simp)
  simp_rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous.comp
    (hK.continuous_iteratedFDeriv (by simp))

/-- Integrating a jointly smooth kernel over a compact parameter against an (L^1) input. -/
theorem smooth_weighted_integral [FiniteDimensional ℝ X] {μ : Measure β}
    {K : X × P → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    {b : β → P} (hb : Continuous b) {F : β → E} (hF : Integrable F μ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ v, K (x, b v) • F v ∂μ) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro r _
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let J := fun (j : ℕ) (p : X × β) => iteratedFDeriv ℝ j (fun y => K (y, b p.2)) p.1
  have hJ (j : ℕ) : Continuous (J j) :=
    (continuous_partialJet hK j).comp (continuous_fst.prodMk (hb.comp continuous_snd))
  have hj (j : ℕ) (y : X) (v : β) :
      iteratedFDeriv ℝ j (fun z => K (z, b v) • F v) y = (J j (y, v)).smulRight (F v) := by
    rw [iteratedFDeriv_smul_const_apply ((smooth_slice hK (b v)).of_le (by simp)).contDiffAt]
    rfl
  have hc : IsCompact (closedBall x 1 ×ˢ (univ : Set β)) :=
    (isCompact_closedBall x 1).prod isCompact_univ
  choose C hC using fun j => hc.exists_bound_of_continuousOn (hJ j).continuousOn
  let B := ∑ j ∈ Finset.range (r + 1), max 0 (C j)
  have hterm (j : ℕ) (hj' : j ≤ r) : C j ≤ B :=
    (le_max_right _ _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (C i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')))
  have hs := (ParametricIntegralJet.proof (𝕜 := ℝ) μ r (ball x 1)
    (fun y v => K (y, b v) • F v) (fun v => B * ‖F v‖) isOpen_ball (hF.norm.const_mul B)
    (fun y _ j _ => by
      simp_rw [hj]
      let S := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => X) E
      have hS : Continuous (fun p : (X [×j]→L[ℝ] ℝ) × E => S p.1 p.2) :=
        (S.continuous.comp continuous_fst).clm_apply continuous_snd
      exact hS.comp_aestronglyMeasurable
        (((hJ j).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
          hF.aestronglyMeasurable))
    (ae_of_all _ fun v => ⟨
      (((smooth_slice hK (b v)).smul contDiff_const).of_le (by simp)).contDiffOn,
      fun y hy j hj' => by
        rw [hj, ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_right
          ((hC j (y, v) ⟨ball_subset_closedBall hy, mem_univ _⟩).trans (hterm j hj'))
          (norm_nonneg _)⟩)).1
  exact hs.contDiffAt (ball_mem_nhds x zero_lt_one)

end SigmaModel.Bg.HaarAverage
