module

public import SigmaModel.Proofs.Prob.Variance.IndependentProjection
public import SigmaModel.Proofs.Prob.Variance.ProjectionEnergy
public import SigmaModel.Statements.Prob.Variance

/-! Efron–Stein for independent sigma algebras, P2:L6143–6146.
Adapted from the formalization of the KPZ papers, KPZ/Proofs/Foundations/Projections.lean,
Apache License 2.0. -/

public section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal InnerProductSpace BigOperators

namespace SigmaModel.ProbVariance

section Energy

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [DecidableEq ι]

private abbrev retained (G : ι → MeasurableSpace Ω) (B : Finset ι) : MeasurableSpace Ω :=
  ⨆ i ∉ B, G i

omit [DecidableEq ι] in
private theorem retained_le {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) : retained G B ≤ mΩ :=
  iSup_le fun i => iSup_le fun _ => hG i

private noncomputable def project {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P :=
  (lpMeas ℝ ℝ (retained G B) 2 P).subtype.comp
    (condExpL2 ℝ ℝ (retained_le hG B)).toLinearMap

omit [DecidableEq ι] in
private theorem project_ae {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) (u : Lp ℝ 2 P) :
    project hG B u =ᵐ[P] condExp (retained G B) P u := by
  have hu := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) (retained_le hG B)
  rw [Lp.toLp_coeFn] at hu
  exact hu

private theorem project_union {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (hInd : iIndep G P) (A B : Finset ι) (u : Lp ℝ 2 P) :
    project hG A (project hG B u) = project hG (A ∪ B) u := by
  have h := condExp_indep_projection P u ((Lp.memLp u).integrable one_le_two)
    G hG hInd {i | i ∉ B} {i | i ∉ A}
  have hs : {i | i ∉ B} ∩ {i | i ∉ A} = {i | i ∉ A ∪ B} := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, not_or, and_comm]
  rw [hs] at h
  exact Lp.ext ((project_ae hG A _).trans
    ((condExp_congr_ae (project_ae hG B u)).trans
      (h.trans (project_ae hG (A ∪ B) u).symm)))

omit [DecidableEq ι] in
private theorem project_empty {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    {X : Ω → ℝ} (hX : MemLp X 2 P) (hXm : AEStronglyMeasurable[⨆ i, G i] X P) :
    project hG ∅ (hX.toLp X) = hX.toLp X := by
  have hm : retained G ∅ = ⨆ i, G i := by simp [retained]
  have h := condExp_of_aestronglyMeasurable' (retained_le hG ∅) (hm.symm ▸ hXm)
    (hX.integrable one_le_two)
  exact Lp.ext ((project_ae hG ∅ _).trans
    ((condExp_congr_ae hX.coeFn_toLp).trans (h.trans hX.coeFn_toLp.symm)))

omit [IsProbabilityMeasure P] in
private theorem norm_sq_eq_integral {u : Lp ℝ 2 P} {f : Ω → ℝ} (h : u =ᵐ[P] f) :
    ‖u‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simp only [Real.inner_apply, hω, pow_two]

omit [DecidableEq ι] in
private theorem residual_ae {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) {u : Lp ℝ 2 P} {f : Ω → ℝ} (h : u =ᵐ[P] f) :
    ((LinearMap.id - project (P := P) hG B : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P) u) =ᵐ[P]
      f - condExp (retained G B) P f :=
  (Lp.coeFn_sub u (project hG B u)).trans
    (h.sub ((project_ae hG B u).trans (condExp_congr_ae h)))

omit mΩ [DecidableEq ι] in
private theorem retained_singleton (G : ι → MeasurableSpace Ω) (j : ι) :
    retained G {j} = ⨆ i ≠ j, G i := by simp only [retained, Finset.mem_singleton]

end Energy

/-- Efron–Stein for a square-integrable test of finitely many independent sigma algebras. -/
theorem efron_stein {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P)
    (G : ι → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ) (hInd : iIndep G P)
    (hXm : AEStronglyMeasurable[⨆ i, G i] X P) :
    variance X P ≤ ∑ j, ∫ ω, (X ω - condExp (⨆ i ≠ j, G i) P X ω) ^ 2 ∂P := by
  classical
  have h := projection_residual_le (project (P := P) hG) (project_union hG hInd)
    (fun A _ _ => inner_condExpL2_left_eq_right (retained_le hG A))
    Finset.univ (hX.toLp X) (project_empty hG hX hXm)
  have hnorm (A : Finset ι) :
      ‖hX.toLp X - project hG A (hX.toLp X)‖ ^ 2 =
        ∫ ω, (X ω - condExp (retained G A) P X ω) ^ 2 ∂P :=
    norm_sq_eq_integral (residual_ae hG A hX.coeFn_toLp)
  simp only [hnorm, retained_singleton] at h
  have hbot : retained G Finset.univ = ⊥ := by simp [retained]
  rw [hbot, condExp_bot] at h
  rwa [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]

end SigmaModel.ProbVariance
