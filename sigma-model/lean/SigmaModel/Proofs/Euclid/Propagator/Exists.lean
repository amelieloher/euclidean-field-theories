module

public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Proofs.Euclid.Propagator.LinearODE

/-!
# Existence of the Euclidean propagator (P2:L2566)
-/

public section

namespace SigmaModel

open Finset

noncomputable section

/-- The smooth potential has continuous Hessian entries. -/
theorem EuclidPotential.continuous_hess {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {W : EuclidCoords ι d → ℝ} {γ : ℝ} (h : EuclidPotential W γ)
    (c e : EuclidCoord ι d) : Continuous (fun z => euclidHess W z c e) := by
  have hc : ContDiff ℝ 1 (fun z => Bg.coordDeriv c W z) :=
    (h.2.1.1.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  exact (hc.continuous_fderiv (by simp)).clm_apply continuous_const

private def matrixAction {I : Type*} [Fintype I] (A : I → I → ℝ) :
    (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ k, A i k • ContinuousLinearMap.proj k

private theorem matrixAction_apply {I : Type*} [Fintype I] (A : I → I → ℝ)
    (v : I → ℝ) (i : I) : matrixAction A v i = ∑ k, A i k * v k := by
  simp [matrixAction, smul_eq_mul]

private theorem matrixAction_bound {I : Type*} [Fintype I] (A : I → I → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (h : ∀ i k, |A i k| ≤ K) (v : I → ℝ) :
    ‖matrixAction A v‖ ≤ (Fintype.card I * K) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [matrixAction_apply]
  calc
    _ ≤ ∑ k, ‖A i k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, K * ‖v‖ := by
      apply sum_le_sum
      intro k _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hK
    _ = _ := by simp [mul_assoc]

theorem EuclidPropagatorExists.proof : EuclidPropagatorExists.Stmt := by
  classical
  intro ι Ω _ _ _ d γ W X hW hX hcont
  let I := EuclidCoord ι d
  let A : (Ω × ℝ) → ℝ → (I → ℝ) →L[ℝ] (I → ℝ) :=
    fun p t => matrixAction (fun i k => -euclidHess W (X p.1 t) i k)
  have ha (p : Ω × ℝ) (t : ℝ) (v : I → ℝ) (i : I) :
      A p t v i = ∑ k, (-euclidHess W (X p.1 t) i k) * v k :=
    matrixAction_apply _ _ _
  have hm : Measurable (fun q : (Ω × ℝ) × ℝ × (I → ℝ) =>
      A q.1 q.2.1 q.2.2) := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [ha]
    apply Finset.measurable_sum
    intro k _
    exact (((hW.continuous_hess i k).measurable.comp
      (hX.comp (measurable_fst.fst.prodMk measurable_snd.fst))).neg).mul
        ((measurable_pi_apply k).comp measurable_snd.snd)
  have hc (p : Ω × ℝ) : Continuous (fun q : ℝ × (I → ℝ) => A p q.1 q.2) := by
    apply continuous_pi
    intro i
    simp only [ha]
    apply continuous_finsetSum
    intro k _
    exact (((hW.continuous_hess i k).comp
      ((hcont p.1).comp continuous_fst)).neg).mul
        ((continuous_apply k).comp continuous_snd)
  obtain ⟨K,hK⟩ := hW.2.2.2
  let C := (Fintype.card I : ℝ) * max K 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (p : Ω × ℝ) (t : ℝ) (v : I → ℝ) : ‖A p t v‖ ≤ C * ‖v‖ := by
    apply matrixAction_bound _ (max K 0) (le_max_right _ _)
    intro i k
    rw [abs_neg]
    exact (hK (X p.1 t) i k).trans (le_max_left _ _)
  have ex (e : I) := LinearODE.exists_solution A (fun _ => Pi.single e (1 : ℝ))
    Prod.snd hm hc measurable_const measurable_snd C hC hb
  choose u hu using ex
  let G : EuclidPropagator Ω ι d := fun ξ t s c e => u e (ξ,s) t c
  refine ⟨G, ?_, ?_, ?_⟩
  · apply measurable_pi_iff.mpr
    intro c
    apply measurable_pi_iff.mpr
    intro e
    exact (measurable_pi_apply c).comp ((hu e).1.comp
      ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst))
  · intro ξ s
    ext c e
    change u e (ξ,s) s c = _
    rw [(hu e).2.1 (ξ,s)]
    simp [Pi.single, Matrix.one_apply, Function.update_apply]
  · intro ξ s t c e
    have h := (ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp_hasDerivAt t
      ((hu e).2.2 (ξ,s) t)
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, ha,
      neg_mul, sum_neg_distrib, G] using h

end

end SigmaModel
