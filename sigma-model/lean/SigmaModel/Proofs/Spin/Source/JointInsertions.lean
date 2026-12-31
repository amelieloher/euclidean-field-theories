module

public import SigmaModel.Proofs.Spin.Source.AnchorTransport
public import SigmaModel.Proofs.Spin.Source.ScalarInsertions

/-!
# Connected insertions in the fine and coarse chart coordinates
L3477–L3489. The joint polynomial from the action expansion is evaluated
with deterministic coarse coordinates and translated in both arrays.
The fine test is transported to this same joint Gaussian law.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

private theorem scalarCov_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (T : X → Y) (hT : Measurable T)
    (s f : Y → ℝ) (hs : StronglyMeasurable s) (hf : StronglyMeasurable f) :
    scalarCov μ (s ∘ T) (f ∘ T) = scalarCov (μ.map T) s f := by
  unfold scalarCov
  rw [integral_map hT.aemeasurable hs.aestronglyMeasurable]
  have H : StronglyMeasurable (fun z => (s z - ∫ x, s (T x) ∂μ) * f z) :=
    (hs.sub stronglyMeasurable_const).mul hf
  rw [integral_map hT.aemeasurable H.aestronglyMeasurable]
  rfl

private theorem polynomial_contDiff {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) : ContDiff ℝ 2 (spinWickEval A) := by
  unfold spinWickEval
  fun_prop

/-- The three connected covariances when the observable depends only on
the fine coordinates and the action depends on the joint coordinates. -/
theorem joint_polynomial_insertions (m s k : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (dist : I ⊕ J → I ⊕ J → ℝ),
        (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
        (∀ i, dist i i = 0) → (∀ i j t, dist i t ≤ dist i j + dist j t) →
        ∀ (o : I) (P : Matrix I I ℝ) (u h : I → ℝ) (w v : J → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η * dist (Sum.inl i) (Sum.inl j)) * |P i j| ≤ K) →
        (∀ i, |Sum.elim u w i| ≤ M * (1 + dist (Sum.inl o) i) ^ k) →
        (∀ i, |Sum.elim h v i| ≤ M * (1 + dist (Sum.inl o) i) ^ k) →
        ∀ (A : (Fin m → I) → ℝ) (D : (Fin s → I ⊕ J) → ℝ) (N : ℝ), 0 ≤ N →
        (∀ i, spinWickIncident dist η i D ≤ N) →
        let μ := gaussianCoords u P
        let f := spinWickEval A
        let df := fun z => fderiv ℝ f z h
        let a := fun z => spinWickEval D (Sum.elim z w)
        let da := fun z => fderiv ℝ (spinWickEval D) (Sum.elim z w) (Sum.elim h v)
        let B := C * spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o A *
          N * M ^ (m + s)
        |scalarCov μ a f| ≤ B ∧ |scalarCov μ a df| ≤ B ∧ |scalarCov μ da f| ≤ B := by
  obtain ⟨C, hC, H⟩ := polynomial_insertions m s k η K hη hK
  refine ⟨C, hC, ?_⟩
  intro I J _ _ _ _ dist hd hself htri o P u h w v M hP hM hrow hmean hvel A D N hN hD
    μ f df a da B
  let Q : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks P 0 0 0
  let R := fun z : I → ℝ => Sum.elim z w
  let ν := gaussianCoords (Sum.elim u w) Q
  let h' := Sum.elim h v
  obtain ⟨hQ, hmap⟩ := gaussianCoords_append_deterministic u w P hP
  have hmap' : μ.map R = ν := hmap
  have hrow' (i : I ⊕ J) : ∑ j, Real.exp (η * dist i j) * |Q i j| ≤ K := by
    cases i
    · rw [Fintype.sum_sum_type]
      simpa [Q, Matrix.fromBlocks] using hrow _
    · simp [Q, Matrix.fromBlocks, hK.le]
  obtain ⟨A', hA', hbudget⟩ := anchor_transport_le
    Sum.inl A (fun i j => dist (Sum.inl i) (Sum.inl j)) dist o (Sum.inl o) η (fun _ => rfl)
  let pr : (I ⊕ J → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)
  have hAf : spinWickEval A' = spinWickEval A ∘ pr := by
    funext z
    exact hA' z
  have hdf (z : I ⊕ J → ℝ) :
      fderiv ℝ (spinWickEval A') z h' = fderiv ℝ f (pr z) h := by
    rw [hAf, fderiv_comp z ((polynomial_contDiff A).differentiable (by norm_num) _)
      pr.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  have hf' : f = spinWickEval A' ∘ R := by
    funext z
    rw [hAf]
    rfl
  have hdf' : df = (fun z => fderiv ℝ (spinWickEval A') z h') ∘ R := by
    funext z
    exact (hdf (R z)).symm
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    cases i <;> simp [R]
    fun_prop
  have ha : StronglyMeasurable (spinWickEval D) :=
    (polynomial_contDiff D).continuous.stronglyMeasurable
  have hf₁ : StronglyMeasurable (spinWickEval A') :=
    (polynomial_contDiff A').continuous.stronglyMeasurable
  have ha' : StronglyMeasurable (fun z => fderiv ℝ (spinWickEval D) z h') :=
    (((polynomial_contDiff D).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).stronglyMeasurable
  have hf₂ : StronglyMeasurable (fun z => fderiv ℝ (spinWickEval A') z h') :=
    (((polynomial_contDiff A').continuous_fderiv (by norm_num)).clm_apply
      continuous_const).stronglyMeasurable
  have h₁ := scalarCov_map μ R hR (spinWickEval D) (spinWickEval A') ha hf₁
  have h₂ := scalarCov_map μ R hR (spinWickEval D)
    (fun z => fderiv ℝ (spinWickEval A') z h') ha hf₂
  have h₃ := scalarCov_map μ R hR (fun z => fderiv ℝ (spinWickEval D) z h')
    (spinWickEval A') ha' hf₁
  rw [← hf', hmap'] at h₁ h₃
  rw [← hdf', hmap'] at h₂
  change scalarCov μ a f = _ at h₁
  change scalarCov μ a df = _ at h₂
  change scalarCov μ da f = _ at h₃
  rw [h₁, h₂, h₃]
  have HH := H dist hd hself htri (Sum.inl o) Q (Sum.elim u w) h' M hQ hM
    hrow' hmean hvel A' D N hN hD
  have hle : C * spinWickAnchor dist η (Sum.inl o) A' * N * M ^ (m + s) ≤ B := by
    dsimp only [B]
    gcongr
  exact ⟨HH.1.trans hle, HH.2.1.trans hle, HH.2.2.trans hle⟩

end SigmaModel.SpinSource
