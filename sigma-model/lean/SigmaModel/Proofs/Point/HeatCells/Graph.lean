module

public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Mass.LocalDirection.Estimates

/-! Smooth-cell functions and their gradient graph, L7697–L7704. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Every smooth cylinder on a finite spin product defines a pair in the gradient graph. -/
theorem local_pair {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (F : LocalFun ι n) :
    ∃ (g : FunL2 μ) (d : FormL2 μ), g =ᵐ[μ] F.val ∧
      d =ᵐ[μ.prod Measure.count] (fun z => F.grad z.1 z.2) ∧
      WithLp.toLp 2 (g, d) ∈ gradGraph μ := by
  have hf : MemLp F.val 2 μ := (ModelClosable.continuous_val F).memLp_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hm : Measurable (fun z : Config ι n × ι => F.grad z.1 z.2) :=
    measurable_from_prod_countable_left fun x => (ModelClosable.continuous_grad F x).measurable
  have hc : Continuous (fun q : Config ι n => ∑ x, ‖F.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad F x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hd := MemLp.of_bound (μ := μ.prod Measure.count) (p := 2)
    hm.aestronglyMeasurable |C| (ae_of_all _ fun z =>
      (Finset.single_le_sum (fun x _ => norm_nonneg (F.grad z.1 x)) (Finset.mem_univ z.2)).trans
        (le_trans (le_abs_self _) (by
          simpa only [Real.norm_eq_abs] using (hC z.1 trivial).trans (le_abs_self _))))
  exact ⟨hf.toLp _, hd.toLp _, hf.coeFn_toLp, hd.coeFn_toLp,
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨F, hf.coeFn_toLp, hd.coeFn_toLp⟩)⟩

/-- The scalar component of a smooth cell readout. -/
@[expose] def cellScalar {R ell n l : ℕ} (o : Site R R) (hell : ell ≤ R)
    (f : (MobOffset ell → Amb n) → Tensor n l)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (i : Fin l → Fin n) : LocalFun (Site R R) n where
  sites := square o ell
  toFun u := (f (fun d => u (CostTuples.squareEquiv o hell d)) i : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp
    ((EuclideanSpace.proj i).contDiff.comp (hf.comp (contDiff_pi.mpr fun d =>
      contDiff_apply ℝ (Amb n) (CostTuples.squareEquiv o hell d))))

theorem cellScalar_val {R ell n l : ℕ} (o : Site R R) (hell : ell ≤ R)
    (f : (MobOffset ell → Amb n) → Tensor n l) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (i : Fin l → Fin n) (q : Config (Site R R) n) :
    (cellScalar o hell f hf i).val q = (f (ambient (mobCellSpins o q)) i : ℂ) := by
  unfold cellScalar LocalFun.val
  rfl

open Classical in
private theorem local_grad_frame {ι : Type*} {n : ℕ} (F : LocalFun ι n)
    (q : Config ι n) (x : F.sites) (k : Fin n) :
    F.grad q x k = fderiv ℝ F.toFun (fun z => (q z : Amb n))
      (Pi.single x (tang (q x : Amb n) (basisVec k))) := by
  classical
  let L := (fderiv ℝ F.toFun (fun z => (q z : Amb n))).comp
    (ContinuousLinearMap.single ℝ (fun _ : F.sites => Amb n) x)
  have hL (j : Fin n) : L (basisVec j) = F.ambGrad q x j := by
    simp only [LocalFun.ambGrad, x.2, dite_true]
    rfl
  have hsum (v : Amb n) : L v = ∑ j, (v j : ℂ) * F.ambGrad q x j := by
    conv_lhs => rw [← Bg.FormClasses.sum_smul_basisVec v]
    simp only [map_sum, map_smul, hL, Complex.real_smul]
  change _ = L (tang (q x : Amb n) (basisVec k))
  rw [tang, map_sub, map_smul, hL, hsum, Bg.FormClasses.inner_basisVec, Complex.real_smul]
  rfl

theorem cellScalar_grad {R ell n l : ℕ} [NeZero R] (o : Site R R) (hell : ell ≤ R)
    (f : (MobOffset ell → Amb n) → Tensor n l) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (i : Fin l → Fin n) (q : Config (Site R R) n) (d : MobOffset ell) (k : Fin n) :
    (cellScalar o hell f hf i).grad q (mobSite o d) k =
      (fderiv ℝ f (ambient (mobCellSpins o q))
        (FormCalc.frame (mobCellSpins o q) (d, k)) i : ℂ) := by
  classical
  let e := CostTuples.squareEquiv o hell
  let A : (square o ell → Amb n) →L[ℝ] (MobOffset ell → Amb n) :=
    ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (e d)
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  let u : square o ell → Amb n := fun z => q z
  have hd := (hf.differentiable (by simp) (A u)).hasFDerivAt
  have h := (L.hasFDerivAt.comp u (hd.comp u A.hasFDerivAt)).fderiv
  change fderiv ℝ (cellScalar o hell f hf i).toFun u = _ at h
  change (cellScalar o hell f hf i).grad q (e d : Site R R) k = _
  rw [local_grad_frame (cellScalar o hell f hf i) q (e d) k]
  unfold cellScalar at h ⊢
  dsimp only at h ⊢
  change fderiv ℝ (fun v : square o ell → Amb n => (f (fun d => v (e d)) i : ℂ))
    u _ = _
  rw [h]
  have hr (dec : DecidableEq (square o ell)) :
      A (@Pi.single _ _ _ dec (e d) (tang (q (e d) : Amb n) (basisVec k))) =
        FormCalc.frame (mobCellSpins o q) (d, k) := by
    let _ := dec
    funext z
    by_cases hz : z = d
    · subst z
      simp [A, FormCalc.frame, FormCalc.ambFrame, ambient, mobCellSpins]
      rfl
    · simp [A, FormCalc.frame, FormCalc.ambFrame, hz]
  simp only [ContinuousLinearMap.comp_apply, L, Complex.ofRealCLM_apply]
  exact congrArg (fun v => (fderiv ℝ f (A u) v i : ℂ)) (hr _)

theorem cell_gradient_sq {R ell n l : ℕ} [NeZero R] (o : Site R R) (hell : ell ≤ R)
    (f : (MobOffset ell → Amb n) → Tensor n l) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (q : Config (Site R R) n) :
    (∑ i, ∑ x, ‖(cellScalar o hell f hf i).grad q x‖ ^ 2) =
      ∑ d : MobOffset ell, ∑ k : Fin n,
        ‖fderiv ℝ f (ambient (mobCellSpins o q))
          (FormCalc.frame (mobCellSpins o q) (d, k))‖ ^ 2 := by
  classical
  let e := CostTuples.squareEquiv o hell
  have h (i : Fin l → Fin n) :
      (∑ x, ‖(cellScalar o hell f hf i).grad q x‖ ^ 2) =
        ∑ d : MobOffset ell, ∑ k : Fin n,
          (fderiv ℝ f (ambient (mobCellSpins o q))
            (FormCalc.frame (mobCellSpins o q) (d, k)) i) ^ 2 := by
    calc
      _ = ∑ x ∈ square o ell, ‖(cellScalar o hell f hf i).grad q x‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        have hx' : x ∉ (cellScalar o hell f hf i).sites := hx
        have hz : (cellScalar o hell f hf i).grad q x = 0 := by
          ext k
          simp [LocalFun.grad, LocalFun.ambGrad, hx']
        simp [hz]
      _ = ∑ d : MobOffset ell, ‖(cellScalar o hell f hf i).grad q (mobSite o d)‖ ^ 2 := by
        rw [← Finset.sum_attach]
        exact (Equiv.sum_comp e
          (fun x => ‖(cellScalar o hell f hf i).grad q x‖ ^ 2)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [EuclideanSpace.norm_sq_eq]
        simp only [cellScalar_grad, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [h, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]

theorem cell_gradient_bound {R ell n l : ℕ} [NeZero R] (o : Site R R) (hell : ell ≤ R)
    (y : (MobOffset ell → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (H : Amb n → Tensor n l) (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H)
    {C : ℝ} (hder : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ H z‖ ≤ C)
    (q : Config (Site R R) n) (hyn : ‖y (ambient (mobCellSpins o q))‖ ≤ 1) :
    (∑ i, ∑ x, ‖(cellScalar o hell (H ∘ y) (hH.comp hy) i).grad q x‖ ^ 2) ≤
      C ^ 2 * MassLocalDirection.jacobianSize y (mobCellSpins o q) ^ 2 := by
  rw [cell_gradient_sq]
  let v := ambient (mobCellSpins (s := ell) o q)
  change (∑ d : MobOffset ell, ∑ k : Fin n,
    ‖fderiv ℝ (H ∘ y) v (FormCalc.frame (mobCellSpins o q) (d, k))‖ ^ 2) ≤ _
  have hd := ((hH.differentiable (by simp) (y v)).hasFDerivAt.comp v
    (hy.differentiable (by simp) v).hasFDerivAt).fderiv
  rw [show fderiv ℝ (H ∘ y) v = _ from hd]
  have hsize : MassLocalDirection.jacobianSize y (mobCellSpins o q) ^ 2 =
      ∑ d : MobOffset ell, ∑ k : Fin n,
        ‖fderiv ℝ y v (FormCalc.frame (mobCellSpins o q) (d, k))‖ ^ 2 := by
    unfold MassLocalDirection.jacobianSize mobJacobian
    simp only [Matrix.of_apply]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_comm, Fintype.sum_prod_type]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hsize]
  simp only [Finset.mul_sum, ContinuousLinearMap.comp_apply]
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hder _ hyn) (norm_nonneg _))

/-- Integrating the finite sphere gradient yields the total energy of the graph pair. -/
theorem pair_energy {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (F : LocalFun ι n) (d : FormL2 μ)
    (hd : d =ᵐ[μ.prod Measure.count] (fun z => F.grad z.1 z.2)) :
    ‖d‖ ^ 2 = ∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂μ := by
  rw [PointDual.lp_norm_sq_eq_integral _ hd]
  have hmem : MemLp (fun z : Config ι n × ι => F.grad z.1 z.2) 2
      (μ.prod Measure.count) := (Lp.memLp d).ae_eq hd
  have hi := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [integral_prod _ hi]
  simp [integral_count]

theorem sum_pair_energy {ι I : Type*} [Fintype ι] [Fintype I] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (F : I → LocalFun ι n) (d : I → FormL2 μ)
    (hd : ∀ i, d i =ᵐ[μ.prod Measure.count] (fun z => (F i).grad z.1 z.2)) :
    (∑ i, ‖d i‖ ^ 2) = ∫ q, ∑ i, ∑ x, ‖(F i).grad q x‖ ^ 2 ∂μ := by
  simp_rw [pair_energy _ _ (hd _)]
  rw [integral_finsetSum]
  intro i _
  exact (continuous_finsetSum _ fun x _ =>
    (ModelClosable.continuous_grad (F i) x).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end

end SigmaModel.PointHeatCells


