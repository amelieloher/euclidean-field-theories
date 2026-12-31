module

public import SigmaModel.Proofs.Spin.SameAncestor.PointReadout
public import SigmaModel.Statements.Spin.Covariance

/-! L3719 and L3729: the signed sum of the covariance errors is exactly
the contracted conditional variance minus the signed leading form. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

private theorem covariance_integrable_of_bound {S T E : Type}
    [MeasurableSpace S] [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure S) [IsProbabilityMeasure μ]
    (π : Kernel S T) [IsMarkovKernel π] (f g : T → E)
    (B : ℝ) (hB : 0 ≤ B) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hb : ∀ z, ‖f z‖ ≤ B ∧ ‖g z‖ ≤ B) :
    Integrable (fun v => spinContractedCovariance (π v) f g) μ := by
  let F := fun v => ∫ q, f q ∂π v
  let G := fun v => ∫ q, g q ∂π v
  have hF : StronglyMeasurable F := hf.integral_kernel
  have hG : StronglyMeasurable G := hg.integral_kernel
  have hm : StronglyMeasurable (fun v => spinContractedCovariance (π v) f g) := by
    have h₁ : StronglyMeasurable (fun z : S × T => f z.2 - F z.1) :=
      (hf.comp_measurable measurable_snd).sub (hF.comp_measurable measurable_fst)
    have h₂ : StronglyMeasurable (fun z : S × T => g z.2 - G z.1) :=
      (hg.comp_measurable measurable_snd).sub (hG.comp_measurable measurable_fst)
    have h₃ : StronglyMeasurable (fun z : S × T =>
        inner ℝ (f z.2 - F z.1) (g z.2 - G z.1)) := h₁.inner h₂
    exact h₃.integral_kernel_prod_right'
  have hFB (v) : ‖F v‖ ≤ B :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun q => (hb q).1)).trans_eq (by simp)
  have hGB (v) : ‖G v‖ ≤ B :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun q => (hb q).2)).trans_eq (by simp)
  refine (integrable_const (4*B^2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  unfold spinContractedCovariance
  refine (norm_integral_le_of_norm_le_const (C := 4*B^2) ?_).trans_eq (by simp)
  refine ae_of_all _ fun q => ?_
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h₁ := (norm_sub_le (f q) (F v)).trans (by linarith [(hb q).1,hFB v] : _ ≤ 2*B)
  have h₂ := (norm_sub_le (g q) (G v)).trans (by linarith [(hb q).2,hGB v] : _ ≤ 2*B)
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The covariance of a signed sum commutes with fibre averaging and the
degree-one identification. -/
theorem spin_covariance_sum {S T : Type} [MeasurableSpace S] [MeasurableSpace T] {n : ℕ}
    (μ : Measure S) [IsProbabilityMeasure μ] (π : Kernel S T) [IsMarkovKernel π]
    (u : Lattice →₀ ℝ) (F : Lattice → T → Tensor n 1) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x ∈ u.support, StronglyMeasurable (F x))
    (hb : ∀ x ∈ u.support, ∀ q, ‖F x q‖ ≤ B) :
    (∫ s, spinContractedCovariance (π s) (fun q => u.sum (fun x a => a • F x q))
      (fun q => u.sum (fun x a => a • F x q)) ∂μ) =
      u.sum (fun x a => u.sum (fun y b => a*b*
        (∫ s, spinContractedCovariance (π s) (fun q => spinRankOne (F x q))
          (fun q => spinRankOne (F y q)) ∂μ))) := by
  have hfi (v : S) (x : Lattice) (hx : x ∈ u.support) : MemLp (F x) 2 (π v) :=
    MemLp.of_bound (hf x hx).aestronglyMeasurable B (ae_of_all _ (hb x hx))
  have hIso (x : Lattice) (hx : x ∈ u.support) (y : Lattice) (hy : y ∈ u.support) (v : S) :
      spinContractedCovariance (π v) (fun q => spinRankOne (F x q))
        (fun q => spinRankOne (F y q)) = spinContractedCovariance (π v) (F x) (F y) := by
    simp_rw [rankOne_eq_iso]
    exact covariance_isometry (π v) (rankOneIso n).toLinearIsometry _ _
      ((hfi v x hx).integrable (by norm_num)) ((hfi v y hy).integrable (by norm_num))
  have he (v : S) := covariance_finset_sum (π v) u.support u F (hfi v)
  simp only [Finsupp.sum]
  simp_rw [he]
  have hI (x : Lattice) (hx : x ∈ u.support) (y : Lattice) (hy : y ∈ u.support) :
      Integrable (fun s => u x*u y*spinContractedCovariance (π s) (F x) (F y)) μ :=
    (covariance_integrable_of_bound μ π (F x) (F y) B hB (hf x hx) (hf y hy)
      (fun q => ⟨hb x hx q,hb y hy q⟩)).const_mul _
  rw [integral_finsetSum _ (fun x hx => integrable_finsetSum _ (fun y hy => hI x hx y hy))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_finsetSum _ (fun y hy => hI x hx y hy)]
  apply Finset.sum_congr rfl
  intro y hy
  simp_rw [hIso x hx y hy]
  rw [integral_const_mul]

end SigmaModel.SpinSameAncestor
