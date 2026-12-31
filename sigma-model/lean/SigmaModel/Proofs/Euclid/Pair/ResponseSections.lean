module

public import SigmaModel.Proofs.Euclid.Pair.ResponseMoment
public import SigmaModel.Proofs.Euclid.Propagator.Bound
public import SigmaModel.Proofs.Euclid.Inverse.Hessian

/-!
# Time-section response comparison
P2:L2579–2586. The Duhamel integral contributes t exp(-γt/2).
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
  [MeasurableSpace Ω] {d : ℕ}

omit [DecidableEq ι] [PseudoMetricSpace ι] in
private theorem measurable_vecMul {A : Type*} [MeasurableSpace A]
    {f : A → EuclidCoords ι d} {G : A → Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ}
    (hf : Measurable f) (hG : Measurable G) : Measurable (fun z => f z ᵥ* G z) := by
  apply Measurable.of_eval
  intro c
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.measurable_sum _ fun e _ =>
    ((measurable_pi_apply e).comp hf).mul
      ((measurable_pi_apply c).comp ((measurable_pi_apply e).comp hG))

omit [PseudoMetricSpace ι] in
private theorem hessian_diff_measurable {A : Type*} [MeasurableSpace A]
    {γ : ℝ} {W V : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ)
    {X Y : A → EuclidCoords ι d} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun q => (euclidHess V (Y q) - euclidHess W (X q) :
      Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)) := by
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro e
  exact ((hV.continuous_hess c e).measurable.comp hY).sub
    ((hW.continuous_hess c e).measurable.comp hX)

omit [PseudoMetricSpace ι] in
private theorem diff_block_norm_swap {γ : ℝ} {W V : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ)
    (u v : EuclidCoords ι d) (x y : ι) :
    ‖(WithLp.toLp 2 (fun kl : Fin d × Fin d =>
        euclidHess V v (y,kl.1) (x,kl.2) - euclidHess W u (y,kl.1) (x,kl.2)) :
        EuclideanSpace ℝ (Fin d × Fin d))‖ =
      ‖euclidHessianBlock V v x y - euclidHessianBlock W u x y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fintype.sum_prod_type, euclidHessianBlock, WithLp.ofLp_sub]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [EuclidInverse.hess_symm hV.2.1 v (y,j) (x,i),
    EuclidInverse.hess_symm hW.2.1 u (y,j) (x,i)]
  rfl

/-- Data for the pathwise response, and the exact marginal moments needed by
the time-section estimate. -/
structure ResponseData (μ : Measure Ω) (p : ℝ≥0) (γ a M : ℝ) where
  W : EuclidCoords ι d → ℝ
  V : EuclidCoords ι d → ℝ
  B : ι → ι → ℝ
  C : ι → ι → ℝ
  hW : EuclidPotential W γ
  hV : EuclidPotential V γ
  hB : EuclidRange W B a M
  hC : EuclidRange V C a M
  X : Ω → ℝ → EuclidCoords ι d
  Y : Ω → ℝ → EuclidCoords ι d
  hmX : Measurable (Function.uncurry X)
  hmY : Measurable (Function.uncurry Y)
  hc : ∀ ξ, Continuous (X ξ) ∧ Continuous (Y ξ)
  G : EuclidPropagator Ω ι d
  H : EuclidPropagator Ω ι d
  hG : G.IsSolution W X
  hH : H.IsSolution V Y
  f : Ω → ℝ → EuclidCoords ι d
  h : Ω → ℝ → EuclidCoords ι d
  hmf : Measurable (Function.uncurry f)
  hmh : Measurable (Function.uncurry h)
  source : ι → ℝ
  difference : ι → ℝ
  hessian : ι → ι → ℝ
  hsource : ∀ t ≥ 0, ∀ k, MemLp (fun ξ => euclidSite (f ξ t) k)
      ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => euclidSite (f ξ t) k) ((2*p : ℝ≥0) : ℝ≥0∞) μ = source k
  hdifference : ∀ t ≥ 0, ∀ y, MemLp (fun ξ => euclidSite (h ξ t - f ξ t) y)
      (p : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => euclidSite (h ξ t - f ξ t) y) (p : ℝ≥0∞) μ = difference y
  hhessian : ∀ t ≥ 0, ∀ y z, MemLp (fun ξ =>
      euclidHessianBlock V (Y ξ t) y z - euclidHessianBlock W (X ξ t) y z)
      ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => euclidHessianBlock V (Y ξ t) y z - euclidHessianBlock W (X ξ t) y z)
      ((2*p : ℝ≥0) : ℝ≥0∞) μ = hessian y z

variable {μ : Measure Ω} {p : ℝ≥0} {γ a M : ℝ}
  (Q : ResponseData (ι := ι) (d := d) μ p γ a M)

def ResponseData.spatial (_Q : ResponseData (ι := ι) (d := d) μ p γ a M)
    (x y : ι) : ℝ := Real.exp (-euclidRate γ a M * dist x y)

def ResponseData.sourceBudget (x : ι) : ℝ := ∑ y, Q.spatial x y * Q.difference y

def ResponseData.hessianBudget (x : ι) : ℝ :=
  ∑ y, ∑ z, ∑ k, Q.spatial x y * Q.spatial z k * Q.hessian y z * Q.source k

@[expose] def ResponseData.response (ξ : Ω) (t : ℝ) (x : ι) : EuclideanSpace ℝ (Fin d) :=
  euclidSite (Q.h ξ t ᵥ* Q.H ξ t 0 - Q.f ξ t ᵥ* Q.G ξ t 0) x

def ResponseData.insertion (ξ : Ω) (t r : ℝ) (x : ι) : EuclideanSpace ℝ (Fin d) :=
  euclidSite (Q.f ξ t ᵥ* Q.H ξ t r ᵥ*
    (euclidHess Q.V (Q.Y ξ r) - euclidHess Q.W (Q.X ξ r)) ᵥ* Q.G ξ r 0) x

theorem ResponseData.response_measurable (x : ι) :
    Measurable (fun z : Ω × ℝ => Q.response z.1 z.2 x) := by
  unfold ResponseData.response
  apply (site_continuous x).measurable.comp
  apply Measurable.sub
  · exact measurable_vecMul Q.hmh
      (Q.hH.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  · exact measurable_vecMul Q.hmf
      (Q.hG.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

theorem ResponseData.insertion_measurable (t : ℝ) (x : ι) :
    Measurable (fun z : Ω × ℝ => Q.insertion z.1 t z.2 x) := by
  unfold ResponseData.insertion
  apply (site_continuous x).measurable.comp
  apply measurable_vecMul
  · apply measurable_vecMul
    · exact measurable_vecMul
        (Q.hmf.comp (measurable_fst.prodMk measurable_const))
        (Q.hH.1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    · exact hessian_diff_measurable Q.hW Q.hV Q.hmX Q.hmY
  · exact Q.hG.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem ResponseData.budget_nonneg (x : ι) :
    0 ≤ Q.sourceBudget x ∧ 0 ≤ Q.hessianBudget x := by
  have hd y : 0 ≤ Q.difference y := (Q.hdifference 0 le_rfl y).2 ▸ lpNorm_nonneg
  have hs y : 0 ≤ Q.source y := (Q.hsource 0 le_rfl y).2 ▸ lpNorm_nonneg
  have hh y z : 0 ≤ Q.hessian y z := (Q.hhessian 0 le_rfl y z).2 ▸ lpNorm_nonneg
  exact ⟨sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _) (hd y),
    sum_nonneg fun y _ => sum_nonneg fun z _ => sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (hh y z)) (hs k)⟩

private theorem exp_split (t : ℝ) (x y : ι) :
    Real.exp (-γ * t / 2 - euclidRate γ a M * dist y x) =
      Real.exp (-γ*t/2) * Q.spatial x y := by
  rw [dist_comm y x, sub_eq_add_neg, Real.exp_add]
  simp only [ResponseData.spatial, neg_mul]

private theorem difference_term_lp (hp : 2 ≤ p) (x : ι) (t : ℝ) (ht : 0 ≤ t) :
    MemLp (fun ξ => euclidSite ((Q.h ξ t - Q.f ξ t) ᵥ* Q.H ξ t 0) x)
      (p : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => euclidSite ((Q.h ξ t - Q.f ξ t) ᵥ* Q.H ξ t 0) x)
      (p : ℝ≥0∞) μ ≤ Real.exp (-γ*t/2) * Q.sourceBudget x := by
  let L (y : ι) := Real.exp (-γ*t/2 - euclidRate γ a M * dist y x)
  have hh := weighted_sum_lp ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)
    (fun y ξ => euclidSite (Q.h ξ t - Q.f ξ t) y)
    (fun y => (Q.hdifference t ht y).1) L (fun y => Real.exp_nonneg _)
  have hm : Measurable (fun ξ => euclidSite ((Q.h ξ t - Q.f ξ t) ᵥ* Q.H ξ t 0) x) :=
    (site_continuous x).measurable.comp (measurable_vecMul
      ((Q.hmh.sub Q.hmf).comp (measurable_id.prodMk measurable_const))
      (Q.hH.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))))
  have hbound (ξ : Ω) :
      ‖euclidSite ((Q.h ξ t - Q.f ξ t) ᵥ* Q.H ξ t 0) x‖ ≤
        ∑ y, L y * ‖euclidSite (Q.h ξ t - Q.f ξ t) y‖ := by
    exact vecMul_site_le (Q.H ξ t 0)
      (fun y z => Real.exp (-γ*t/2-euclidRate γ a M*dist y z))
      (fun _ _ => Real.exp_nonneg _)
      (by simpa only [sub_zero] using (EuclidPropagatorBound.proof d γ a M
        Q.V Q.C Q.Y Q.H Q.hV Q.hC Q.hH ξ 0 t ht))
      _ x
  refine ⟨hh.1.of_le hm.aestronglyMeasurable (.of_forall fun ξ =>
    (hbound ξ).trans (le_abs_self _)), (lpNorm_mono_real hh.1 hbound).trans ?_⟩
  refine hh.2.trans_eq ?_
  simp_rw [(Q.hdifference t ht _).2, L, exp_split Q t x]
  simp only [ResponseData.sourceBudget, mul_sum, mul_assoc]

private def ResponseData.insertionWeight (_Q : ResponseData (ι := ι) (d := d) μ p γ a M)
    (x : ι) (t r : ℝ) (i : ι × ι × ι) : ℝ :=
  Real.exp (-γ*r/2-euclidRate γ a M*dist i.1 x) *
    Real.exp (-γ*(t-r)/2-euclidRate γ a M*dist i.2.2 i.2.1)

private def ResponseData.insertionMajorant (x : ι) (t r : ℝ) (i : ι × ι × ι) (ξ : Ω) : ℝ :=
  Q.insertionWeight x t r i *
    ‖euclidHessianBlock Q.V (Q.Y ξ r) i.1 i.2.1 -
      euclidHessianBlock Q.W (Q.X ξ r) i.1 i.2.1‖ *
    ‖euclidSite (Q.f ξ t) i.2.2‖

private def ResponseData.insertionCoeff (x : ι) (t r : ℝ) (i : ι × ι × ι) : ℝ :=
  Q.insertionWeight x t r i * (Q.hessian i.1 i.2.1 * Q.source i.2.2)

private theorem insertion_point_le (x : ι) (t r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) (ξ : Ω) :
    ‖Q.insertion ξ t r x‖ ≤ ∑ i, Q.insertionMajorant x t r i ξ := by
  let L (y z : ι) := Real.exp (-γ*r/2-euclidRate γ a M*dist y z)
  let K (y z : ι) := Real.exp (-γ*(t-r)/2-euclidRate γ a M*dist y z)
  unfold ResponseData.insertion
  have hh := triple_vecMul_bound (Q.G ξ r 0) (Q.H ξ t r)
    (euclidHess Q.V (Q.Y ξ r) - euclidHess Q.W (Q.X ξ r)) L K
    (fun _ _ => Real.exp_nonneg _) (fun _ _ => Real.exp_nonneg _)
    (by simpa only [L,sub_zero] using (EuclidPropagatorBound.proof d γ a M
      Q.W Q.B Q.X Q.G Q.hW Q.hB Q.hG ξ 0 r hr))
    (EuclidPropagatorBound.proof d γ a M Q.V Q.C Q.Y Q.H Q.hV Q.hC Q.hH ξ r t hrt)
    (Q.f ξ t) x
  refine hh.trans_eq ?_
  simp only [Fintype.sum_prod_type,ResponseData.insertionMajorant,ResponseData.insertionWeight]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro k _
  exact congrArg (fun R => L y x * K k z * R * ‖euclidSite (Q.f ξ t) k‖)
    (diff_block_norm_swap Q.hW Q.hV (Q.X ξ r) (Q.Y ξ r) y z)

private theorem insertion_product_lp (hp : 2 ≤ p) (x : ι) (t r : ℝ)
    (hr : 0 ≤ r) (hrt : r ≤ t) (i : ι × ι × ι) :
    MemLp (Q.insertionMajorant x t r i) (p : ℝ≥0∞) μ ∧
      lpNorm (Q.insertionMajorant x t r i) (p : ℝ≥0∞) μ ≤ Q.insertionCoeff x t r i := by
  have hh := scaled_norm_mul_lp ((by norm_num : (0 : ℝ≥0) < 2).trans_le hp)
    (Q.hhessian r hr i.1 i.2.1).1 (Q.hsource t (hr.trans hrt) i.2.2).1
    (C := Q.insertionWeight x t r i) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  unfold ResponseData.insertionMajorant ResponseData.insertionCoeff
  simpa only [(Q.hhessian r hr i.1 i.2.1).2,
    (Q.hsource t (hr.trans hrt) i.2.2).2] using hh

private theorem insertion_coeff_sum (x : ι) (t r : ℝ) :
    ∑ i, Q.insertionCoeff x t r i = Real.exp (-γ*t/2) * Q.hessianBudget x := by
  simp only [Fintype.sum_prod_type,ResponseData.insertionCoeff,ResponseData.insertionWeight,
    exp_split Q,ResponseData.hessianBudget,mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro k _
  calc
    _ = (Real.exp (-γ*r/2) * Real.exp (-γ*(t-r)/2)) *
        (Q.spatial x y * Q.spatial z k * Q.hessian y z * Q.source k) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -γ*r/2 + -γ*(t-r)/2 = -γ*t/2 by ring]

private theorem insertion_measurable_at (x : ι) (t r : ℝ) :
    Measurable (fun ξ => Q.insertion ξ t r x) := by
  have hmk : Measurable (fun ξ : Ω => (ξ,r)) := measurable_id.prodMk measurable_const
  change Measurable ((fun z : Ω × ℝ => Q.insertion z.1 t z.2 x) ∘
    (fun ξ : Ω => (ξ,r)))
  exact (Q.insertion_measurable t x).comp hmk

private theorem insertion_sum_lp (hp : 2 ≤ p) (x : ι) (t r : ℝ)
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    MemLp (fun ξ => Q.insertion ξ t r x) (p : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => Q.insertion ξ t r x) (p : ℝ≥0∞) μ ≤ ∑ i, Q.insertionCoeff x t r i := by
  exact sum_majorant_lp (μ := μ) (p := p) (f := fun ξ => Q.insertion ξ t r x)
    ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp) (insertion_measurable_at Q x t r).aestronglyMeasurable
    (Q.insertionMajorant x t r) (Q.insertionCoeff x t r)
    (insertion_product_lp Q hp x t r hr hrt) (insertion_point_le Q x t r hr hrt)

private theorem insertion_lp (hp : 2 ≤ p) (x : ι) (t r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    MemLp (fun ξ => Q.insertion ξ t r x) (p : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => Q.insertion ξ t r x) (p : ℝ≥0∞) μ ≤
      Real.exp (-γ*t/2) * Q.hessianBudget x := by
  rw [← insertion_coeff_sum Q x t r]
  exact insertion_sum_lp Q hp x t r hr hrt

/-- Both source and Hessian-difference contributions to the heat response. -/
theorem ResponseData.section_bound [IsFiniteMeasure μ] (hp : 2 ≤ p)
    (x : ι) (t : ℝ) (ht : 0 ≤ t) :
    MemLp (fun ξ => Q.response ξ t x) (p : ℝ≥0∞) μ ∧
    lpNorm (fun ξ => Q.response ξ t x) (p : ℝ≥0∞) μ ≤
      Real.exp (-γ*t/2) * Q.sourceBudget x +
        t * Real.exp (-γ*t/2) * Q.hessianBudget x := by
  let ν := volume.restrict (Set.Ioc (0 : ℝ) t)
  let g : ℝ → ℝ := fun _ => Real.exp (-γ*t/2) * Q.hessianBudget x
  have hg : ∀ᵐ r ∂ν, MemLp (fun ξ => Q.insertion ξ t r x) (p : ℝ≥0∞) μ ∧
      lpNorm (fun ξ => Q.insertion ξ t r x) (p : ℝ≥0∞) μ ≤ g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact insertion_lp Q hp x t r hr.1.le hr.2
  have hgn : ∀ᵐ r ∂ν, 0 ≤ g r :=
    .of_forall fun _ => mul_nonneg (Real.exp_nonneg _) (Q.budget_nonneg x).2
  have hI := integral_lpNorm_le ((by norm_num : (1 : ℝ≥0) < 2).trans_le hp)
    (Q.insertion_measurable t x).stronglyMeasurable
    (show Integrable g ν from integrable_const _) hgn hg
  have hD := difference_term_lp Q hp x t ht
  let R (ξ : Ω) := euclidSite ((Q.h ξ t - Q.f ξ t) ᵥ* Q.H ξ t 0) x
  have he : (fun ξ => Q.response ξ t x) =
      R - (fun ξ => ∫ r, Q.insertion ξ t r x ∂ν) := by
    funext ξ
    rw [Pi.sub_apply, ← intervalIntegral.integral_of_le ht]
    have hs := source_duhamel Q.hW Q.hV Q.hc Q.hG Q.hH ξ t ht (Q.f ξ t) x
    calc
      _ = R ξ + euclidSite (Q.f ξ t ᵥ* Q.H ξ t 0 - Q.f ξ t ᵥ* Q.G ξ t 0) x := by
        unfold ResponseData.response R
        simp only [Matrix.sub_vecMul, site_sub]
        abel
      _ = _ := by
        rw [hs]
        rfl
  rw [he]
  have hp' : (1 : ℝ≥0∞) ≤ p := by
    exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)
  refine ⟨hD.1.sub hI.1, (lpNorm_sub_le hD.1 hp').trans ?_⟩
  refine add_le_add hD.2 (hI.2.trans_eq ?_)
  rw [← intervalIntegral.integral_of_le ht]
  simp [g, mul_assoc, mul_left_comm]

/-- Express the integrated budgets using the common spatial inverse kernel. -/
theorem ResponseData.budget_kernel_eq (x : ι) :
    (2/γ) * Q.sourceBudget x + (2/γ)^2 * Q.hessianBudget x =
      (∑ y, euclidKernel γ a M x y * Q.difference y) +
        ∑ y, ∑ z, ∑ k, euclidKernel γ a M x y * euclidKernel γ a M z k *
          Q.hessian y z * Q.source k := by
  unfold ResponseData.sourceBudget ResponseData.hessianBudget ResponseData.spatial
  simp only [euclidKernel, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro y _
    ring
  · apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro k _
    ring

end

end SigmaModel.EuclidPair



