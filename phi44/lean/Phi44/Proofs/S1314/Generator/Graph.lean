module

public import Phi44.Proofs.S1314.Generator.Cylinder
import Phi44.Proofs.P1.Grad.Adjoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact cutoffs in the closed gradient graph of Lemma 13.2. -/

noncomputable section

open MeasureTheory Filter
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Phi44.Proofs.Generator

private theorem lp_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Field} (f : ℕ → Field → E) (u : Field → E)
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (b : Field → ℝ) (hb : Integrable b μ)
    (hbound : ∀ n φ, ‖f n φ - u φ‖ ^ 2 ≤ b φ)
    (hlim : ∀ φ, Tendsto (fun n => f n φ) atTop (𝓝 (u φ))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hu.toLp u)) := by
  have H := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n φ => ‖f n φ - u φ‖ ^ 2) (f := fun _ => 0) b
    (fun n => ((hf n).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm.pow 2) hb
    (fun n => Eventually.of_forall fun φ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound n φ)
    (Eventually.of_forall fun φ => by
      have ht : Tendsto (fun n => f n φ - u φ) atTop (𝓝 (u φ - u φ)) :=
        (hlim φ).sub tendsto_const_nhds
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using ht.norm.pow 2)
  rw [integral_zero] at H
  have hnorm (n : ℕ) :
      dist ((hf n).toLp (f n)) (hu.toLp u) ^ 2 = ∫ φ, ‖f n φ - u φ‖ ^ 2 ∂μ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hu.toLp u), (hf n).coeFn_toLp, hu.coeFn_toLp]
      with φ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp H
  rw [Real.sqrt_zero] at hsq
  exact hsq.congr fun n => by rw [Function.comp_apply, ← hnorm, Real.sqrt_sq dist_nonneg]

private theorem lp_limit_of_envelope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Field} (f : ℕ → Field → E) (u : Field → E)
    (hf : ∀ n, Continuous (f n)) (hu : Continuous u)
    (b : Field → ℝ) (hb : MemLp b 2 μ)
    (hf_le : ∀ n φ, ‖f n φ‖ ≤ b φ) (hu_le : ∀ φ, ‖u φ‖ ≤ b φ)
    (hlim : ∀ φ, Tendsto (fun n => f n φ) atTop (𝓝 (u φ))) :
    ∃ (hf' : ∀ n, MemLp (f n) 2 μ) (hu' : MemLp u 2 μ),
      Tendsto (fun n => (hf' n).toLp (f n)) atTop (𝓝 (hu'.toLp u)) := by
  have hf' (n : ℕ) := hb.mono' (hf n).aestronglyMeasurable (Eventually.of_forall (hf_le n))
  have hu' := hb.mono' hu.aestronglyMeasurable (Eventually.of_forall hu_le)
  refine ⟨hf', hu', lp_limit f u hf' hu' (fun φ => 4 * (b φ) ^ 2) (hb.integrable_sq.const_mul 4)
    (fun n φ => ?_) hlim⟩
  have h := (norm_sub_le (f n φ) (u φ)).trans (add_le_add (hf_le n φ) (hu_le φ))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

private def bump (n : ℕ) : ContDiffBump (0 : Fin n → ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := by norm_num

private def scale (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

private theorem scale_le (k : ℕ) : scale k ≤ 1 := by
  unfold scale
  rw [inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private def cut {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ) : ℝ :=
  bump n (scale k • z) * f z

private theorem cut_smooth {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (cut f k) := by
  have hscale : ContDiff ℝ ∞ (fun z : Fin n → ℝ => scale k • z) :=
    (scale k • ContinuousLinearMap.id ℝ (Fin n → ℝ)).contDiff
  exact ((bump n).contDiff.comp hscale).mul hf

private theorem cut_compact {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : ℕ) :
    HasCompactSupport (cut f k) :=
  ((bump n).hasCompactSupport.comp_homeomorph
    (Homeomorph.smul (Units.mk0 (scale k) (scale_pos k).ne'))).mul_right

private theorem cut_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ) :
    ‖cut f k z‖ ≤ ‖f z‖ := by
  rw [cut, norm_mul, Real.norm_of_nonneg (bump n).nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump n).le_one

private theorem cut_eventually {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    ∀ᶠ k in atTop, cut f k =ᶠ[𝓝 z] f := by
  have hscale : Tendsto scale atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun k => scale k • z) atTop (𝓝 (0 : Fin n → ℝ)) := by
    simpa only [zero_smul] using hscale.smul_const z
  filter_upwards [hz.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with k hk
  have hc : Continuous (fun y : Fin n → ℝ => scale k • y) :=
    (scale k • ContinuousLinearMap.id ℝ (Fin n → ℝ)).continuous
  have he := ((bump n).eventuallyEq_one_of_mem_ball hk).comp_tendsto (hc.tendsto z)
  exact he.mono fun y hy => by
    change bump n (scale k • y) * f y = f y
    rw [show bump n (scale k • y) = 1 from hy, one_mul]

private theorem cut_norm_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {A : ℝ} (hA : ∀ z, ‖fderiv ℝ f z‖ ≤ A)
    {B : ℝ} (hB : ∀ z, ‖fderiv ℝ (bump n : (Fin n → ℝ) → ℝ) z‖ ≤ B)
    (k : ℕ) (z : Fin n → ℝ) :
    ‖fderiv ℝ (cut f k) z‖ ≤ A + B * ‖f z‖ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := scale k • ContinuousLinearMap.id ℝ _
  have hL : ‖L‖ ≤ 1 := by
    calc
      ‖L‖ = |scale k| * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ := norm_smul _ _
      _ ≤ |scale k| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ ≤ 1 := by rw [mul_one, abs_of_pos (scale_pos k)]; exact scale_le k
  have ha := ((bump n).contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have h := (ha.fun_mul (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (cut f k) z = _ at h
  rw [h]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ A + B * ‖f z‖ := by
      simp only [norm_smul, Function.comp_apply, Real.norm_of_nonneg (bump n).nonneg]
      apply add_le_add
      · exact (mul_le_of_le_one_left (norm_nonneg _) (bump n).le_one).trans (hA z)
      · rw [mul_comm B]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (hB (L z)))

private def embed {n : ℕ} (s : Fin n → Site) : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] Ell2 :=
  ∑ x ∈ Finset.univ.image s,
    (lp.singleContinuousLinearMap ℝ (fun _ : Site => ℝ) 2 x).comp
      (ContinuousLinearMap.apply ℝ ℝ (fun i => if s i = x then 1 else 0))

private theorem embed_apply {n : ℕ} (s : Fin n → Site)
    (f : (Fin n → ℝ) → ℝ) (hf : Differentiable ℝ f) (φ : Field) (x : Site) :
    (embed s (fderiv ℝ f (fun i => φ (s i))) : Site → ℝ) x =
      spinPartial (fun η => f fun i => η (s i)) x φ := by
  classical
  rw [Grad.spinPartial_cylinder_eq s f hf x]
  simp only [embed, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    ContinuousLinearMap.apply_apply]
  by_cases hx : x ∈ Finset.univ.image s
  · rw [Finset.sum_eq_single_of_mem x hx]
    · exact lp.single_apply_self _ _ _
    · intro y _ hne
      exact lp.single_apply_ne _ _ _ hne.symm
  · rw [Finset.sum_eq_zero (fun y hy => lp.single_apply_ne _ _ _ (fun h : x = y => hx (h.symm ▸ hy)))]
    have hz : (fun i => if s i = x then (1 : ℝ) else 0) = 0 := by
      funext i
      have hi : s i ≠ x := fun he => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
      simp only [hi, ite_false, Pi.zero_apply]
    rw [hz, map_zero]

/-- Every cylinder of the generator domain belongs to the closed gradient graph. -/
public theorem cylinder_in_graph {g m : ℝ} {μ : Measure Field} (hμ : IsFreeState g m μ)
    {S : Finset Site} {F : Field → ℝ} (hF : IsBoundedSmoothCylinder F S) :
    ∃ U V, (U, V) ∈ gradGraph μ ∧ (U : Field → ℝ) =ᵐ[μ] F ∧
      ∀ᵐ φ ∂μ, ∀ x, (V φ : Site → ℝ) x = spinPartial F x φ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hF₂ := cylinder_memLp hμ hF
  obtain ⟨n, s, f, _, hf, hbounds, rfl⟩ := hF
  let Q : Field → Fin n → ℝ := fun φ i => φ (s i)
  have hQ : Continuous Q := continuous_pi fun i => continuous_apply (s i)
  let F : Field → ℝ := f ∘ Q
  let Fk : ℕ → Field → ℝ := fun k => cut f k ∘ Q
  let V : Field → Ell2 := fun φ => embed s (fderiv ℝ f (Q φ))
  let Vk : ℕ → Field → Ell2 := fun k φ => embed s (fderiv ℝ (cut f k) (Q φ))
  obtain ⟨A, hA⟩ := hbounds 1 le_rfl
  simp only [norm_iteratedFDeriv_one] at hA
  have hB_smooth : ContDiff ℝ ∞ (bump n : (Fin n → ℝ) → ℝ) := (bump n).contDiff
  have hcB := hB_smooth.continuous_fderiv (by simp)
  have hsB : HasCompactSupport (fderiv ℝ (bump n : (Fin n → ℝ) → ℝ)) :=
    (bump n).hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨B, hB'⟩ := hcB.bounded_above_of_compact_support hsB
  have hconv (φ : Field) : ∀ᶠ k in atTop, Fk k φ = F φ ∧ Vk k φ = V φ := by
    filter_upwards [cut_eventually f (Q φ)] with k hk
    exact ⟨hk.eq_of_nhds, congrArg (embed s) hk.fderiv_eq⟩
  obtain ⟨hFk, hF', hFt⟩ := lp_limit_of_envelope Fk F
    (fun k => (cut_smooth hf k).continuous.comp hQ) (hf.continuous.comp hQ)
    (fun φ => ‖F φ‖) hF₂.norm (fun k φ => cut_le f k (Q φ)) (fun _ => le_rfl)
    (fun φ => tendsto_const_nhds.congr' ((hconv φ).mono fun _ hk => hk.1.symm))
  let b (φ : Field) := ‖embed s‖ * (A + B * ‖F φ‖)
  have hb : MemLp b 2 μ :=
    ((memLp_const A).add (hF₂.norm.const_mul B)).const_mul _
  have hVk_le (k : ℕ) (φ : Field) : ‖Vk k φ‖ ≤ b φ :=
    ((embed s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (cut_norm_fderiv hf hA hB' k (Q φ)) (norm_nonneg _))
  have hV_le (φ : Field) : ‖V φ‖ ≤ b φ := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hconv φ)
    exact (hk k le_rfl).2 ▸ hVk_le k φ
  obtain ⟨hVk, hV, hVt⟩ := lp_limit_of_envelope Vk V
    (fun k => (embed s).continuous.comp (((cut_smooth hf k).continuous_fderiv (by simp)).comp hQ))
    ((embed s).continuous.comp ((hf.continuous_fderiv (by simp)).comp hQ))
    b hb hVk_le hV_le
    (fun φ => tendsto_const_nhds.congr' ((hconv φ).mono fun _ hk => hk.2.symm))
  refine ⟨hF'.toLp F, hV.toLp V, ?_, hF'.coeFn_toLp, ?_⟩
  · apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hFt.prodMk_nhds hVt)
    refine Eventually.of_forall fun k => Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    refine ⟨Fk k, ⟨n, s, cut f k, cut_smooth hf k, cut_compact f k, rfl⟩,
      (hFk k).coeFn_toLp, ?_⟩
    filter_upwards [(hVk k).coeFn_toLp] with φ hφ
    intro x
    rw [hφ]
    exact embed_apply s (cut f k) ((cut_smooth hf k).differentiable (by simp)) φ x
  · filter_upwards [hV.coeFn_toLp] with φ hφ
    intro x
    rw [hφ]
    exact embed_apply s f (hf.differentiable (by simp)) φ x

end Phi44.Proofs.Generator
