module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Growth
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-!
# The derivative of a Gaussian mean along a curve of covariances

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). For a standard Gaussian vector `w` and a differentiable matrix function `B_t` the derivative of
`∫ u_t(h + B_t w)` is `∫ (∂_t u_t + ∑ (Ḃ_t B_tᵀ)(x,y) ∂_x∂_y u_t)(h + B_t w)` (`hasDerivAt_mean`): the derivative is taken under the integral, and one integration by parts removes the
factor `Ḃ_t w`. The functions `u_t` need only the growth of `Small`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Topology

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

variable {X : Type*} [Fintype X]

/-- The linear form `v ↦ ∑ a(x) v(x)`. -/
@[expose] noncomputable def form (a : X → ℝ) : (X → ℝ) →L[ℝ] ℝ := ∑ x, a x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)

@[simp] theorem form_apply (a v : X → ℝ) : form a v = ∑ x, a x * v x := by
  simp [form, _root_.sum_apply]

theorem norm_form_le (a : X → ℝ) : ‖form a‖ ≤ ∑ x, |a x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [form_apply, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v x) (abs_nonneg _)

theorem continuous_form {Y : Type*} [TopologicalSpace Y] {a : X → Y → ℝ} (h : ∀ x, Continuous (a x)) : Continuous fun y => form fun x => a x y := by
  unfold form
  exact continuous_finsetSum _ fun x _ => (h x).smul continuous_const

theorem continuous_shift (k : X → ℝ) (B : Matrix X X ℝ) : Continuous fun w : X → ℝ => k + B *ᵥ w :=
  continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)

theorem MatBdd.const (B : Matrix X X ℝ) : ∃ M, MatBdd (univ : Set Unit) (fun _ => B) M :=
  matBdd_of_entries fun x y => ⟨|B x y|, fun _ _ => le_rfl⟩

/-- The gradient of a Gaussian mean is the mean of the gradient. -/
theorem hasFDerivAt_mean {G : (X → ℝ) → ℝ} {G₁ : X → (X → ℝ) → ℝ} (h₁ : ∀ k, HasFDerivAt G (form fun x => G₁ x k) k) (hc : ∀ x, Continuous (G₁ x))
    (hG : Small (univ : Set Unit) fun _ => G) (hG₁ : ∀ x, Small (univ : Set Unit) fun _ => G₁ x) (B : Matrix X X ℝ) (k : X → ℝ) :
    HasFDerivAt (fun k => ∫ w, G (k + B *ᵥ w) ∂stdG X) (form fun x => ∫ w, G₁ x (k + B *ᵥ w) ∂stdG X) k := by
  obtain ⟨M, hB⟩ := MatBdd.const B
  have cG : Continuous G := continuous_iff_continuousAt.2 fun k => (h₁ k).continuousAt
  obtain ⟨g, hg, hb⟩ := ((Small.sum Finset.univ fun x _ => (hG₁ x).abs).shift hB (‖k‖ + 1)).bound
  have hmem (k' : X → ℝ) (hk : k' ∈ Metric.ball k 1) : ‖k'‖ ≤ ‖k‖ + 1 := by
    have h := norm_le_norm_add_norm_sub' k' k
    rw [Metric.mem_ball, dist_eq_norm] at hk
    linarith
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := stdG X) (F := fun k w => G (k + B *ᵥ w)) (F' := fun k w => form fun x => G₁ x (k + B *ᵥ w)) (bound := g)
    (Metric.ball_mem_nhds k one_pos) (Eventually.of_forall fun k' => (cG.comp (continuous_shift k' B)).aestronglyMeasurable)
    (hG.integrable_shift (t := ()) hB (mem_univ _) cG.measurable k) (continuous_form fun x => (hc x).comp (continuous_shift k B)).aestronglyMeasurable
    (ae_of_all _ fun w k' hk => (norm_form_le _).trans ((le_abs_self _).trans (hb ((), k') ⟨mem_univ _, hmem k' hk⟩ w))) hg
    (ae_of_all _ fun w k' _ => (hasFDerivAt_comp_add_right (f := G) (B *ᵥ w)).2 (h₁ (k' + B *ᵥ w)))
  refine h.congr_fderiv ?_
  have hi (x : X) : Integrable (fun w => G₁ x (k + B *ᵥ w)) (stdG X) := (hG₁ x).integrable_shift (t := ()) hB (mem_univ _) (hc x).measurable k
  unfold form
  rw [integral_finsetSum _ fun x _ => (hi x).smul_const _]
  exact Finset.sum_congr rfl fun x _ => integral_smul_const _ _

/-- One integration by parts: the factor `B'w` becomes a derivative. -/
private theorem integral_mulVec_mul [DecidableEq X] {G : (X → ℝ) → ℝ} {G₁ : X → (X → ℝ) → ℝ} (h₁ : ∀ k, HasFDerivAt G (form fun y => G₁ y k) k) (hc : ∀ x, Continuous (G₁ x))
    (hG : Small (univ : Set Unit) fun _ => G) (hG₁ : ∀ x, Small (univ : Set Unit) fun _ => G₁ x) (B B' : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    ∫ w, G (h + B *ᵥ w) * (B' *ᵥ w) x ∂stdG X = ∑ y, (B' * Bᵀ) x y * ∫ w, G₁ y (h + B *ᵥ w) ∂stdG X := by
  obtain ⟨M, hB⟩ := MatBdd.const B
  have cG : Continuous G := continuous_iff_continuousAt.2 fun k => (h₁ k).continuousAt
  have hS : Small (univ : Set Unit) fun _ w => G (h + B *ᵥ w) := (hG.shift hB ‖h‖).comp (fun _ => ((), h)) fun _ _ => ⟨mem_univ _, le_rfl⟩
  have hi₁ (y : X) : Integrable (fun w => G₁ y (h + B *ᵥ w)) (stdG X) := (hG₁ y).integrable_shift (t := ()) hB (mem_univ _) (hc y).measurable h
  have hi (z : X) : Integrable (fun w => w z * G (h + B *ᵥ w)) (stdG X) :=
    ((Small.coord z).mul hS).integrable (t := ()) (mem_univ _) ((continuous_apply z).mul (cG.comp (continuous_shift h B))).aestronglyMeasurable
  have hd (w : X → ℝ) : HasFDerivAt (fun w => G (h + B *ᵥ w)) ((form fun y => G₁ y (h + B *ᵥ w)).comp (Matrix.toLin' B).toContinuousLinearMap) w :=
    (h₁ _).comp w (((Matrix.toLin' B).toContinuousLinearMap.hasFDerivAt (x := w)).const_add h)
  have hdz (w : X → ℝ) (z : X) : fderiv ℝ (fun w => G (h + B *ᵥ w)) w (Pi.single z 1) = ∑ y, B y z * G₁ y (h + B *ᵥ w) := by
    rw [(hd w).fderiv]
    simp [mul_comm]
  have hp (z : X) : ∫ w, w z * G (h + B *ᵥ w) ∂stdG X = ∑ y, B y z * ∫ w, G₁ y (h + B *ᵥ w) ∂stdG X := by
    have h := stdG_byParts (Pi.single z 1) (fun w => G (h + B *ᵥ w)) (fun w => (hd w).differentiableAt) (hS.integrable (t := ()) (mem_univ _) (cG.comp (continuous_shift h B)).aestronglyMeasurable)
      (by simpa only [single_one_dotProduct] using hi z) (by simp only [hdz]; exact integrable_finsetSum _ fun y _ => (hi₁ y).const_mul _)
    simp only [single_one_dotProduct, hdz] at h
    rw [h, integral_finsetSum _ fun y _ => (hi₁ y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  have e : (fun w => G (h + B *ᵥ w) * (B' *ᵥ w) x) = fun w => ∑ z, B' x z * (w z * G (h + B *ᵥ w)) := by
    funext w
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, integral_finsetSum _ fun z _ => (hi z).const_mul _]
  simp only [integral_const_mul, hp, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The formula of Itô for a Gaussian mean.** -/
theorem hasDerivAt_mean [DecidableEq X] {I : Set ℝ} (hI : IsOpen I) {u u' : ℝ → (X → ℝ) → ℝ} {u₁ : X → ℝ → (X → ℝ) → ℝ} {u₂ : X → X → ℝ → (X → ℝ) → ℝ}
    (d : ∀ t ∈ I, ∀ k, HasDerivAt (fun t => u t k) (u' t k) t) (d₁ : ∀ t ∈ I, ∀ k, HasFDerivAt (u t) (form fun x => u₁ x t k) k)
    (d₂ : ∀ x, ∀ t ∈ I, ∀ k, HasFDerivAt (u₁ x t) (form fun y => u₂ x y t k) k) (c : ContinuousOn (Function.uncurry u') (I ×ˢ univ))
    (c₁ : ∀ x, ContinuousOn (Function.uncurry (u₁ x)) (I ×ˢ univ)) (c₂ : ∀ x y, ∀ t ∈ I, Continuous (u₂ x y t)) (s : Small I u) (s' : Small I u') (s₁ : ∀ x, Small I (u₁ x))
    (s₂ : ∀ x y, Small I (u₂ x y)) {B B' : ℝ → Matrix X X ℝ} (hB : ∀ t ∈ I, ∀ x y, HasDerivAt (fun t => B t x y) (B' t x y) t) {M M' : ℝ} (bB : MatBdd I B M)
    (bB' : MatBdd I B' M') (h : X → ℝ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => ∫ w, u t (h + B t *ᵥ w) ∂stdG X)
      (∫ w, u' t (h + B t *ᵥ w) ∂stdG X + ∑ x, ∑ y, (B' t * (B t)ᵀ) x y * ∫ w, u₂ x y t (h + B t *ᵥ w) ∂stdG X) t := by
  have hN (t : ℝ) (ht : t ∈ I) (k : X → ℝ) : I ×ˢ univ ∈ 𝓝 (t, k) := prod_mem_nhds (hI.mem_nhds ht) univ_mem
  have cu (t : ℝ) (ht : t ∈ I) : Continuous (u t) := continuous_iff_continuousAt.2 fun k => (d₁ t ht k).continuousAt
  have cu' (t : ℝ) (ht : t ∈ I) : Continuous (u' t) :=
    continuousOn_univ.1 (c.comp (f := fun k : X → ℝ => (t, k)) (by fun_prop) fun k _ => ⟨ht, mem_univ _⟩)
  have cu₁ (x : X) (t : ℝ) (ht : t ∈ I) : Continuous (u₁ x t) :=
    continuousOn_univ.1 ((c₁ x).comp (f := fun k : X → ℝ => (t, k)) (by fun_prop) fun k _ => ⟨ht, mem_univ _⟩)
  -- the derivative for one value of the noise
  have hpt (w : X → ℝ) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun t => u t (h + B t *ᵥ w)) (u' t (h + B t *ᵥ w) + ∑ x, u₁ x t (h + B t *ᵥ w) * (B' t *ᵥ w) x) t := by
    have hz : HasDerivAt (fun t => h + B t *ᵥ w) (B' t *ᵥ w) t := by
      refine HasDerivAt.const_add h (hasDerivAt_pi.2 fun x => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun y _ => (hB t ht x y).mul_const _
    have hs := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, h + B t *ᵥ w)) (f := u) (f₁ := fun t k => u' t k • (1 : ℝ →L[ℝ] ℝ))
      (f₂ := fun t k => form fun x => u₁ x t k) (by
        filter_upwards [hN t ht (h + B t *ᵥ w)] with p hp using (d p.1 hp.1 p.2).hasFDerivAt.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry])) (by
        filter_upwards [hN t ht (h + B t *ᵥ w)] with p hp using d₁ p.1 hp.1 p.2)
      (by
        have h1 : ContinuousAt (Function.uncurry u') (t, h + B t *ᵥ w) := c.continuousAt (hN t ht _)
        exact h1.smul tendsto_const_nhds)
      (by
        have h1 (x : X) : ContinuousAt (Function.uncurry (u₁ x)) (t, h + B t *ᵥ w) := (c₁ x).continuousAt (hN t ht _)
        exact tendsto_finsetSum _ fun x _ => (h1 x).smul tendsto_const_nhds)
    have hc := hs.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hz)
    refine hc.congr_deriv ?_
    simp [Function.HasUncurry.uncurry]
  -- the bound
  obtain ⟨g, hg, hb⟩ : ∃ g : (X → ℝ) → ℝ, Integrable g (stdG X) ∧ ∀ t ∈ I, ∀ w,
      |u' t (h + B t *ᵥ w) + ∑ x, u₁ x t (h + B t *ᵥ w) * (B' t *ᵥ w) x| ≤ g w := by
    have hp {v : ℝ → (X → ℝ) → ℝ} (hv : Small I v) : Small I fun t w => v t (h + B t *ᵥ w) := (hv.shift bB ‖h‖).comp (fun t => (t, h)) fun t ht => ⟨ht, le_rfl⟩
    have hw (x : X) : Small I fun t w => (B' t *ᵥ w) x := ((Small.const M').mul Small.norm).of_le fun t ht w => by
      rw [abs_mul, abs_norm, abs_of_nonneg bB'.1]
      exact (norm_le_pi_norm (B' t *ᵥ w) x).trans (bB'.2 t ht w)
    exact ((hp s').add (Small.sum Finset.univ fun x _ => (hp (s₁ x)).mul (hw x))).bound
  have hm (t : ℝ) (ht : t ∈ I) : Continuous fun w => u' t (h + B t *ᵥ w) + ∑ x, u₁ x t (h + B t *ᵥ w) * (B' t *ᵥ w) x := by
    refine ((cu' t ht).comp (continuous_shift h (B t))).add (continuous_finsetSum _ fun x _ => ((cu₁ x t ht).comp (continuous_shift h (B t))).mul ?_)
    exact (continuous_apply x).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdG X) (F := fun t w => u t (h + B t *ᵥ w)) (bound := g) (hI.mem_nhds ht)
    (by filter_upwards [hI.mem_nhds ht] with t ht using ((cu t ht).comp (continuous_shift h (B t))).aestronglyMeasurable)
    (s.integrable_shift bB ht (cu t ht).measurable h) (hm t ht).aestronglyMeasurable (ae_of_all _ fun w t ht => hb t ht w) hg (ae_of_all _ fun w t ht => hpt w t ht)).2
  refine hD.congr_deriv ?_
  have h1 {v : ℝ → (X → ℝ) → ℝ} (hv : Small I v) : Small (univ : Set Unit) fun _ => v t := hv.comp (fun _ => t) fun _ _ => ht
  have hi' := s'.integrable_shift bB ht (cu' t ht).measurable h
  have hi (x : X) : Integrable (fun w => u₁ x t (h + B t *ᵥ w) * (B' t *ᵥ w) x) (stdG X) := by
    have hS : Small I fun t w => u₁ x t (h + B t *ᵥ w) := ((s₁ x).shift bB ‖h‖).comp (fun t => (t, h)) fun t ht => ⟨ht, le_rfl⟩
    have hw : Small I fun t w => (B' t *ᵥ w) x := ((Small.const M').mul Small.norm).of_le fun t ht w => by
      rw [abs_mul, abs_norm, abs_of_nonneg bB'.1]
      exact (norm_le_pi_norm (B' t *ᵥ w) x).trans (bB'.2 t ht w)
    exact (hS.mul hw).integrable ht (((cu₁ x t ht).comp (continuous_shift h (B t))).mul
      ((continuous_apply x).comp (Continuous.matrix_mulVec continuous_const continuous_id))).aestronglyMeasurable
  rw [integral_add hi' (integrable_finsetSum _ fun x _ => hi x), integral_finsetSum _ fun x _ => hi x]
  congr 1
  exact Finset.sum_congr rfl fun x _ => integral_mulVec_mul (d₂ x t ht) (fun y => c₂ x y t ht) (h1 (s₁ x)) (fun y => h1 (s₂ x y)) (B t) (B' t) h x

end Phi44Eps.Proofs.Scale
