import Words
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Finite-volume Poincaré inequality in unit link mobility.
The proof integrates directional derivatives along Haar translates.
No uniformity as the number of links tends to infinity is intended.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter MeasureTheory Lattice Wilson RG
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {m : Side}

/-- C¹ tests specified in the global frame of left increments. -/
structure Test (G : Gauge) (m : Side) where
  f : Config G m → ℝ
  d : Config G m → Tangent G m
  cont : Continuous f
  first : Continuous d
  along (X : Config G m) (A : Tangent G m) :
    HasDerivAt (fun t : ℝ => f (stepExp (t • A) * X)) ⟪d X,A⟫_ℝ 0

attribute [fun_prop] Test.cont Test.first

theorem Test.shift (P : Test G m) (X : Config G m) (A : Tangent G m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.f (stepExp (s • A)*X))
      ⟪P.d (stepExp (t • A)*X),A⟫_ℝ t := by
  have hh := P.along (stepExp (t • A)*X) A
  rw [← sub_self t] at hh
  have ht := hh.scomp (h:=fun s => s-t) t ((hasDerivAt_id' t).sub_const t)
  rw [one_smul] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards with s
  change P.f (stepExp (s • A)*X) = P.f (stepExp ((s-t) • A)*(stepExp (t • A)*X))
  rw [← mul_assoc,← step_add,sub_add_cancel]

lemma integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma jensen {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (h2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have h := integral_mono ((hf.const_mul (2*c)).sub (integrable_const (c^2))) h2
    (fun x => show 2*c*f x-c^2 ≤ f x ^2 by nlinarith [sq_nonneg (f x-c)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,
    integral_const] at h
  simp only [probReal_univ,one_smul] at h
  change 2*c*c-c^2 ≤ _ at h
  exact le_trans (show c^2 ≤ 2*c*c-c^2 by linarith) h

private abbrev time : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private instance : IsProbabilityMeasure time := by
  constructor
  simp [time,Real.volume_Ioc]

private lemma along (P : Test G m) (X : Config G m) (A : Tangent G m) (ha : ‖A‖ ≤ 1) :
    (P.f (stepExp A*X)-P.f X)^2 ≤ ∫ t : ℝ, ‖P.d (stepExp (t • A) * X)‖^2 ∂time := by
  let D (t : ℝ) := P.d (stepExp (t • A)*X)
  let F (t : ℝ) := ⟪D t,A⟫_ℝ
  have hD : Continuous D := by unfold D; fun_prop
  have hF : Continuous F := hD.inner continuous_const
  have e : ∫ t, F t ∂time = P.f (stepExp A*X)-P.f X := by
    rw [time,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => P.shift X A t)
        (hF.intervalIntegrable 0 1)]
    simp
  rw [← e]
  refine (jensen hF.integrableOn_Ioc (hF.pow 2).integrableOn_Ioc).trans
    (integral_mono (hF.pow 2).integrableOn_Ioc (hD.norm.pow 2).integrableOn_Ioc ?_)
  intro t
  change F t ^ 2 ≤ ‖D t‖^2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (D t) A).trans
    (mul_le_of_le_one_right (norm_nonneg _) ha)) 2

def energy₁ (μ : Measure (Config G m)) (P : Test G m) :=
  ∫ X, ‖P.d X‖^2 ∂μ

def motion (P : Test G m) (U : Config G m) :=
  ∫ X, (P.f (U*X)-P.f X)^2 ∂prior G m

private lemma unit_move (P : Test G m) (A : Tangent G m) (ha : ‖A‖ ≤ 1) :
    motion P (stepExp A) ≤ energy₁ (prior G m) P := by
  haveI : (prior G m).IsMulLeftInvariant := by unfold prior; infer_instance
  let f (X : Config G m) (t : ℝ) := ‖P.d (stepExp (t • A)*X)‖^2
  have h : Integrable (Function.uncurry f) ((prior G m).prod time) := by
    have hc : Continuous (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
    obtain ⟨C,hC⟩ := (isCompact_range (P.first.norm.pow 2).norm).bddAbove
    exact Integrable.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun _ => hC ⟨_,rfl⟩)
  refine (integral_mono (integrable (by fun_prop)) h.integral_prod_left
    (fun X => along P X A ha)).trans ?_
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap h]
  have swap (t : ℝ) : ∫ X, f X t ∂prior G m = energy₁ (prior G m) P :=
    integral_mul_left_eq_self (μ:=prior G m) (fun X => ‖P.d X‖^2) (stepExp (t • A))
  simp only [swap,integral_const,probReal_univ,one_smul,le_refl]

private def cost : ℕ → ℝ
  | 0 => 0
  | k+1 => 2+2*cost k

private lemma cost_nonneg (k : ℕ) : 0 ≤ cost k := by
  induction k with
  | zero => rw [cost]
  | succ k ih => rw [cost]; positivity

private lemma successive (P : Test G m) (U V : Config G m) :
    motion P (U*V) ≤ 2*motion P U + 2*motion P V := by
  haveI : (prior G m).IsMulLeftInvariant := by unfold prior; infer_instance
  let g (U X : Config G m) := (P.f (U*X)-P.f X)^2
  have hg (U : Config G m) : Continuous (g U) := by unfold g; fun_prop
  have he : motion P U = ∫ X, g U (V*X) ∂prior G m :=
    (integral_mul_left_eq_self (μ:=prior G m) (g U) V).symm
  have hi : Integrable (fun X => g U (V*X)) (prior G m) :=
    integrable ((hg U).comp (continuous_const.mul continuous_id))
  have hj : Integrable (g V) (prior G m) := integrable (hg V)
  change motion P (U*V) ≤ 2*motion P U + 2*∫ X, g V X ∂prior G m
  rw [he,← integral_const_mul,← integral_const_mul,
      ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono (integrable (hg _))
    ((hi.const_mul _).add (hj.const_mul _)) ?_
  intro X
  change g (U*V) X ≤ 2*g U (V*X)+2*g V X
  unfold g
  rw [mul_assoc]
  nlinarith [sq_nonneg (P.f (U*(V*X))-2*P.f (V*X)+P.f X)]

private lemma chain (P : Test G m) (k : ℕ) (U : Config G m) (h : U ∈ reach G m k) :
    motion P U ≤ cost k * energy₁ (prior G m) P := by
  induction k generalizing U with
  | zero =>
    have : U = 1 := h
    simp [this,motion,cost]
  | succ k ih =>
    obtain ⟨A,hA,V,hV,rfl⟩ := h
    rw [cost]
    exact (successive P _ _).trans (by linarith [unit_move P A hA,ih _ hV])

theorem poincare [PreconnectedSpace G.El] (m : Side) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Test G m,
      ∫ X, (P.f X - ∫ Y, P.f Y ∂prior G m)^2 ∂prior G m ≤ C * energy₁ (prior G m) P := by
  haveI : (prior G m).IsMulRightInvariant := by unfold prior; infer_instance
  obtain ⟨k,hk⟩ := finite_steps (G:=G) m
  refine ⟨cost k,cost_nonneg k,fun P => ?_⟩
  let μ := prior G m
  let g (U X : Config G m) := (P.f (U*X)-P.f X)^2
  have h : Integrable (Function.uncurry g) (μ.prod μ) :=
    integrable (by unfold g Function.uncurry; fun_prop)
  have he (X : Config G m) : (P.f X - ∫ Y, P.f Y ∂μ)^2 ≤ ∫ U, g U X ∂μ := by
    have hc : Continuous (fun U => P.f (U*X)-P.f X) := by fun_prop
    have hi : Integrable (fun U => P.f (U*X)) μ := integrable (by fun_prop)
    have hh := jensen (μ:=μ) (integrable hc) (integrable (hc.pow 2))
    rw [integral_sub hi (integrable_const _),integral_mul_right_eq_self,integral_const,
        probReal_univ,one_smul,sub_sq_comm] at hh
    exact hh
  refine (integral_mono (integrable (by fun_prop)) h.integral_prod_right he).trans ?_
  simp only [Function.uncurry_apply_pair]
  rw [← integral_integral_swap h]
  have est := integral_mono h.integral_prod_left
    (integrable_const (cost k * energy₁ μ P)) (fun U => chain P k U (hk U))
  simpa only [integral_const,probReal_univ,one_smul,Function.uncurry_apply_pair] using est

#print axioms poincare

end YM.HS.Weak
