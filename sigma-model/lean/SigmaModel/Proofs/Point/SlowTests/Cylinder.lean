module

public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Model.Closable.Rotation
import all SigmaModel.Proofs.Model.Closable.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Cylinder gradient transport and graph representatives for PointSlowTests, L7392.
The finite-support integrability argument adapts this repository's
`SigmaModel/Proofs/Model/Closable/Core.lean`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointSlow

open ModelClosable Bg

variable {ι κ : Type*} {n : ℕ}

theorem grad_off (F : LocalFun ι n) (q : Config ι n) {x : ι}
    (hx : x ∉ F.sites) : F.grad q x = 0 := by
  ext i
  simp [LocalFun.grad, LocalFun.ambGrad, hx]

open Classical in
/-- A one-site rotation curve, also for an infinite site set. -/
noncomputable def turn (q : Config ι n) (x : ι) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (t : ℝ) : Config ι n :=
  fun y => if y = x then rotSpin (rotationExpIso A hA t) (q y) else q y

theorem turn_deriv (F : LocalFun ι n) (q : Config ι n) (x : ι)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    HasDerivAt (fun t => F.val (turn q x A hA t)) (localRot F q x A) 0 := by
  classical
  have h : HasDerivAt (fun t : ℝ => fun y : F.sites =>
      (turn q x A hA t y : Amb n))
      (fun y : F.sites => if (y : ι) = x then A (q y) else 0) 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    by_cases hy : (y : ι) = x
    · simpa [turn, hy, rotSpin, rotationExpIso_apply, rotationExp_zero] using
        hasDerivAt_rotationExp_apply A 0 (q y : Amb n)
    · simpa [turn, hy] using hasDerivAt_const (0 : ℝ) (q y : Amb n)
  have hz : (fun y : F.sites => (turn q x A hA 0 y : Amb n)) =
      fun y : F.sites => (q y : Amb n) := by
    funext y
    by_cases hy : (y : ι) = x <;>
      simp [turn, hy, rotSpin, rotationExpIso_apply, rotationExp_zero]
  have hd := (F.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h
  rw [hz] at hd
  have he : (fun y : F.sites => if (y : ι) = x then A (q y) else 0) =
      fun y : F.sites => if (y : ι) = x then A (q x) else 0 := by
    funext y
    by_cases hy : (y : ι) = x <;> simp [hy]
  rw [he] at hd
  rw [localRot.eq_def, localDir.eq_def]
  exact hd

/-- A cylindrical pullback along a map injective on its support transports the gradient. -/
theorem grad_pull (F : LocalFun ι n) (G : LocalFun κ n) (e : ι → κ)
    (he : Set.InjOn e (F.sites : Set ι)) (b : ℂ)
    (hv : ∀ q, G.val q = F.val (q ∘ e) - b)
    (q : Config κ n) (x : ι) (hx : x ∈ F.sites) :
    G.grad q (e x) = F.grad (q ∘ e) x := by
  classical
  ext i
  rw [grad_eq_sum_rot, grad_eq_sum_rot]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let A := axisRot j i
  let hA := axisRot_skew j i
  have hG := turn_deriv G q (e x) A hA
  have hF := (turn_deriv F (q ∘ e) x A hA).sub_const b
  apply hG.unique
  convert hF using 1
  funext t
  rw [hv]
  congr 1
  apply congrArg F.toFun
  funext y
  have hy : e (y : ι) = e x ↔ (y : ι) = x :=
    ⟨fun h => he y.2 hx h, fun h => congrArg e h⟩
  simp [turn, Function.comp_apply, hy]

section Pair

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable (μ : Measure (Config ι n)) [IsFiniteMeasure μ]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem val_memLp (F : LocalFun ι n) : MemLp F.val 2 μ :=
  (continuous_val F).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Smooth cylinders have square-integrable gradients under any finite law. -/
theorem grad_memLp (F : LocalFun ι n) :
    MemLp (fun z : Config ι n × ι => F.grad z.1 z.2) 2 (μ.prod Measure.count) := by
  classical
  let S : Set (Config ι n × ι) := Set.univ ×ˢ (F.sites : Set ι)
  have hS : MeasurableSet S := MeasurableSet.univ.prod F.sites.measurableSet
  have hmass : (μ.prod Measure.count) S < ∞ := by
    rw [show S = Set.univ ×ˢ (F.sites : Set ι) from rfl, Measure.prod_prod,
      Measure.count_apply_finset]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.natCast_lt_top _)
  let : IsFiniteMeasure ((μ.prod Measure.count).restrict S) := ⟨by simpa using hmass⟩
  have hmeas : Measurable (fun p : Config ι n × ι => F.grad p.1 p.2) :=
    measurable_from_prod_countable_left fun x => (continuous_grad F x).measurable
  have hc : Continuous (fun q : Config ι n => ∑ x ∈ F.sites, ‖F.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (continuous_grad F x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hB (q : Config ι n) (x : ι) : ‖F.grad q x‖ ≤ |C| := by
    by_cases hx : x ∈ F.sites
    · exact (Finset.single_le_sum (fun y _ => norm_nonneg (F.grad q y)) hx).trans
        ((le_abs_self _).trans ((hC q trivial).trans (le_abs_self _)))
    · simp [grad_off F q hx]
  have hLp := MemLp.of_bound
    (μ := (μ.prod Measure.count).restrict S) (p := 2)
    hmeas.aestronglyMeasurable |C| (.of_forall fun p => hB p.1 p.2)
  have hInd : MemLp (S.indicator fun p : Config ι n × ι => F.grad p.1 p.2) 2
      (μ.prod Measure.count) := (memLp_indicator_iff_restrict hS).2 hLp
  refine (memLp_congr_ae (.of_forall fun p => ?_)).mp hInd
  by_cases hp : p.2 ∈ F.sites
  · exact Set.indicator_of_mem (show p ∈ S from ⟨trivial, hp⟩) _
  · rw [Set.indicator_of_notMem (show p ∉ S from fun h => hp h.2), grad_off F _ hp]

/-- The cylinder pair is a member of the closed gradient graph. -/
noncomputable def cylinderPair (F : LocalFun ι n) :
    WithLp 2 (FunL2 μ × FormL2 μ) :=
  WithLp.toLp 2 ((val_memLp μ F).toLp _, (grad_memLp μ F).toLp _)

theorem cylinderPair_mem (F : LocalFun ι n) : cylinderPair μ F ∈ gradGraph μ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨F, (val_memLp μ F).coeFn_toLp, (grad_memLp μ F).coeFn_toLp⟩)

theorem cylinderPair_val (F : LocalFun ι n) :
    (cylinderPair μ F).fst =ᵐ[μ] F.val :=
  (val_memLp μ F).coeFn_toLp

theorem cylinderPair_grad (F : LocalFun ι n) :
    (cylinderPair μ F).snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2 :=
  (grad_memLp μ F).coeFn_toLp

theorem cylinderPair_energy (F : LocalFun ι n) :
    ‖(cylinderPair μ F).snd‖ ^ 2 = ∫ q, ∑ x ∈ F.sites, ‖F.grad q x‖ ^ 2 ∂μ := by
  classical
  let d := (cylinderPair μ F).snd
  have hnorm : ‖d‖ ^ 2 = ∫ z, ‖d z‖ ^ 2 ∂(μ.prod Measure.count) := by
    rw [← real_inner_self_eq_norm_sq]
    rw [L2.inner_def]
    simp
  rw [hnorm, integral_congr_ae ((cylinderPair_grad μ F).mono fun _ h => by rw [h])]
  let U : Config ι n × ι → ℝ := fun z => ‖F.grad z.1 z.2‖ ^ 2
  have hi : Integrable U (μ.prod Measure.count) :=
    (memLp_two_iff_integrable_sq_norm (grad_memLp μ F).aestronglyMeasurable).mp
      (grad_memLp μ F)
  change ∫ z, U z ∂(μ.prod Measure.count) = _
  rw [integral_prod_symm _ hi, integral_countable hi.integral_prod_right]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [tsum_eq_sum (s := F.sites)]
  · exact (integral_finsetSum _ fun x _ =>
      Measure.ae_count_iff.mp hi.prod_left_ae x).symm
  · intro x hx
    simp [U, grad_off F _ hx]

end Pair

end SigmaModel.PointSlow
