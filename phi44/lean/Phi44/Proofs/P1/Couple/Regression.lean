module

public import Phi44.Proofs.P1.Couple.FiniteGaussian
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Covariance
import Mathlib.Probability.Independence.Basic

/-!
# Gaussian covariance and carry through a backward link

The centred Gaussian observation chain and the adjoint carry at
paper lines 3283, 3297 and 3303–3307.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Phi44.Proofs

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
private theorem measurable_dot (v : X → ℝ) : Measurable (fun z => v ⬝ᵥ z) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

omit [DecidableEq X] in
private theorem field_measure_eq_of_dot {μ ν : Measure (X → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : X → ℝ, μ.map (fun z => w ⬝ᵥ z) = ν.map (fun z => w ⬝ᵥ z)) :
    μ = ν := by
  let e : (X → ℝ) → EuclideanSpace ℝ X := WithLp.toLp 2
  have he : Measurable e := by dsimp [e]; fun_prop
  have hback : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := by fun_prop
  have hex : μ.map e = ν.map e := by
    apply Measure.ext_of_charFun
    funext w
    rw [charFun_map_eq_charFun_map_inner_one he.aemeasurable,
      charFun_map_eq_charFun_map_inner_one he.aemeasurable]
    have hw : (fun z => ⟪e z, w⟫) = fun z => WithLp.ofLp w ⬝ᵥ z := by
      funext z
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, e]
    rw [hw, h]
  have hpush := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ)) hex
  rw [Measure.map_map hback he, Measure.map_map hback he] at hpush
  change μ.map id = ν.map id at hpush
  simpa only [Measure.map_id] using hpush

private theorem centredGaussian_prob (B : Matrix X X ℝ) :
    IsProbabilityMeasure (centredGaussian B) := by
  unfold centredGaussian
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Independent centred Gaussian upper field and residual produce the
centred Gaussian with the sum of the two propagated covariances. -/
public theorem coupling_gaussian_backward_law (A : Matrix X Y ℝ)
    (D : Matrix Y Y ℝ) (S C : Matrix X X ℝ) (hD : D.PosSemidef) (hS : S.PosSemidef)
    (hC : C.PosSemidef) (hEq : C = S + (A * D) * Aᵀ) :
    ((centredGaussian D).prod (centredGaussian S)).map
      (fun p => p.2 + A *ᵥ p.1) = centredGaussian C := by
  have hPD := centredGaussian_prob D
  have hPS := centredGaussian_prob S
  have hPC := centredGaussian_prob C
  let P := (centredGaussian D).prod (centredGaussian S)
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let a := fun p : (Y → ℝ) × (X → ℝ) => p.2 + A *ᵥ p.1
  have ha : Measurable a := measurable_snd.add
    ((Measurable.of_eval fun i => Finset.measurable_sum _ fun j _ =>
      (measurable_const (a := A i j)).mul (measurable_pi_apply j)).comp measurable_fst)
  have hPa : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 hP
  apply field_measure_eq_of_dot
  intro w
  let l := fun y : Y → ℝ => (Aᵀ *ᵥ w) ⬝ᵥ y
  let r := fun z : X → ℝ => w ⬝ᵥ z
  have hl : Measurable l := measurable_dot _
  have hr : Measurable r := measurable_dot _
  have hlaw : HasLaw (fun p : (Y → ℝ) × (X → ℝ) => l p.1)
      (gaussianReal 0 ((Aᵀ *ᵥ w) ⬝ᵥ (D *ᵥ (Aᵀ *ᵥ w))).toNNReal) P := by
    refine ⟨(hl.comp measurable_fst).aemeasurable, ?_⟩
    change P.map (l ∘ Prod.fst) = _
    rw [← Measure.map_map hl measurable_fst,
      show P.map Prod.fst = centredGaussian D from Measure.fst_prod]
    exact centredGaussian_dotProduct D hD _
  have hraw : HasLaw (fun p : (Y → ℝ) × (X → ℝ) => r p.2)
      (gaussianReal 0 (w ⬝ᵥ (S *ᵥ w)).toNNReal) P := by
    refine ⟨(hr.comp measurable_snd).aemeasurable, ?_⟩
    change P.map (r ∘ Prod.snd) = _
    rw [← Measure.map_map hr measurable_snd,
      show P.map Prod.snd = centredGaussian S from Measure.snd_prod]
    exact centredGaussian_dotProduct S hS _
  have hsum : (fun z => w ⬝ᵥ z) ∘ a =
      (fun p : (Y → ℝ) × (X → ℝ) => l p.1) + (fun p => r p.2) := by
    funext p
    change w ⬝ᵥ (p.2 + A *ᵥ p.1) = (Aᵀ *ᵥ w) ⬝ᵥ p.1 + w ⬝ᵥ p.2
    rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, add_comm]
  have hquad : w ⬝ᵥ (C *ᵥ w) = (Aᵀ *ᵥ w) ⬝ᵥ (D *ᵥ (Aᵀ *ᵥ w)) + w ⬝ᵥ (S *ᵥ w) := by
    rw [hEq, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w A, Matrix.mulVec_transpose, add_comm]
  change (P.map a).map (fun z => w ⬝ᵥ z) = _
  rw [Measure.map_map hr ha, hsum,
    gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hl hr) hlaw hraw,
    centredGaussian_dotProduct C hC w, hquad, zero_add]
  have hd : 0 ≤ (Aᵀ *ᵥ w) ⬝ᵥ (D *ᵥ (Aᵀ *ᵥ w)) := by
    simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg (Aᵀ *ᵥ w)
  have hs : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg w
  rw [Real.toNNReal_add hd hs]

/-- In a standard-noise observation, the adjoint regression transports the
precision-weighted test vector as in the recursion for `e.carry`. -/
public theorem coupling_standard_carry {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (C : Matrix X X ℝ) (T : Matrix Y X ℝ) (hC : C.PosDef)
    (u : X → ℝ) :
    let D := T * C * Tᵀ + 1
    let A := (C⁻¹ + Tᵀ * T)⁻¹ * Tᵀ
    Aᵀ *ᵥ (C⁻¹ *ᵥ u) = D⁻¹ *ᵥ (T *ᵥ u) := by
  intro D A
  obtain ⟨_, hD, _, hA⟩ := gaussianObservationCovariance X Y C T hC
  change A = C * Tᵀ * D⁻¹ at hA
  have hCs : Cᵀ = C := hC.isHermitian.isSymm
  have hDs : (D⁻¹)ᵀ = D⁻¹ := hD.inv.isHermitian.isSymm
  rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCs, hDs,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_right C T ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)]

end Phi44.Proofs
