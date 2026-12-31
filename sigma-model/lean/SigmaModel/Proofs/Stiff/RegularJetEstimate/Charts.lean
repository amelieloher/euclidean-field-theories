module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleSecond
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Gaussian
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Envelopes
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.EvenTaylor
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus
import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# `RegularJetEstimate`: rotations at the pole and derivatives along lines

P2:L2709–2713. The rotation which carries the pole to a nearby unit vector acts on tangent
vectors by the local transport; a reflection through the pole negates the tangent coordinates;
and the first derivatives of the chart and of a normalized average along a line.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred Filter
open scoped Topology

namespace SigmaModel.RegularJetEstimate

variable {d : ℕ}

/-- The pole as a vector. -/
@[expose] noncomputable def pole (d : ℕ) : Amb (d+1) := (poleSpin d : Amb (d+1))

theorem norm_pole : ‖pole d‖ = 1 := norm_poleSpin

theorem pole_ne_zero : pole d ≠ 0 := by
  intro h
  have h1 := norm_pole (d := d)
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem inner_pole_embed (a : Amb d) : inner ℝ (pole d) (poleEmbed d a) = 0 := by
  change inner ℝ (EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)) (poleEmbed d a) = 0
  rw [EuclideanSpace.inner_single_left]
  simp

theorem driftChart_eq_pole (a : Amb d) :
    driftChart a = Real.sqrt (1 - ‖a‖^2) • pole d + poleEmbed d a := driftChart_eq a

theorem norm_driftChart {a : Amb d} (ha : ‖a‖ ≤ 1) : ‖driftChart a‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  have h : ‖driftChart a‖^2 = 1 := by
    rw [driftChart_eq_pole, norm_add_sq_real, real_inner_smul_left, inner_pole_embed, norm_smul,
      norm_pole, mul_one, (poleEmbed d).norm_map, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1]
    ring
  nlinarith [norm_nonneg (driftChart a)]

theorem norm_driftChart_sub_sq (a : Amb d) :
    ‖driftChart a - pole d‖^2 = (Real.sqrt (1 - ‖a‖^2) - 1)^2 + ‖a‖^2 := by
  have h : driftChart a - pole d =
      (Real.sqrt (1 - ‖a‖^2) - 1) • pole d + poleEmbed d a := by
    rw [driftChart_eq_pole, sub_smul, one_smul]
    abel
  rw [h, norm_add_sq_real, real_inner_smul_left, inner_pole_embed, norm_smul, norm_pole, mul_one,
    (poleEmbed d).norm_map, Real.norm_eq_abs, sq_abs]
  ring

theorem le_norm_driftChart_sub (a : Amb d) : ‖a‖ ≤ ‖driftChart a - pole d‖ := by
  have h := norm_driftChart_sub_sq a
  nlinarith [norm_nonneg a, norm_nonneg (driftChart a - pole d),
    sq_nonneg (Real.sqrt (1 - ‖a‖^2) - 1)]

theorem norm_driftChart_sub_le {a : Amb d} (ha : ‖a‖ ≤ 1) :
    ‖driftChart a - pole d‖ ≤ 2 * ‖a‖ := by
  have h := norm_driftChart_sub_sq a
  have h0 := norm_nonneg a
  have h1 : 0 ≤ 1 - ‖a‖^2 := by nlinarith
  have h2 := Real.sq_sqrt h1
  have h3 := Real.sqrt_nonneg (1 - ‖a‖^2)
  have h4 : Real.sqrt (1 - ‖a‖^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have h5 : 1 - Real.sqrt (1 - ‖a‖^2) ≤ ‖a‖ := by nlinarith
  have h6 : (Real.sqrt (1 - ‖a‖^2) - 1)^2 ≤ ‖a‖^2 := by
    nlinarith
  nlinarith [norm_nonneg (driftChart a - pole d)]

theorem continuous_driftChart : Continuous (driftChart (d := d)) := by
  rw [show driftChart (d := d) = fun a => Real.sqrt (1 - ‖a‖^2) • pole d + poleEmbed d a from
    funext driftChart_eq_pole]
  exact (((continuous_const.sub (continuous_norm.pow 2)).sqrt).smul continuous_const).add
    (poleEmbed d).continuous

/-! ### The reflection through the pole -/

/-- The reflection which fixes the pole and negates the tangent space. -/
@[expose] noncomputable def flip (d : ℕ) : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1) :=
  (ℝ ∙ pole d).reflection

theorem flip_pole : flip d (pole d) = pole d :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)

theorem flip_embed (a : Amb d) : flip d (poleEmbed d a) = -poleEmbed d a :=
  Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_pole_embed a))

theorem flip_driftChart (a : Amb d) : flip d (driftChart a) = driftChart (-a) := by
  rw [driftChart_eq_pole, driftChart_eq_pole, map_add, map_smul, flip_pole, flip_embed,
    norm_neg, map_neg]

theorem hat_flip (w : Amb (d+1)) : hat (flip d w) = flip d (hat w) := by
  rw [hat, hat, (flip d).norm_map, map_smul]

/-! ### The rotation at the pole -/

/-- The rotation carrying the pole to `T`, as a composition of two reflections. -/
@[expose] noncomputable def poleRot (d : ℕ) (T : Amb (d+1)) : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1) :=
  ((ℝ ∙ pole d)ᗮ.reflection).trans ((ℝ ∙ (pole d + T))ᗮ.reflection)

theorem reflection_hyperplane_apply (n w : Amb (d+1)) :
    (ℝ ∙ n)ᗮ.reflection w = w - (2 * (inner ℝ n w / ‖n‖^2)) • n := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  module

theorem norm_pole_add_sq {T : Amb (d+1)} (hT : ‖T‖ = 1) :
    ‖pole d + T‖^2 = 2 * (1 + inner ℝ (pole d) T) := by
  rw [norm_add_sq_real, norm_pole, hT]
  ring

theorem poleRot_pole {T : Amb (d+1)} (hT : ‖T‖ = 1) (h : 1 + inner ℝ (pole d) T ≠ 0) :
    poleRot d T (pole d) = T := by
  have h1 : (ℝ ∙ pole d)ᗮ.reflection (pole d) = -pole d :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  change (ℝ ∙ (pole d + T))ᗮ.reflection ((ℝ ∙ pole d)ᗮ.reflection (pole d)) = T
  rw [h1, reflection_hyperplane_apply, norm_pole_add_sq hT, inner_neg_right, inner_add_left,
    real_inner_self_eq_norm_sq, norm_pole, real_inner_comm (pole d) T]
  have h2 : 2 * (-((1:ℝ)^2 + inner ℝ (pole d) T) / (2 * (1 + inner ℝ (pole d) T))) = -1 := by
    field_simp
  rw [h2]
  module

theorem poleRot_tangent {T a : Amb (d+1)} (hT : ‖T‖ = 1) (h : 1 + inner ℝ (pole d) T ≠ 0)
    (ha : inner ℝ (pole d) a = 0) : poleRot d T a = transport (pole d) T a := by
  have h1 : (ℝ ∙ pole d)ᗮ.reflection a = a :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ha)
  change (ℝ ∙ (pole d + T))ᗮ.reflection ((ℝ ∙ pole d)ᗮ.reflection a) = _
  rw [h1, reflection_hyperplane_apply, norm_pole_add_sq hT, inner_add_left, ha, zero_add]
  unfold transport
  congr 2
  field_simp

theorem poleRot_driftChart {T : Amb (d+1)} (hT : ‖T‖ = 1) (h : 1 + inner ℝ (pole d) T ≠ 0)
    (a : Amb d) : poleRot d T (driftChart a) =
      Real.sqrt (1 - ‖a‖^2) • T + transport (pole d) T (poleEmbed d a) := by
  rw [driftChart_eq_pole, map_add, map_smul, poleRot_pole hT h,
    poleRot_tangent hT h (inner_pole_embed a)]

theorem transport_flip (T v : Amb (d+1)) :
    transport (pole d) (flip d T) (flip d v) = flip d (transport (pole d) T v) := by
  have h1 : inner ℝ (pole d) (flip d T) = inner ℝ (pole d) T := by
    conv_lhs => rw [← flip_pole (d := d)]
    exact (flip d).inner_map_map _ _
  unfold transport
  rw [map_sub, map_smul, map_add, flip_pole, h1, (flip d).inner_map_map]

/-! ### Derivatives along lines -/

theorem hasDerivAt_driftChart_line (a : Amb d) :
    HasDerivAt (fun r : ℝ => driftChart (r • a)) (poleEmbed d a) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => 1 - ‖r • a‖^2) 0 0 := by
    have h2 : HasDerivAt (fun r : ℝ => r • a) a 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const a
    have h3 := (h2.norm_sq).const_sub 1
    simpa using h3
  have h4 : HasDerivAt (fun r : ℝ => Real.sqrt (1 - ‖r • a‖^2)) 0 0 := by
    have h5 := h1.sqrt (by simp)
    simpa using h5
  have h6 : HasDerivAt (fun r : ℝ => poleEmbed d (r • a)) (poleEmbed d a) 0 := by
    have h7 : HasDerivAt (fun r : ℝ => r • poleEmbed d a) (poleEmbed d a) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (poleEmbed d a)
    exact h7.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => map_smul _ _ _)
  have h := (h4.smul_const (pole d)).add h6
  rw [zero_smul, zero_add] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => driftChart_eq_pole _)

theorem driftChart_line_zero (a : Amb d) : driftChart ((0:ℝ) • a) = pole d := by
  rw [zero_smul]
  exact driftChart_zero

/-- An average of the chart with weights of sum one is the pole at zero. -/
theorem sum_driftChart_zero {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∑ i, c i = 1)
    (a : ι → Amb d) : ∑ i, c i • driftChart ((0:ℝ) • a i) = pole d := by
  simp only [driftChart_line_zero, ← Finset.sum_smul, hc, one_smul]

/-- The normalized average moves in the direction of the average of the directions. -/
theorem hasDerivAt_hat_average {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∑ i, c i = 1)
    (a : ι → Amb d) :
    HasDerivAt (fun r : ℝ => hat (∑ i, c i • driftChart (r • a i)))
      (poleEmbed d (∑ i, c i • a i)) 0 := by
  set m := fun r : ℝ => ∑ i, c i • driftChart (r • a i) with hm
  have h1 : HasDerivAt m (poleEmbed d (∑ i, c i • a i)) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_driftChart_line (a i)).const_smul (c i)
    refine h.congr_deriv ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  have hm0 : m 0 = pole d := sum_driftChart_zero c hc a
  have h2 : HasDerivAt (fun r => ‖m r‖) 0 0 := by
    have h3 := h1.norm_sq
    rw [hm0, inner_pole_embed, mul_zero] at h3
    have h4 := h3.sqrt (by rw [hm0, norm_pole]; norm_num)
    rw [zero_div] at h4
    exact h4.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (Real.sqrt_sq (norm_nonneg _)).symm)
  have h5 : HasDerivAt (fun r => ‖m r‖⁻¹) 0 0 := by
    have h6 := h2.fun_inv (by rw [hm0, norm_pole]; norm_num)
    simpa using h6
  have h := h5.smul h1
  rw [hm0, norm_pole, inv_one, one_smul, zero_smul, add_zero] at h
  exact h

theorem contDiffAt_hat_average {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ι → ℝ) (hc : ∑ i, c i = 1) (a : ι → E →L[ℝ] Amb d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => hat (∑ i, c i • driftChart (a i p))) 0 := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => ∑ i, c i • driftChart (a i p)) 0 := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.const_smul _ ?_
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d)) (a i 0) :=
      contDiffAt_driftChart (by simp)
    exact h2.comp 0 (a i).contDiff.contDiffAt
  have h0 : (∑ i, c i • driftChart (a i 0)) = pole d := by
    simp only [map_zero]
    have := sum_driftChart_zero c hc (fun _ => (0 : Amb d))
    simpa only [smul_zero] using this
  have h3 : ∑ i, c i • driftChart (a i 0) ≠ 0 := h0 ▸ pole_ne_zero
  exact ContDiffAt.comp (g := hat) (f := fun p => ∑ i, c i • driftChart (a i p)) 0
    (CompactMinimumTools.hat_contDiffAt h3) h1

end SigmaModel.RegularJetEstimate
