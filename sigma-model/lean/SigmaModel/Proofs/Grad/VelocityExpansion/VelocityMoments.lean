module

public import SigmaModel.Proofs.Grad.VelocityExpansion.QuadraticMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moments of the lifted velocity for GradVelocityExpansion
P2:L3361–3370. The derivative part is quadratic in the local scale in the mean.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open GradVelocityPositiveForms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ}

theorem derivative_mean {F : Ω → Amb (d+1)} {r : Ω → Amb d}
    {A B : ℝ} (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hr : MemLp r 2 μ) (hF : MemLp F 2 μ)
    (hm : ‖∫ z, r z ∂μ‖ ≤ A) (he : MomentBound μ 2 (fun z => F z-E (r z)) B) :
    ‖∫ z, F z ∂μ‖ ≤ A+B := by
  have hi := hF.integrable (by norm_num)
  have hj : Integrable (fun z => E (r z)) μ :=
    E.toContinuousLinearMap.integrable_comp (hr.integrable (by norm_num))
  have hsub := norm_integral_le_lp_two he.mem
  rw [integral_sub hi hj, E.integral_comp_comm] at hsub
  have h := norm_sub_le_norm_sub_add_norm_sub (∫ z, F z ∂μ) (E (∫ z, r z ∂μ)) 0
  rw [sub_zero, sub_zero, E.norm_map] at h
  linarith only [h, hsub, he.bound, hm]

/-- The local chart and derivative estimates at one fine site. -/
structure VelocityInputs (μ : Measure Ω) (X : Ω → Amb d)
    (Z q F : Ω → Amb (d+1)) (T u : Amb (d+1)) (k h : Amb (d+1) →L[ℝ] Amb (d+1))
    (l U K : ℝ) : Prop where
  coordinate : MemLp X 2 μ
  linear : MomentBound μ 4 (fun z => q z-T-Z z) (K*l^2)
  quadratic : MomentBound μ 2 (fun z => q z-((1-‖X z‖^2/2) • T+Z z)) (K*l^3)
  ambient : MomentBound μ 4 Z (K*l)
  coordinateMean : ‖∫ z, Z z ∂μ‖ ≤ K*l^3
  derivative : MomentBound μ 4 F (K*l*U)
  derivativeMean : ‖∫ z, F z ∂μ‖ ≤ K*l^2*U
  frame : ‖k-h‖ ≤ K*U
  generator : ‖h‖ ≤ 2*‖u‖
  tangent : ‖k T-u‖ ≤ K*U

omit [IsProbabilityMeasure μ] in
theorem VelocityInputs.norm_frame {X : Ω → Amb d} {Z q F : Ω → Amb (d+1)}
    {T u : Amb (d+1)} {k h : Amb (d+1) →L[ℝ] Amb (d+1)} {l U K : ℝ} (hK : 1 ≤ K)
    (H : VelocityInputs μ X Z q F T u k h l U K) :
    ‖k‖ ≤ (K+2)*(‖u‖+U) := by
  have hU : 0 ≤ U := by
    have h0 := (norm_nonneg _).trans H.frame
    exact nonneg_of_mul_nonneg_right h0 (by linarith)
  have := norm_sub_norm_le k h
  nlinarith only [this, H.generator, H.frame, mul_nonneg (by linarith : 0 ≤ K) (norm_nonneg u), hU]

theorem VelocityInputs.velocity_residual {X : Ω → Amb d} {Z q F : Ω → Amb (d+1)}
    {T u : Amb (d+1)} {k h : Amb (d+1) →L[ℝ] Amb (d+1)} {l U K : ℝ}
    (hK : 1 ≤ K) (hl : 0 ≤ l) (hl1 : l ≤ 1) (hU : l*‖u‖ ≤ U)
    (H : VelocityInputs μ X Z q F T u k h l U K) :
    let v := fun z => k (q z)+F z
    let C := 5*(K+1)^2
    MomentBound μ 4 (fun z => v z-k T-h (Z z)) (C*l*U) ∧
      MomentBound μ 4 (fun z => v z-u) (2*C*U) := by
  intro v C
  have hU0 : 0 ≤ U := (mul_nonneg hl (norm_nonneg _)).trans hU
  have hK0 : 0 ≤ K := by linarith
  have hk := H.norm_frame hK
  have hk' := H.frame
  have hq := H.linear.apply_map k
  have hz := H.ambient.apply_map (k-h)
  have hv : MomentBound μ 4 (fun z => v z-k T-h (Z z)) (C*l*U) := by
    have hh := (hq.add hz (by norm_num)).add H.derivative (by norm_num)
    refine (hh.congr (ae_of_all μ fun z => ?_)).mono ?_
    · change k (q z) + F z - k T - h (Z z) = _
      simp only [map_sub, sub_apply]
      abel
    · have h1 : l^2*(‖u‖+U) ≤ 2*(l*U) := by
        have hh := mul_le_mul_of_nonneg_left hU hl
        have hh' := mul_le_mul_of_nonneg_right hl1 (mul_nonneg hl hU0)
        nlinarith only [hh, hh']
      calc
        _ ≤ (K+2)*(‖u‖+U)*(K*l^2) + K*U*(K*l) + K*l*U := by gcongr
        _ = ((K+2)*K)*(l^2*(‖u‖+U))+(K^2+K)*(l*U) := by ring
        _ ≤ _ := by
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (K+2)*K by positivity)
          have h3 : (2*(K+2)*K+(K^2+K)) ≤ C := by dsimp [C]; nlinarith [sq_nonneg K]
          nlinarith only [h2, mul_le_mul_of_nonneg_right h3 (mul_nonneg hl hU0)]
  refine ⟨hv, ?_⟩
  have hz' := (H.ambient.apply_map h).mono (mul_le_mul_of_nonneg_right H.generator (by positivity))
  have ht := (MomentBound.const (μ := μ) 4 (by norm_num) (k T-u)).mono H.tangent
  have hh := (hv.add hz' (by norm_num)).add ht (by norm_num)
  refine (hh.congr (ae_of_all μ fun z => ?_)).mono ?_
  · abel_nf
  · have hh := mul_le_mul_of_nonneg_right hl1 (show 0 ≤ C*U by dsimp [C]; positivity)
    have hh' := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2*K by positivity)
    have hC : 3*K ≤ C := by dsimp [C]; nlinarith [sq_nonneg K]
    nlinarith only [hh, hh', mul_le_mul_of_nonneg_right hC hU0]

theorem VelocityInputs.velocity_mean {X : Ω → Amb d} {Z q F : Ω → Amb (d+1)}
    {T u : Amb (d+1)} {k h : Amb (d+1) →L[ℝ] Amb (d+1)} {l U K c : ℝ}
    (hK : 1 ≤ K) (hl : 0 ≤ l) (hl1 : l ≤ 1) (hU : l*‖u‖ ≤ U)
    (H : VelocityInputs μ X Z q F T u k h l U K)
    (hc : |(∫ z, ‖X z‖^2 ∂μ)-(d : ℝ)*c| ≤ K*l^3) :
    ‖(∫ z, (k (q z)+F z-k T) ∂μ) + ((d : ℝ)*c/2) • k T‖ ≤
      10*(K+1)^2*l^2*U := by
  let Q := fun z => q z-((1-‖X z‖^2/2) • T+Z z)
  let f := fun z => -(‖X z‖^2/2) • k T
  have hi₁ : Integrable (fun z => k (Q z)) μ :=
    k.integrable_comp (H.quadratic.mem.integrable (by norm_num))
  have hi₂ : Integrable (fun z => k (Z z)) μ :=
    k.integrable_comp ((H.ambient.lower (p := 2) (by norm_num)).mem.integrable (by norm_num))
  have hi₃ : Integrable F μ := (H.derivative.lower (p := 2) (by norm_num)).mem.integrable
    (by norm_num)
  have hXi : Integrable (fun z => ‖X z‖^2) μ := H.coordinate.integrable_norm_pow (by decide)
  have hi₄ : Integrable f μ := (hXi.const_mul (-(1/2 : ℝ))).smul_const (k T) |>.congr
    (ae_of_all μ fun z => by dsimp [f]; congr 1; ring)
  have hi₁₂ : Integrable (fun z => k (Q z)+k (Z z)) μ := hi₁.add hi₂
  have hi₁₂₃ : Integrable (fun z => k (Q z)+k (Z z)+F z) μ := hi₁₂.add hi₃
  have heq : (fun z => k (q z)+F z-k T) = fun z => k (Q z)+k (Z z)+F z+f z := by
    funext z
    dsimp [Q, f]
    simp only [map_sub, map_add, map_smul, sub_smul, one_smul, neg_smul]
    abel
  have hf : (∫ z, f z ∂μ) + ((d : ℝ)*c/2) • k T =
      (((d : ℝ)*c-(∫ z, ‖X z‖^2 ∂μ))/2) • k T := by
    dsimp [f]
    rw [integral_smul_const, ← add_smul]
    have he : (fun z => -(‖X z‖^2/2)) = fun z => -(1/2 : ℝ)*‖X z‖^2 :=
      funext fun z => by ring
    rw [he, integral_const_mul]
    congr 1
    ring
  rw [heq, integral_add hi₁₂₃ hi₄, integral_add hi₁₂ hi₃, integral_add hi₁ hi₂, add_assoc, hf]
  rw [k.integral_comp_comm (H.quadratic.mem.integrable (by norm_num)),
    k.integral_comp_comm ((H.ambient.lower (p := 2) (by norm_num)).mem.integrable (by norm_num))]
  have hmq := (norm_integral_le_lp_two H.quadratic.mem).trans H.quadratic.bound
  have hq := (k.le_opNorm (∫ z, Q z ∂μ)).trans (mul_le_mul_of_nonneg_left hmq (norm_nonneg _))
  have hz := (k.le_opNorm (∫ z, Z z ∂μ)).trans
    (mul_le_mul_of_nonneg_left H.coordinateMean (norm_nonneg _))
  have ht : ‖(((d : ℝ)*c-(∫ z, ‖X z‖^2 ∂μ))/2) • k T‖ ≤ K*l^3/2*(‖u‖+K*U) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two, abs_sub_comm]
    exact mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num))
      (by linarith only [norm_sub_norm_le (k T) u, H.tangent]) (norm_nonneg _) (by positivity)
  have hU0 : 0 ≤ U := (mul_nonneg hl (norm_nonneg _)).trans hU
  have hk := H.norm_frame hK
  have hprod : l^3*(‖u‖+U) ≤ 2*(l^2*U) := by
    have h₁ := mul_le_mul_of_nonneg_left hU (sq_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_right hl1 (mul_nonneg (sq_nonneg l) hU0)
    nlinarith only [h₁, h₂]
  have hprod' : l^3*(‖u‖+K*U) ≤ (1+K)*(l^2*U) := by
    have h₁ := mul_le_mul_of_nonneg_left hU (sq_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_right hl1 (show 0 ≤ K*l^2*U by positivity)
    nlinarith only [h₁, h₂]
  refine (norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl |>.trans (add_le_add
      (add_le_add (norm_add_le _ _) le_rfl) le_rfl) |>.trans ?_)
  calc
    _ ≤ (K+2)*(‖u‖+U)*(K*l^3)+(K+2)*(‖u‖+U)*(K*l^3)+K*l^2*U+
          K*l^3/2*(‖u‖+K*U) := by
      exact add_le_add (add_le_add
        (add_le_add (hq.trans (by gcongr)) (hz.trans (by gcongr))) H.derivativeMean) ht
    _ = (2*(K+2)*K)*(l^3*(‖u‖+U)) + K*(l^2*U) + K/2*(l^3*(‖u‖+K*U)) := by ring
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*(K+2)*K by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hprod' (show 0 ≤ K/2 by positivity)
      have h₃ : 4*(K+2)*K+K+K/2*(1+K) ≤ 10*(K+1)^2 := by nlinarith [sq_nonneg K]
      nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ (show 0 ≤ l^2*U by positivity)]

end SigmaModel.GradVelocityExpansion
