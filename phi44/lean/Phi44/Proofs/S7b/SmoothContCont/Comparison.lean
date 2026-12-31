module

public import Phi44.Proofs.S7b.Transfer.Scalar
import Phi44.Proofs.S7b.Transfer.Maximum
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A scalar barrier comparison for the transfer equations at paper lines 1588–1599. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

open TransferRegularity

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

private theorem partial_sum (u : I → (X → ℝ) → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (x : X) (z : X → ℝ) :
    sitePartial x (fun y => ∑ i, u i y) z = ∑ i, sitePartial x (u i) z := by
  unfold sitePartial
  rw [fderiv_fun_sum (fun i _ => (hu i).differentiable (by simp) z)]
  simp only [sum_apply]

private theorem partial_add {u v : (X → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : X) :
    sitePartial x (fun y => u y + v y) = fun y => sitePartial x u y + sitePartial x v y := by
  funext y
  unfold sitePartial
  rw [fderiv_fun_add (hu.differentiable (by simp) y) (hv.differentiable (by simp) y)]
  rfl

private theorem generator_sum {W : (X → ℝ) → ℝ} (u : I → (X → ℝ) → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (z : X → ℝ) :
    scalarGenerator W (fun y => ∑ i, u i y) z = ∑ i, scalarGenerator W (u i) z := by
  have hp (x : X) : sitePartial x (fun y => ∑ i, u i y) =
      fun y => ∑ i, sitePartial x (u i) y :=
    funext (partial_sum u hu x)
  unfold scalarGenerator
  conv_lhs =>
    arg 2
    intro x
    rw [hp x, partial_sum _ (fun i => contDiff_sitePartial x (hu i)), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

private theorem generator_sq {W u : (X → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (z : X → ℝ) :
    scalarGenerator W (fun y => u y * u y) z =
      2 * u z * scalarGenerator W u z - 2 * ∑ x, sitePartial x u z ^ 2 := by
  simp only [scalarGenerator, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hp := contDiff_sitePartial x hu
  rw [hs_sitePartial_mul hu hu, partial_add (hp.mul hu) (hu.mul hp),
    hs_sitePartial_mul hp hu, hs_sitePartial_mul hu hp]
  ring

private theorem forcing_le {u f : I → ℝ} {c : ℝ} (hc : 0 < c) :
    2 * (∑ i, u i * f i) ≤ c * (∑ i, u i ^ 2) + c⁻¹ * ∑ i, f i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply le_of_mul_le_mul_left _ hc
  have h : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  calc
    c * (2 * (u i * f i)) ≤ (c * u i) ^ 2 + f i ^ 2 := by
      nlinarith only [sq_nonneg (c * u i - f i)]
    _ = c * (c * u i ^ 2 + c⁻¹ * f i ^ 2) := by
      rw [mul_add, ← mul_assoc c c⁻¹, h, one_mul]
      ring

/-- Apply the scalar maximum principle to the squared norm of a column. -/
public theorem column_sq_barrier {W : (X → ℝ) → ℝ} {u F : I → (X → ℝ) → ℝ}
    {A : (X → ℝ) → I → I → ℝ} {c : ℝ} {B : (X → ℝ) → ℝ}
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ ∞ W) (hc : 0 < c)
    (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hL : MemLp (fun z => ∑ i, u i z ^ 2) 2 (gibbsLaw W))
    (hA : ∀ z, c * (∑ i, u i z ^ 2) ≤ ∑ i, u i z * ∑ j, A z i j * u j z)
    (hEq : ∀ z i, scalarGenerator W (u i) z + ∑ j, A z i j * u j z = F i z)
    (hB : ContDiff ℝ ∞ B) (hBL : MemLp B 2 (gibbsLaw W))
    (hF : ∀ z, c⁻¹ * (∑ i, F i z ^ 2) ≤ scalarGenerator W B z + c * B z) :
    ∀ z, ∑ i, u i z ^ 2 ≤ B z := by
  let := hD.isProbabilityMeasure
  let S := fun z => ∑ i, u i z ^ 2
  have hS : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => (hu i).pow 2
  have hsub (z : X → ℝ) : scalarGenerator W S z + c * S z ≤ scalarGenerator W B z + c * B z := by
    have hg : scalarGenerator W S z =
        ∑ i, (2 * u i z * scalarGenerator W (u i) z - 2 * ∑ x, sitePartial x (u i) z ^ 2) := by
      simp only [S, pow_two]
      rw [generator_sum _ (fun i => (hu i).mul (hu i))]
      exact Finset.sum_congr rfl fun i _ => by simp only [generator_sq (hu i), pow_two]
    have hgrad : 0 ≤ ∑ i, 2 * ∑ x, sitePartial x (u i) z ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hlin : (∑ i, u i z * scalarGenerator W (u i) z) =
        (∑ i, u i z * F i z) - ∑ i, u i z * ∑ j, A z i j * u j z := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← mul_sub, ← hEq z i, add_sub_cancel_right]
    rw [hg, Finset.sum_sub_distrib, show
      (∑ i, 2 * u i z * scalarGenerator W (u i) z) =
        2 * ∑ i, u i z * scalarGenerator W (u i) z by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
      hlin]
    have ha := hA z
    have hf := forcing_le (u := fun i => u i z) (f := fun i => F i z) hc
    have hb := hF z
    change c * S z ≤ _ at ha
    change 2 * (∑ i, u i z * F i z) ≤ c * S z + c⁻¹ * ∑ i, F i z ^ 2 at hf
    linarith only [hgrad, ha, hf, hb]
  have hdiff (f g : (X → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) :
      sitePartial x (fun y => f y - g y) = fun y => sitePartial x f y - sitePartial x g y := by
    funext y
    unfold sitePartial
    rw [fderiv_fun_sub (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
    rfl
  have hgen (z : X → ℝ) : scalarGenerator W (fun y => S y - B y) z =
      scalarGenerator W S z - scalarGenerator W B z := by
    unfold scalarGenerator
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hdiff S B hS hB x,
      hdiff _ _ (contDiff_sitePartial x hS) (contDiff_sitePartial x hB) x]
    ring
  have hm := scalar_subsolution_nonpos (a := fun _ => c) hD hW continuous_const hc (fun _ => le_rfl)
    (hS.sub hB) (hL.sub hBL) (fun z => by
      rw [hgen, mul_sub]
      linarith only [hsub z])
  exact fun z => sub_nonpos.mp (hm z)

end Phi44.Proofs.SmoothContCont
