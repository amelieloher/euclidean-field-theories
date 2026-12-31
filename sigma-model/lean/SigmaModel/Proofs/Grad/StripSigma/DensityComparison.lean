module

public import SigmaModel.Statements.Grad.WeightParts
public import SigmaModel.Proofs.Grad.StripSigma.FoldDensity
import SigmaModel.Proofs.Pred.ShortestLift.Bounds
import SigmaModel.Proofs.Pred.Distance.PeriodFibres
import Mathlib.Tactic.Ring

/-!
# Comparing the fine-site covariance densities (P2:L3288–3292)

A bound on the local covariance difference with linear growth in the distance
is summable against the exponential weight kernel.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Pred SigmaModel.Pred.Distance

private theorem density_integrand_error {w v c d : ℝ} :
    |w*c-v*d| ≤ |w-v| * |c| + |v| * |c-d| := by
  rw [show w*c-v*d = (w-v)*c+v*(c-d) by ring]
  simpa only [abs_mul] using abs_add_le ((w-v)*c) (v*(c-d))

private theorem density_sum {W C : Lattice → Lattice → ℝ} (x : Lattice)
    {M : ℝ} (hW : Summable (fun y => |W x y|)) (hC : ∀ y z, |C y z| ≤ M) :
    let f := fun y => W x y * ((C y y-C x x)/2-C x y)
    Summable (fun y => |f y|) ∧ planeDensity W C x = ∑' y, f y := by
  dsimp only
  have hdiag (y : Lattice) : |C y y-C x x| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith [hC y y, hC x x])
  have hda : Summable (fun y => |W x y * (C y y-C x x)|) := by
    refine (hW.mul_right (2*M)).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdiag y) (abs_nonneg _)
  have hca : Summable (fun y => |W x y * C x y|) := by
    refine (hW.mul_right M).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x y) (abs_nonneg _)
  have hf (y : Lattice) : W x y * ((C y y-C x x)/2-C x y) =
      W x y * (C y y-C x x) / 2 - W x y * C x y := by ring
  simp_rw [hf]
  refine ⟨((hda.div_const 2).add hca).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_, ?_⟩
  · simpa only [abs_div, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] using
      abs_sub (W x y * (C y y-C x x) / 2) (W x y * C x y)
  · rw [(hda.of_abs.div_const 2).tsum_sub hca.of_abs, tsum_div_const]
    rfl

/-- The row test needs covariance entries only on the two endpoints of each chord. -/
theorem plane_density_difference {s B M : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ H : ℝ, 0 < H ∧ ∀ (W Wb C Cb : Lattice → Lattice → ℝ)
      (x : Lattice) (ε η : ℝ), 0 ≤ ε → 0 ≤ η →
      (∀ y, |W x y-Wb x y| ≤ ε * Real.exp (-s * stepNorm (x-y))) →
      (∀ y, |Wb x y| ≤ B * Real.exp (-s * stepNorm (x-y))) →
      (∀ u v, |C u v| ≤ M ∧ |Cb u v| ≤ M) →
      (∀ y, |C x y-Cb x y| ≤ η * (1 + stepNorm (x-y)) ∧
        |C y y-Cb y y| ≤ η * (1 + stepNorm (x-y))) →
      |planeDensity W C x - planeDensity Wb Cb x| ≤ H * (ε+η) := by
  let S := ∑' z : Lattice, (1 + (stepNorm z : ℝ))^2 * Real.exp (-s * stepNorm z)
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨1+(2*M+2*B)*S, by positivity, ?_⟩
  intro W Wb C Cb x ε η hε hη hW hWb hC hdiff
  obtain ⟨he, -⟩ := exp_steps_translate hs x
  have hwb := (he.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) hWb
  have hw : Summable (fun y => |W x y|) := by
    refine ((he.mul_left ε).add hwb).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
    have h := abs_add_le (W x y-Wb x y) (Wb x y)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hW y) le_rfl)
  obtain ⟨h₁,e₁⟩ := density_sum x hw (fun u v => (hC u v).1)
  obtain ⟨h₂,e₂⟩ := density_sum x hwb (fun u v => (hC u v).2)
  dsimp only at h₁ e₁ h₂ e₂
  rw [e₁,e₂, ← h₁.of_abs.tsum_sub h₂.of_abs]
  let m (y : Lattice) : ℝ := 1 + stepNorm (x-y)
  let p (y : Lattice) : ℝ := (C y y-C x x)/2-C x y
  let q (y : Lattice) : ℝ := (Cb y y-Cb x x)/2-Cb x y
  have hxx : |C x x-Cb x x| ≤ η := by simpa [stepNorm] using (hdiff x).1
  have hp (y : Lattice) : |p y| ≤ 2*M := by
    dsimp only [p]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [abs_sub (C y y) (C x x), (hC y y).1, (hC x x).1, (hC x y).1]
  have hpq (y : Lattice) : |p y-q y| ≤ 2*η*m y := by
    rw [show p y-q y = ((C y y-Cb y y)-(C x x-Cb x x))/2-(C x y-Cb x y) by
      dsimp only [p,q]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hx : η ≤ η*m y := le_mul_of_one_le_right hη (le_add_of_nonneg_right (Nat.cast_nonneg _))
    linarith [abs_sub (C y y-Cb y y) (C x x-Cb x x), (hdiff y).1, (hdiff y).2]
  let f (y : Lattice) := W x y*p y-Wb x y*q y
  let k (y : Lattice) := m y ^ 2 * Real.exp (-s * stepNorm (x-y))
  let T := (2*M+2*B)*(ε+η)
  have hk : Summable k :=
    (Equiv.subLeft x).summable_iff.mpr (ShortestLift.summable_stepNorm_poly_exp hs)
  have hk' : (∑' y, k y) = S := (Equiv.subLeft x).tsum_eq
    (fun z : Lattice => (1 + (stepNorm z : ℝ))^2 * Real.exp (-s * stepNorm z))
  have hf (y : Lattice) : |f y| ≤ T*k y := by
    refine (density_integrand_error.trans (add_le_add
      (mul_le_mul (hW y) (hp y) (abs_nonneg _) (by positivity))
      (mul_le_mul (hWb y) (hpq y) (abs_nonneg _) (by positivity)))).trans ?_
    have hm : 1 ≤ m y := le_add_of_nonneg_right (Nat.cast_nonneg _)
    calc
      _ = (2*M*ε+2*B*η*m y)*Real.exp (-s * stepNorm (x-y)) := by ring
      _ ≤ _ := by
        unfold T k
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hm₁ := mul_nonneg (show 0 ≤ 2*M*ε by positivity) (show 0 ≤ m y^2-1 by nlinarith)
        have hm₂ := mul_nonneg (show 0 ≤ 2*B*η by positivity)
          (show 0 ≤ m y^2-m y by nlinarith)
        have hcross : 0 ≤ (2*M*η+2*B*ε)*m y^2 := by positivity
        nlinarith only [hm₁, hm₂, hcross]
  have hfa := (hk.mul_left T).of_nonneg_of_le (fun _ => abs_nonneg _) hf
  change |∑' y, f y| ≤ _
  calc
    _ ≤ ∑' y, |f y| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := f) (by simpa only [Real.norm_eq_abs] using hfa)
    _ ≤ ∑' y, T*k y := hfa.tsum_le_tsum hf (hk.mul_left T)
    _ = ((2*M+2*B)*S)*(ε+η) := by rw [tsum_mul_left, hk']; unfold T; ring
    _ ≤ _ := by gcongr; linarith

/-- Translating the reference covariance and both sites in its density leaves the
density unchanged when the weight is invariant under fine translations. -/
theorem plane_density_translate (W C : Lattice → Lattice → ℝ)
    (hW : ∀ x y v, W (x+v) (y+v) = W x y) (x v : Lattice) :
    planeDensity W (fun u w => C (u-v) (w-v)) x = planeDensity W C (x-v) := by
  unfold planeDensity
  have hw (y : Lattice) : W x y = W (x-v) (y-v) := by
    simpa using hW (x-v) (y-v) v
  simp_rw [hw]
  have h₁ := (Equiv.subRight v).tsum_eq (fun y => W (x-v) y * (C y y-C (x-v) (x-v)))
  have h₂ := (Equiv.subRight v).tsum_eq (fun y => W (x-v) y * C (x-v) y)
  simp only [Equiv.subRight_apply] at h₁ h₂
  rw [h₁, h₂]

end SigmaModel.GradStripSigma
