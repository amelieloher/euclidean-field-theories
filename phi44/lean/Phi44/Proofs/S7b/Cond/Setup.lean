module

public import Phi44.Proofs.S7b.Cond.Norm
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7b.Cond.Multiplier
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Cond.Third
import Phi44.Proofs.S7b.Mix.Calculus
public import Phi44.Proofs.S7.Coercive.Geometry

/-! The coercivity and Sobolev estimates for the conditional potential,
paper lines 1259–1269, and the zero-field normalization at line 1277. -/

open Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

public theorem cond_one_multiplier {c₀ ζ : ℝ} (hc : 0 ≤ c₀) (hζ : 0 ≤ ζ) :
    IsMultiplier b c₀ ζ (1 : TorusField (b * n)) := by
  have h := condRadial_multiplier (b := b) (a := 0) (by rwa [abs_zero] : |(0 : ℝ)| ≤ c₀)
    le_rfl hζ (0 : TorusSite (b * n))
  have he : condRadial b 0 0 (0 : TorusSite (b * n)) = 1 := funext fun _ => by simp [condRadial]
  exact he ▸ h

/-- Sobolev applied to the conjugated form of the conditional Hessian. -/
public theorem cond_weighted_form {c K : ℝ} (hc : 0 < c)
    {V : TorusField (b * n) → ℝ} (hV : ContDiff ℝ ∞ V) (p : TorusField n)
    (ρ : TorusField (b * n)) (hρ : ∀ i, ρ i ≠ 0)
    (hSob : ∀ v : TorusField (b * n), condNormFour v ^ 2 ≤ K * coerciveEnergy b v)
    (hK : 0 ≤ K)
    (hCo : ∀ z f : TorusField (b * n), c * coerciveEnergy b f ≤
      (fun i => ρ i * f i) ⬝ᵥ ((hessian V z + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ fun i => f i / ρ i))
    (z v : TorusField (b * n)) :
    condNormFour (fun i => (ρ i)⁻¹ * v i) ^ 2 ≤ (K / c) *
      ∑ i, ((ρ i)⁻¹ ^ 2 * v i) *
        ∑ j, sitePartial i (sitePartial j (conditionalPotential b V p)) z * v j := by
  let W := conditionalPotential b V p
  let A := hessian W z
  let g (i : TorusSite (b * n)) := (ρ i)⁻¹ * v i
  let t (i : TorusSite (b * n)) := (ρ i)⁻¹ ^ 2 * v i
  have ht : (fun i => g i / ρ i) = t := funext fun i => by dsimp [g, t]; rw [div_eq_mul_inv]; ring
  have hv : (fun i => ρ i * g i) = v := funext fun i => by
    dsimp [g]
    rw [← mul_assoc, mul_inv_cancel₀ (hρ i), one_mul]
  obtain ⟨hW, he⟩ := ordFive_potential_hessian hV p
  have hs : A.IsSymm := mix_hessian_isSymm hW z
  have h := hCo z g
  rw [← he z, ht, hv] at h
  change _ ≤ v ⬝ᵥ (A *ᵥ t) at h
  rw [← Matrix.dotProduct_transpose_mulVec A t v, hs.eq] at h
  have hA (i j : TorusSite (b * n)) :
      A i j = sitePartial i (sitePartial j W) z := by
    exact (cond_hessian_entry (hW.of_le (by simp)) z i j).symm
  change condNormFour g ^ 2 ≤ _
  refine (hSob g).trans ?_
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hK hc.le)
  rw [← mul_assoc, div_mul_cancel₀ K hc.ne'] at h'
  simpa only [dotProduct, Matrix.mulVec, hA, t, W] using h'

/-- The extra quadratic is stationary at zero when the coarse field is zero. -/
public theorem cond_at_zero {V : TorusField (b * n) → ℝ} (hV : Differentiable ℝ V)
    (h : fderiv ℝ V 0 = 0) :
    fderiv ℝ (conditionalPotential b V (0 : TorusField n)) 0 = 0 := by
  have hd (y : TorusSite n) :
      HasFDerivAt (fun z : TorusField (b * n) => ((blockAvg b n *ᵥ z) y - 0) ^ 2)
        (0 : TorusField (b * n) →L[ℝ] ℝ) 0 := by
    let L : TorusField (b * n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj y).comp (blockAvg b n).mulVecLin.toContinuousLinearMap
    change HasFDerivAt (fun z => (L z - 0) ^ 2) (0 : TorusField (b * n) →L[ℝ] ℝ) 0
    have hh := ((L.hasFDerivAt (x := 0)).sub_const 0).pow 2
    simpa [L.map_zero] using hh
  have hsum : HasFDerivAt (fun z : TorusField (b * n) =>
      ∑ y : TorusSite n, ((blockAvg b n *ᵥ z) y - 0) ^ 2)
      (∑ _y : TorusSite n, (0 : TorusField (b * n) →L[ℝ] ℝ)) 0 :=
    HasFDerivAt.fun_sum fun y _ => hd y
  have hp := hsum.const_smul (1 / 2 : ℝ)
  have hh := (hV 0).hasFDerivAt.add hp
  have he : fderiv ℝ (conditionalPotential b V (0 : TorusField n)) 0 =
      fderiv ℝ V 0 + (1 / 2 : ℝ) • ∑ _y : TorusSite n, (0 : TorusField (b * n) →L[ℝ] ℝ) := hh.fderiv
  simp only [he, h, sum_const_zero, smul_zero, add_zero]

/-- A force bounded coordinate-wise by `R` has the asserted dual norm
after multiplying by the decaying exponential. -/
public theorem cond_force_weight_norm {N : ℕ} [NeZero N] {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (F : TorusField N) (hF : ∀ i, |F i| ≤ R) (x : TorusSite N) :
    condNormDual (fun i => Real.exp (-a * torusDist x i) * F i) ≤
      R * coerciveExpMass a ^ (3 / 4 : ℝ) := by
  let w (i : TorusSite N) := Real.exp (-a * torusDist x i)
  have hw (i : TorusSite N) : 0 ≤ w i := Real.exp_nonneg _
  have hw₁ (i : TorusSite N) : w i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (coercive_dist_nonneg _ _))
  have hsum : (∑ i, |w i * F i| ^ (4 / 3 : ℝ)) ≤ R ^ (4 / 3 : ℝ) * coerciveExpMass a := by
    calc
      _ ≤ ∑ i, R ^ (4 / 3 : ℝ) * w i := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i), Real.mul_rpow (hw i) (abs_nonneg _), mul_comm]
        exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hF i) (by norm_num))
          (Real.rpow_le_self_of_le_one (hw i) (hw₁ i) (by norm_num))
          (Real.rpow_nonneg (hw i) _) (Real.rpow_nonneg hR _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (coercive_sum_exp a ha x) (Real.rpow_nonneg hR _)
  unfold condNormDual
  refine (Real.rpow_le_rpow (by positivity) hsum (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (coerciveExpMass_pos ha).le,
    ← Real.rpow_mul hR, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one]

end Phi44.Proofs
