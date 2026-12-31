module

public import SigmaModel.Proofs.Cal.ScalarShort.Boundary
public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum

/-!
# Averaging an even convolution, CalScalarShort, P2:L5031–5036

The difference from the original square mean is controlled by the second
absolute moment of the convolution and by the unit bond differences.
-/

public section

namespace SigmaModel.CalScalarShort

open Finset

variable {R : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem even_conv_sub (K : Site R R → ℝ) [NeZero R]
    (hK : ∀ z, K (-z) = K z) (hrow : ∑ z, K z = 1) (v : Site R R → F) (x : Site R R) :
    (∑ z, K z • v (x+z)) - v x =
      (1/2 : ℝ) • ∑ z, K z • (v (x+z) + v (x-z) - (v x + v x)) := by
  have he : (∑ z, K z • v (x-z)) = ∑ z, K z • v (x+z) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun z => by
      change K z • v (x-z) = K (-z) • v (x + -z)
      rw [hK, sub_eq_add_neg]
  rw [show (∑ z, K z • (v (x+z) + v (x-z) - (v x + v x))) =
      (∑ z, K z • v (x+z)) + (∑ z, K z • v (x-z)) - (v x + v x) by
    simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, ← sum_smul, hrow, one_smul]]
  rw [he, ← two_smul ℝ, ← two_smul ℝ, ← smul_sub, smul_smul]
  norm_num

private theorem offsetSquareSum_convolution (K : Site R R → ℝ) [NeZero R]
    (hK : ∀ z, K (-z) = K z) (hrow : ∑ z, K z = 1) (v : Site R R → F) (o : Site R R) (l : ℕ) :
    offsetSquareSum (step R R 0) (step R R 1) l (fun x => (∑ z, K z • v (x+z)) - v x) o =
      (1/2 : ℝ) • ∑ z, K z • offsetSquareSum (step R R 0) (step R R 1) l
        (fun x => v (x+z) + v (x-z) - (v x + v x)) o := by
  simp only [even_conv_sub K hK hrow, offsetSquareSum, ← smul_sum]
  congr 1
  simp only [smul_sum]
  let W := fun (a b : ℕ) (z : Site R R) =>
    let x := o + a • step R R 0 + b • step R R 1
    K z • (v (x+z) + v (x-z) - (v x + v x))
  change (∑ a ∈ range l, ∑ b ∈ range l, ∑ z, W a b z) =
    ∑ z, ∑ a ∈ range l, ∑ b ∈ range l, W a b z
  calc
    _ = ∑ a ∈ range l, ∑ z, ∑ b ∈ range l, W a b z :=
      sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

/-- A centered convolution summed over a square pays a boundary factor (2l) and half
the absolute second moment. Wrapping is included in the group arithmetic. -/
theorem norm_offsetSquareSum_convolution_le [NeZero R] (K : Site R R → ℝ)
    (hK : ∀ z, K (-z) = K z) (hrow : ∑ z, K z = 1) (v : Site R R → F) {B : ℝ}
    (hB : ∀ x m, ‖v (x+step R R m) - v x‖ ≤ B) (o : Site R R) (l : ℕ) :
    ‖offsetSquareSum (step R R 0) (step R R 1) l
      (fun x => (∑ z, K z • v (x+z)) - v x) o‖ ≤
      l * B * ∑ z, |K z| * (siteDist (0 : Site R R) z : ℝ)^2 := by
  rw [offsetSquareSum_convolution K hK hrow, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h : ‖∑ z, K z • offsetSquareSum (step R R 0) (step R R 1) l
      (fun x => v (x+z) + v (x-z) - (v x + v x)) o‖ ≤
      ∑ z, |K z| * (2*l*B * (siteDist (0 : Site R R) z : ℝ)^2) := by
    calc
      _ ≤ ∑ z, |K z| * ‖offsetSquareSum (step R R 0) (step R R 1) l
          (fun x => v (x+z) + v (x-z) - (v x + v x)) o‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_sum_le (univ : Finset (Site R R)) (fun z =>
            K z • offsetSquareSum (step R R 0) (step R R 1) l
              (fun x => v (x+z) + v (x-z) - (v x + v x)) o)
      _ ≤ ∑ z, |K z| * (2*l*B * (siteDist (0 : Site R R) z : ℝ)^2) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hz : z.1.valMinAbs • step R R 0 + z.2.valMinAbs • step R R 1 = z := by
          ext <;> simp [step, Prod.smul_def, zsmul_eq_mul]
        have hd : siteDist (0 : Site R R) z = z.1.valMinAbs.natAbs + z.2.valMinAbs.natAbs := by
          simp [siteDist, ZMod.natAbs_valMinAbs_neg]
        have he := norm_offsetSquareSum_second_le (step R R 0) (step R R 1) l v
          (fun x => hB x 0) (fun x => hB x 1) o z.1.valMinAbs z.2.valMinAbs
        dsimp only at he
        rw [hz] at he
        convert he using 1
        rw [hd, Nat.cast_add]
        ring
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  · calc
      _ = (1/2 : ℝ) * ((2*l*B) * ∑ z, |K z| * (siteDist (0 : Site R R) z : ℝ)^2) := by
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        ring
      _ = _ := by ring

/-- Uniform exponential second moment of torus distance, over all periods. -/
theorem exists_torus_exp_second {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R],
      ∑ z : Site R R, Real.exp (-a * siteDist 0 z) * (siteDist 0 z : ℝ)^2 ≤ M := by
  let φ := fun r : ℕ => Real.exp (-a * r) * (r : ℝ)^2
  have hs : Summable (fun r : ℕ => ((r : ℝ)+1)*φ r) := by
    have hgeo : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 2 (r := Real.exp (-a))
      (by rwa [Real.norm_of_nonneg (Real.exp_nonneg _)])
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 3 (r := Real.exp (-a))
      (by rwa [Real.norm_of_nonneg (Real.exp_nonneg _)])
    convert h₁.add h₂ using 1
    funext r
    dsimp [φ]
    rw [← Real.exp_nat_mul, mul_comm (-a) (r : ℝ)]
    ring
  refine ⟨4 * (∑' r : ℕ, ((r : ℝ)+1)*φ r) + 1, ?_, ?_⟩
  · have h0 : 0 ≤ ∑' r : ℕ, ((r : ℝ)+1)*φ r := tsum_nonneg fun r => by dsimp [φ]; positivity
    linarith
  · intro R hR
    have h := (Bg.TorusShellSum.proof R R 0 φ (fun r => by dsimp [φ]; positivity) hs).2
    rw [tsum_fintype] at h
    exact h.trans (by linarith)

end SigmaModel.CalScalarShort
