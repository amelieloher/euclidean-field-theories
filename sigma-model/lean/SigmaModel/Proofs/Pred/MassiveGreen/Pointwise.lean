module

public import SigmaModel.Proofs.Pred.MassiveGreen.TimeShells

/-!
# CutMassiveGreenPointwise
P2:L2423. Heat-kernel Laplace transform and dyadic time shells.
-/

public section

namespace SigmaModel

open MassiveGreen SigmaModel.Pred

private theorem exp_shell_to_poly {a r d : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    Real.exp (-(a*r*d)) ≤ (24*Real.exp 1/a^4) / (1+r*d)^4 := by
  have h₁ : 0 < 1 + a*r*d := by positivity
  have h₂ : 0 < 1 + r*d := by positivity
  have h := Real.pow_div_factorial_le_exp (1+a*r*d) h₁.le 4
  norm_num at h
  have hp : a*(1+r*d) ≤ 1+a*r*d := by nlinarith
  have hp' : (a*(1+r*d))^4 ≤ (1+a*r*d)^4 := by gcongr
  have he : a^4*(1+r*d)^4 * Real.exp (-(a*r*d)) ≤ 24*Real.exp 1 := by
    calc
      _ = (a*(1+r*d))^4 * Real.exp (-(a*r*d)) := by rw [mul_pow]
      _ ≤ (1+a*r*d)^4 * Real.exp (-(a*r*d)) := by gcongr
      _ ≤ (24*Real.exp (1+a*r*d)) * Real.exp (-(a*r*d)) := by
        gcongr
        linarith
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  apply (le_div_iff₀ (by positivity)).mpr
  apply (le_div_iff₀ (by positivity : 0 < a^4)).mpr
  nlinarith only [he]

theorem CutMassiveGreenPointwise.proof_of (heat : CutHeatKernel.Stmt) :
    CutMassiveGreenPointwise.Stmt := by
  intro c B rate hc hB hr
  obtain ⟨δ, C, hδ, hC, hk⟩ := heat c B rate hc hB hr
  let b := min δ (min 1 (1/(8*(C+1))))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbδ : b ≤ δ := min_le_left _ _
  have hb₁ : b ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hbsmall : b ≤ 1/(8*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hbC : C*b^2 ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*(C+1))).mp hbsmall
    have hb2 : b^2 ≤ b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb2 hC.le]
  let a := b/2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  let D := 32*C*Real.exp (4*C*b^2)*(24*Real.exp 1/a^4)
  refine ⟨a, D, ha, by dsimp [D]; positivity, ?_⟩
  intro L hL κ hform
  obtain ⟨p, hp₀, hpe, hpd, hpb⟩ := hk κ hform
  let H : HeatData κ δ C := ⟨p, hp₀, hpe, hpd, hpb⟩
  have hκ : Summable κ := by
    have hs := (hform.2.1 0).summable
    change Summable (fun y => κ (y-0)) at hs
    simpa using hs
  have heven (x : Lattice) : κ (-x) = κ x := by
    simpa [convKer] using hform.1 x 0
  let m := ((L:ℝ)^2)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨H.green m, H.isPlaneInverse hδ.le hC.le hm hκ heven, ?_⟩
  intro ds hj x
  apply (H.green_shells hδ hC hb hbδ hb₁ hbC L hL ds hj x).trans
  let N := Nat.log 2 L
  have hLp : 0 < (L:ℝ) := by positivity
  have hp (k : ℕ) (hk : k ∈ Finset.range (N+1)) :
      (2:ℝ)^k ≤ L := by
    have hk' : k ≤ N := by simpa [Finset.mem_range] using hk
    have h := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans h
  have hpoint (k : ℕ) (hk : k ∈ Finset.range (N+1)) :
      Real.exp (-(b/(2:ℝ)^k)*stepNorm x) ≤
        Real.exp (-a * stepNorm x / L) * (24*Real.exp 1/a^4) /
          (1+((2:ℝ)^k)⁻¹*stepNorm x)^4 := by
    let r : ℝ := ((2:ℝ)^k)⁻¹
    have hrp : 0 < r := by dsimp [r]; positivity
    have hrl : 1/(L:ℝ) ≤ r := by rw [one_div]; exact (inv_le_inv₀ hLp (by positivity)).mpr (hp k hk)
    have h₁ : Real.exp (-(a*r*stepNorm x)) ≤ Real.exp (-a*stepNorm x/L) := by
      rw [Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrl ha.le)
        (Nat.cast_nonneg (α := ℝ) (stepNorm x))
      have hh : a*stepNorm x/L ≤ a*r*stepNorm x := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
      rw [neg_mul, neg_div]
      exact neg_le_neg hh
    have hh := exp_shell_to_poly ha ha₁ hrp.le (Nat.cast_nonneg (α := ℝ) (stepNorm x))
    calc
      _ = Real.exp (-(a*r*stepNorm x)) * Real.exp (-(a*r*stepNorm x)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [a, r]
        ring
      _ ≤ Real.exp (-a*stepNorm x/L) * ((24*Real.exp 1/a^4)/(1+r*stepNorm x)^4) := by
        gcongr
      _ = _ := by dsimp [r]; ring
  change _ ≤ D * Real.exp (-a*stepNorm x/L) * ∑ k ∈ Finset.range (N+1), _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ (32*C*Real.exp (4*C*b^2)) * (((2:ℝ)^k)⁻¹)^ds.length *
      (Real.exp (-a*stepNorm x/L)*(24*Real.exp 1/a^4)/
        (1+((2:ℝ)^k)⁻¹*stepNorm x)^4) := by
      rw [← mul_assoc]
      gcongr
      exact hpoint k hk
    _ = _ := by dsimp [D]; ring

end SigmaModel
