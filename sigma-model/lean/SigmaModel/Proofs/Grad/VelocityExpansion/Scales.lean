module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Readout
public import SigmaModel.Proofs.Grad.CoordinateMoments.Inverse

/-!
# Uniform scales for GradVelocityExpansion
P2:L3329–3337,L3357. The expansions can be proved at one fixed rate, and their
local error increases as the rate is decreased.
-/

public section

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Stiff Compact

noncomputable section

variable {g : Grid} {d : ℕ}

theorem edgeAverage_antitone {R : ℕ} [NeZero R] {F : Type*} [NormedAddCommGroup F]
    {α β : ℝ} (h : α ≤ β) (v : Site R R → F) (x : Site R R) :
    edgeAverage β v x ≤ edgeAverage α v x := by
  unfold edgeAverage
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

theorem scale_antitone (D : ConditionalData g d) {α β : ℝ} (h : α ≤ β)
    (V : Config g.Y (d+1)) (x : g.X) :
    localScale D β V x ≤ localScale D α V x :=
  add_le_add_right (edgeAverage_antitone h _ _) _

theorem gradError_antitone (D : ConditionalData g d) (hb : 0 ≤ D.b) {α β : ℝ} (h : α ≤ β)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X) :
    gradError D β V w x ≤ gradError D α V w x := by
  have h₁ : gradB β V w x ≤ gradB α V w x := by
    unfold gradB
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)
  have h₂ := scale_antitone D h V x
  have h₀ : 0 ≤ localScale D β V x :=
    add_nonneg (Real.rpow_nonneg hb _) (GradCoordinateMoments.edgeAverage_nonneg ..)
  have hB : 0 ≤ gradB β V w x := by unfold gradB; positivity
  unfold gradError
  gcongr

theorem noise_sq {b : ℝ} (hb : 0 ≤ b) : (b ^ (-(1/2 : ℝ)))^2 = b⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  norm_num [Real.rpow_neg_one]

theorem noise_le_cube {b τ : ℝ} (hτ : 0 < τ) (hb : 1 ≤ b) (h : (τ^3)⁻¹^2 ≤ b) :
    b ^ (-(1/2 : ℝ)) ≤ τ^3 := by
  have hb' : 0 < b := by linarith
  have ht : 0 < τ^3 := by positivity
  have hh : b⁻¹ ≤ (τ^3)^2 := by
    have he : ((τ^3)⁻¹^2)⁻¹ = (τ^3)^2 := by rw [← inv_pow, inv_inv]
    rw [← he]
    exact inv_anti₀ (by positivity) h
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ τ^3)
  rwa [noise_sq hb'.le]

theorem covariance_bound {D : ConditionalData g d} {a B γ : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hγ : 0 < γ) (hL : 1 ≤ g.L)
    (h : D.Precision γ B a) :
    ∀ x y, |g.C D.φ D.incoming.K x y| ≤ 2*(γ/(g.L : ℝ)^2)⁻¹ := by
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < g.L := by linarith
  set c := γ/(g.L : ℝ)^2
  have hc : 0 < c := by dsimp [c]; positivity
  let ρ := fun x y : g.X => (siteDist x y : ℝ) / g.L
  have h0 (x : g.X) : ρ x x = 0 := by simp [ρ, siteDist]
  have hs (x y : g.X) : ρ x y = ρ y x := by simp [ρ, PathGeometry.dist_comm x y]
  have ht (x y z : g.X) : ρ x z ≤ ρ x y + ρ y z := by
    dsimp [ρ]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast PathGeometry.dist_triangle x y z) hL0.le
  obtain ⟨htr, hlo, hrow, _, _, _⟩ := h
  let A := g.A D.φ D.incoming.K
  have hsym (x y : g.X) : A x y = A y x := congrFun₂ htr y x
  have hq (v : g.X → ℝ) : c*∑ x, v x^2 ≤ ∑ x, ∑ y, v x*A x y*v y := hlo v
  have hrow' (x : g.X) : ∑ y, (ρ x y)^2*Real.exp (a*ρ x y)*|A x y| ≤ B := by
    refine (Finset.sum_le_sum (g := fun y =>
      |A x y| * (siteDist x y : ℝ)^2 * Real.exp (a*siteDist x y/g.L)) fun y _ => ?_).trans (hrow x)
    have hh : (ρ x y)^2 ≤ (siteDist x y : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (div_le_self (Nat.cast_nonneg _) hL1) 2
    calc
      _ ≤ (siteDist x y : ℝ)^2*Real.exp (a*ρ x y)*|A x y| := by gcongr
      _ = _ := by dsimp [ρ]; rw [← mul_div_assoc]; ring
  obtain ⟨-, hCb⟩ := GradCoordinateMoments.abs_inv_apply_le_exp ha hc hB g.X ρ h0 hs ht A
    hsym hq hrow'
  intro x y
  refine (hCb x y).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_min ha.le (Real.sqrt_nonneg _)))
    (by dsimp [ρ]; positivity)

theorem bound_scaled_coefficient {D : ConditionalData g d} {α C : ℝ}
    (hb : 0 ≤ D.b) (hC : 0 ≤ C) (h : ∀ x y, |g.C D.φ D.incoming.K x y| ≤ C)
    (V : Config g.Y (d+1)) (x y : g.X) :
    |coefficient D x y| ≤ C*localScale D α V x^2 := by
  unfold coefficient
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hb), ← noise_sq hb]
  calc
    _ ≤ (D.b ^ (-(1/2 : ℝ)))^2*C := mul_le_mul_of_nonneg_left (h x y) (sq_nonneg _)
    _ ≤ localScale D α V x^2*C := by
      have ht := GradCoordinateMoments.edgeAverage_nonneg α (ambientConfig V) (g.index x)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.rpow_nonneg hb _) (le_add_of_nonneg_right ht) 2) hC
    _ = _ := by ring

end
end SigmaModel.GradVelocityExpansion
