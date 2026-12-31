module

public import SigmaModel.Proofs.Del.RefinementEstimates.CutoffEnergy
import SigmaModel.Proofs.Replace.Caccioppoli.Geometry
public import SigmaModel.Proofs.Stiff.GridStrip.Schur

/-!
# DelRefinementEstimates: local second differences from the counting residual
The cutoff argument of P2:L4446–4458 can use the quadratic form on first differences.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Replace
open scoped Matrix

private theorem symmetric_sum_of_support {X : Type*} [Fintype X] (B : Finset X)
    (f : X → X → ℝ) (hsym : ∀ x y, f x y = f y x) (hn : ∀ x y, 0 ≤ f x y)
    (hz : ∀ x ∉ B, ∀ y ∉ B, f x y = 0) :
    ∑ x, ∑ y, f x y ≤ 2*∑ x ∈ B, ∑ y, f x y := by
  classical
  let S := Finset.univ \ B
  have hsplit (g : X → ℝ) : (∑ x, g x) = (∑ x ∈ S, g x)+(∑ x ∈ B, g x) :=
    (Finset.sum_sdiff (Finset.subset_univ B)).symm
  have h₁ : (∑ x ∈ S, ∑ y, f x y) = ∑ x ∈ S, ∑ y ∈ B, f x y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hsplit]
    have hh : ∑ y ∈ S, f x y = 0 :=
      Finset.sum_eq_zero fun y hy => hz x (Finset.mem_sdiff.mp hx).2 y (Finset.mem_sdiff.mp hy).2
    simp [hh]
  have h₂ : (∑ x ∈ S, ∑ y ∈ B, f x y) ≤ ∑ x ∈ B, ∑ y, f x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ =>
      (Finset.sum_congr rfl fun x _ => hsym x y).le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hn y x))
  rw [hsplit, h₁]
  linarith only [h₂]

private theorem cutoff_commutator_bound {R : ℕ} [NeZero R] {a A d ℓ : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (K : Matrix (Site R R) (Site R R) ℝ) (hK : K.transpose = K)
    (hdec : ∀ x y, |K x y| ≤ A*Real.exp (-a*siteDist x y))
    (B : Finset (Site R R)) (χ v : Site R R → ℝ)
    (hχ : ∀ x ∉ B, χ x = 0) (hlip : ∀ x y, |χ x-χ y| ≤ ℓ*siteDist x y)
    (hv : ∀ x, |v x| ≤ d) :
    (∑ x, ∑ y, |K x y| * (χ x-χ y)^2 * |v x| * |v y|)/2 ≤
      B.card * A * (ℓ*d)^2 * GridStrip.moment a := by
  let f (x y : Site R R) := |K x y| * (χ x-χ y)^2 * |v x| * |v y|
  have hsym (x y) : f x y = f y x := by
    have hxy : K x y = K y x := congrFun (congrFun hK y) x
    dsimp [f]
    rw [hxy]
    ring
  have hf := symmetric_sum_of_support B f hsym (fun x y => by dsimp [f]; positivity)
    (fun x hx y hy => by simp [f, hχ x hx, hχ y hy])
  have hrow (x : Site R R) : ∑ y, f x y ≤ A*(ℓ*d)^2*GridStrip.moment a := by
    calc
      _ ≤ ∑ y, (A*(ℓ*d)^2)*((siteDist x y : ℝ)^2*Real.exp (-a*siteDist x y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hδ := pow_le_pow_left₀ (abs_nonneg _) (hlip x y) 2
        rw [sq_abs] at hδ
        dsimp [f]
        calc
          _ ≤ (A*Real.exp (-a*siteDist x y))*(ℓ*siteDist x y)^2*d*d := by
            gcongr <;> first | exact hdec x y | exact hv _
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (GridStrip.sum_sq_exp_dist ha x) (by positivity)
  have hb := Finset.sum_le_sum fun x (_ : x ∈ B) => hrow x
  simp only [Finset.sum_const, nsmul_eq_mul] at hb
  change (∑ x, ∑ y, f x y)/2 ≤ _
  linarith only [hf, hb]

private theorem cutoff_properties {R : ℕ} [NeZero R] (o : Site R R) (r : ℕ) :
    let l := 2*(r+2)
    let χ := fun x => cutoff o x (4*l)
    let B := ball o (l+1)
    (∀ x ∈ ball o (r+1), χ x = 1) ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x y, |χ x-χ y| ≤ (2/(l : ℝ))*siteDist x y) ∧
    (∀ x ∉ B, χ x = 0 ∧ ∀ a : Fin 2, χ (x-step R R a) = 0) := by
  let l := 2*(r+2)
  let χ := fun x => cutoff o x (4*(l : ℝ))
  let B := ball o (l+1)
  have hl : 0 < (l : ℝ) := by dsimp [l]; positivity
  have h0 (x : Site R R) : χ x = 0 ∨ siteMaxDist o x < l := by
    by_cases h : χ x = 0
    · exact Or.inl h
    · have hz := (ReplaceCaccioppoli.cutoff_bounds o x (4*(l : ℝ))).1
      have ht : 0 < χ x := lt_of_le_of_ne hz (Ne.symm h)
      have hh := ReplaceCaccioppoli.cutoff_pos_dist (by positivity) ht
      exact Or.inr (by exact_mod_cast (show (siteMaxDist o x : ℝ) < l by linarith only [hh]))
  refine ⟨?_, fun x => ReplaceCaccioppoli.cutoff_bounds o x _, ?_, ?_⟩
  · intro x hx
    rw [CompactTransfer.ball_iff] at hx
    have hx' : (siteMaxDist o x : ℝ) ≤ r+1 := by exact_mod_cast hx
    change χ x = 1
    change max (0 : ℝ) (min 1 (2-8*(siteMaxDist o x : ℝ)/(4*l))) = 1
    rw [min_eq_left (by
      rw [le_sub_comm, div_le_iff₀ (show 0 < 4*(l : ℝ) by positivity)]
      dsimp [l]
      push_cast
      linarith only [hx']), max_eq_right zero_le_one]
  · intro x y
    have hh := ReplaceCaccioppoli.cutoff_lipschitz o x y (show 0 < 4*(l : ℝ) by positivity)
    change |χ x-χ y| ≤ _
    convert hh using 1
    ring
  · intro x hx
    have hh : l+1 < siteMaxDist o x := by
      apply lt_of_not_ge
      intro h
      exact hx ((CompactTransfer.ball_iff o x _).mpr h)
    refine ⟨(h0 x).resolve_right (by omega), fun a => ?_⟩
    have hstep := ReplaceCaccioppoli.maxDist_step o (x-step R R a) a
    rw [sub_add_cancel] at hstep
    exact (h0 _).resolve_right (by omega)

private theorem dirichlet_restrict {R : ℕ} [NeZero R] (o : Site R R) (r : ℕ)
    (v χ : Site R R → ℝ) (hχ : ∀ x ∈ ball o (r+1), χ x = 1) :
    ∑ x ∈ ball o r, ∑ b : Fin 2, (v (x+step R R b)-v x)^2 ≤
      dirichlet (fun x => χ x*v x) := by
  unfold dirichlet
  conv_rhs => rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun b _ => ?_).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
  have h0 := (CompactTransfer.ball_iff o x _).mp hx
  have h1 := ReplaceCaccioppoli.maxDist_step o x b
  have hχ₀ := hχ _ ((CompactTransfer.ball_iff o x _).mpr (by omega : siteMaxDist o x ≤ r+1))
  have hχ₁ := hχ _ ((CompactTransfer.ball_iff o _ _).mpr (by omega :
    siteMaxDist o (x+step R R b) ≤ r+1))
  simp [Bond.tip, hχ₀, hχ₁]

/-- Bound local scalar second differences by the residual on a larger square and the
global first-difference bound of the reflected field. -/
theorem localized_second_difference {R : ℕ} [NeZero R] {a A c d : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hc : 0 < c) (hd : 0 ≤ d)
    (K : Matrix (Site R R) (Site R R) ℝ) (hK : K.transpose = K)
    (htr : ∀ x y s, K (x+s) (y+s) = K x y)
    (hco : ∀ w, c*dirichlet w ≤ quadratic K w)
    (hdec : ∀ x y, |K x y| ≤ A*Real.exp (-a*siteDist x y))
    (u : Site R R → ℝ) (hv : ∀ x b, |u (x+step R R b)-u x| ≤ d)
    (o : Site R R) (r : ℕ) (b : Fin 2) :
    let v := fun x => u (x+step R R b)-u x
    let B := ball o (2*(r+2)+1)
    c/2*(∑ x ∈ ball o r, ∑ j : Fin 2, (v (x+step R R j)-v x)^2) ≤
      (1/(2*c)+1/2)*(∑ x ∈ B, ((K *ᵥ u) x)^2) +
        324*d^2*(A*GridStrip.moment a+1/2) := by
  let l := 2*(r+2)
  let v := fun x => u (x+step R R b)-u x
  let χ := fun x => cutoff o x (4*(l : ℝ))
  let B := ball o (l+1)
  have hl : (1 : ℝ) ≤ l := by norm_cast; dsimp [l]; omega
  have hℓ : 0 ≤ 2/(l : ℝ) := by positivity
  obtain ⟨hχ₁, hχ, hlip, hχB⟩ := cutoff_properties o r
  have hχlip (x : Site R R) : |χ (x-step R R b)-χ x| ≤ 2/(l : ℝ) := by
    have hstep := Bg.PathGeometry.dist_step_le (x-step R R b,b)
    rw [show (x-step R R b,b).1 + step R R b = x by simp] at hstep
    exact (hlip (x-step R R b) x).trans (mul_le_of_le_one_right hℓ (by exact_mod_cast hstep))
  have hcard : (B.card : ℝ) * ((2/(l : ℝ))*d)^2 ≤ 324*d^2 := by
    have hcount : (B.card : ℝ) ≤ (2*(l+1)+1 : ℝ)^2 := by
      exact_mod_cast ReplaceCaccioppoli.ball_card_bound o (l+1)
    have hdiv : (2*(l+1)+1 : ℝ)*(2/(l : ℝ)) ≤ 18 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hl]
    calc
      _ ≤ (2*(l+1)+1 : ℝ)^2*((2/(l : ℝ))*d)^2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ = ((2*(l+1)+1 : ℝ)*(2/(l : ℝ)))^2*d^2 := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hdiv 2).trans_eq
          (by norm_num)) (sq_nonneg _)
  have h₀ := localized_first_difference hK htr hco u χ b
  have h₁ := shifted_test_bound B v χ (K *ᵥ u) b hc hℓ (fun x => hv x b) hχ hχlip
    (fun x hx => ⟨(hχB x hx).1, (hχB x hx).2 b⟩)
  have h₂ := cutoff_commutator_bound ha hA hd K hK hdec B χ v
    (fun x hx => (hχB x hx).1) hlip (fun x => hv x b)
  have h₃ := mul_le_mul_of_nonneg_left (dirichlet_restrict o r v χ hχ₁)
    (show 0 ≤ c/2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hcard (show 0 ≤ A*GridStrip.moment a by
    exact mul_nonneg hA ((Finset.sum_nonneg fun _ (_ : _ ∈ Finset.univ) =>
      mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)).trans (GridStrip.sum_sq_exp_dist ha o)))
  change c/2*(∑ x ∈ ball o r, ∑ j : Fin 2, (v (x+step R R j)-v x)^2) ≤
    (1/(2*c)+1/2)*(∑ x ∈ B, ((K *ᵥ u) x)^2)+324*d^2*(A*GridStrip.moment a+1/2)
  have h₀' : c*dirichlet (fun x => χ x*v x) ≤
    (∑ x, (χ (x-step R R b)^2*v (x-step R R b)-χ x^2*v x)*(K *ᵥ u) x) +
      (∑ x, ∑ y, |K x y| * (χ x-χ y)^2 * |v x| * |v y|)/2 := h₀
  nlinarith only [h₀', h₁, h₂, h₃, h₄, hcard]

end SigmaModel.DelRefinementEstimates
