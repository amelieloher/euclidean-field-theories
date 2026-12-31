module

public import SigmaModel.Proofs.Compact.Force.Geometry
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry

/-! # Fine and coarse summation for RegularSizeEstimate (P2:L2641, L2661–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact BigOperators

private theorem diameter_le_twice_sum {R m : ℕ} (I : Fin m → Site R R) (x : Site R R) :
    diameter I ≤ 2 * ∑ i, siteDist x (I i) := by
  classical
  apply CompactQuartic.diameter_le
  intro i j
  have hi := Finset.single_le_sum (f := fun i => siteDist x (I i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun i => siteDist x (I i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have ht := Bg.PathGeometry.dist_triangle (I i) x (I j)
  rw [Bg.PathGeometry.dist_comm (I i) x] at ht
  omega

private theorem fine_exponents {R n : ℕ} {a c : ℝ} (hc : 0 ≤ c)
    (hscale : (n : ℝ) * (a + c) ≤ (2 * (n : ℝ)) * c)
    (x : Site R R) (Z : Fin n → Site R R) :
    -(2 * (n : ℝ) * c) * diameter (Fin.cons x Z) +
        ∑ i, a * (siteDist x (Z i) : ℝ) ≤
      ∑ i, -c * (siteDist x (Z i) : ℝ) := by
  have he (i : Fin n) : (siteDist x (Z i) : ℝ) ≤ diameter (Fin.cons x Z) := by
    have h := CompactQuartic.dist_le_diameter (Fin.cons x Z) 0 i.succ
    exact_mod_cast (show siteDist x (Z i) ≤ diameter (Fin.cons x Z) by simpa using h)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hs : (∑ i, (siteDist x (Z i) : ℝ)) ≤ (n : ℝ) * diameter (Fin.cons x Z) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)
  by_cases han : 0 ≤ a + c
  · have hb := mul_le_mul_of_nonneg_left hs han
    have hh := mul_le_mul_of_nonneg_right hscale
      (Nat.cast_nonneg (diameter (Fin.cons x Z)))
    linarith
  · have hb : (a + c) * ∑ i, (siteDist x (Z i) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge han) (by positivity)
    have hh : 0 ≤ (2 * (n : ℝ) * c) * diameter (Fin.cons x Z) := by positivity
    linarith


/-- Reserve the fine diameter decay for the products of path lengths in the
rotation subtraction. The bound is uniform in the fine torus. -/
theorem fine_difference_sum (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≤ c, ∀ (R : ℕ) [NeZero R] (x : Site R R),
      (∑ Z : Fin n → Site R R,
        Real.exp (-(2 * (n : ℝ) * c) * diameter (Fin.cons x Z) +
          ∑ i, a * (siteDist x (Z i) : ℝ)) *
        ∏ i, (siteDist x (Z i) : ℝ)) ≤ C := by
  obtain ⟨B, hB, hmass⟩ := CompactForce.radial_moment c hc 1
  refine ⟨B^n, by positivity, ?_⟩
  intro a ha R _ x
  classical
  let w (y : Site R R) := (1 + (siteDist x y : ℝ)) * Real.exp (-c * siteDist x y)
  have hscale : (n : ℝ) * (a + c) ≤ (2 * (n : ℝ)) * c := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_right ha c) (Nat.cast_nonneg n)
    linarith
  calc
    _ ≤ ∑ Z : Fin n → Site R R, ∏ i, w (Z i) := by
      apply Finset.sum_le_sum
      intro Z _
      have he := Real.exp_le_exp.mpr (fine_exponents hc.le hscale x Z)
      calc
        _ ≤ Real.exp (∑ i, -c * (siteDist x (Z i) : ℝ)) *
            ∏ i, (siteDist x (Z i) : ℝ) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = ∏ i, (siteDist x (Z i) : ℝ) * Real.exp (-c * siteDist x (Z i)) := by
          rw [Real.exp_sum, Finset.prod_mul_distrib, mul_comm]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
    _ = ∏ _i : Fin n, ∑ y, w y := (Fintype.prod_sum (fun _ y => w y)).symm
    _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp [w]; positivity)
      (fun _ _ => by simpa only [w, pow_one] using hmass R x)
    _ = B^n := by simp


/-- Sum the first fine site after the other slots have been summed in the fine metric. -/
theorem coarse_anchor_mass {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → ∀ {m : ℕ} (I : Fin (m+1) → g.Y),
      (∑ x : g.X, Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ))) ≤
        C * (g.L : ℝ)^2 * Real.exp (-(a/4) * diameter I) := by
  let P := DriftHighPrediction.latticeExpSum (a/2)
  have hP : 0 < P := DriftHighPrediction.latticeExpSum_pos (by positivity)
  refine ⟨4 * P, by positivity, ?_⟩
  intro g hg m I
  classical
  let r := Real.exp (-(a/4) * diameter I)
  have hsum (x : g.X) :
      -a * (∑ i, (siteDist (g.index x) (I i) : ℝ)) ≤
        -(a/4) * diameter I - (a/2) * siteDist (g.index x) (I 0) := by
    have hdiam : (diameter I : ℝ) ≤ 2 * ∑ i, (siteDist (g.index x) (I i) : ℝ) := by
      exact_mod_cast diameter_le_twice_sum I (g.index x)
    have hfirst : (siteDist (g.index x) (I 0) : ℝ) ≤
        ∑ i, (siteDist (g.index x) (I i) : ℝ) :=
      Finset.single_le_sum (f := fun i => (siteDist (g.index x) (I i) : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ (0 : Fin (m+1)))
    nlinarith
  have hm := CompactMinimumTools.fine_exp_mass g _
    (CompactMinimumComparison.block_card_bound g hg) (by positivity : 0 < a/2) (I 0)
  have hL : 1 ≤ (g.L : ℝ) := by exact_mod_cast (show 1 ≤ g.L by have := hg.2.1; omega)
  calc
    _ ≤ ∑ x : g.X, r * Real.exp (-(a/2) * siteDist (g.index x) (I 0)) := by
      apply Finset.sum_le_sum
      intro x _
      dsimp only [r]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hsum x])
    _ ≤ r * ((g.L + 1 : ℕ)^2 : ℕ) * P := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ ≤ _ := by
      have hcard : ((((g.L + 1 : ℕ)^2 : ℕ)) : ℝ) ≤ 4 * (g.L : ℝ)^2 := by
        push_cast
        nlinarith
      calc
        _ = ((((g.L + 1 : ℕ)^2 : ℕ)) : ℝ) * (P * r) := by ring
        _ ≤ 4 * (g.L : ℝ)^2 * (P * r) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hP.le (Real.exp_nonneg _))
        _ = _ := by ring


/-- Sum the weights of the highest-order term after subtracting one common
rotation in each slot past the first. The constant precedes the block side. -/
theorem highest_order_weight_sum (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → a / g.L ≤ c → ∀ (I : Fin (n+1) → g.Y),
      (∑ x : g.X, ∑ Z : Fin n → g.X,
        Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ)) *
        (Real.exp (-(2 * (n : ℝ) * c) * diameter (Fin.cons x Z) +
            ∑ i, a / g.L * (siteDist x (Z i) : ℝ)) *
          ∏ i, (siteDist x (Z i) : ℝ)) / (g.L : ℝ)^n) ≤
        C * ((g.L : ℝ)^2 / (g.L : ℝ)^n) * Real.exp (-(a/4) * diameter I) := by
  obtain ⟨C₁, hC₁, hsum₁⟩ := fine_difference_sum n hc
  obtain ⟨C₂, hC₂, hsum₂⟩ := coarse_anchor_mass ha
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro g hg hscale I
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  classical
  calc
    _ ≤ ∑ x : g.X, Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ)) *
          C₁ / (g.L : ℝ)^n := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsum₁ _ hscale g.fine x) (Real.exp_nonneg _))
        (pow_nonneg hL.le _)
    _ = (∑ x : g.X, Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ))) *
          (C₁ / (g.L : ℝ)^n) := by simp only [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
    _ ≤ (C₂ * (g.L : ℝ)^2 * Real.exp (-(a/4) * diameter I)) * (C₁ / (g.L : ℝ)^n) :=
      mul_le_mul_of_nonneg_right (hsum₂ g hg I) (by positivity)
    _ = _ := by ring


/-- The incoming fine diameter decay yields a fixed block-scale rate once
`L*csp` is bounded below. -/
theorem coarse_diameter_decay {g : Grid} (hg : g.Legal) {s r : ℝ}
    (hr : 0 ≤ r) (hscale : r ≤ s * g.L)
    {m : ℕ} (I : Fin m → g.X) :
    Real.exp (-s * diameter I) ≤
      Real.exp (2*r) * Real.exp (-r * diameter (g.index ∘ I)) := by
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hd (j k : Fin m) : (siteDist (g.index (I j)) (g.index (I k)) : ℝ) ≤
      (diameter I : ℝ)/g.L + 2 := by
    have h := Pred.Distance.finite_index_dist g hg (I j) (I k)
    have hj : (siteDist (I j) (I k) : ℝ) ≤ diameter I := by
      exact_mod_cast CompactQuartic.dist_le_diameter I j k
    have hd' : (siteDist (g.index (I j)) (g.index (I k)) : ℝ) - 2 ≤
        (diameter I : ℝ)/g.L := (le_div_iff₀ hL).mpr (by
      rw [mul_comm]
      exact h.trans hj)
    linarith
  have hc : (diameter (g.index ∘ I) : ℝ) ≤ (diameter I : ℝ)/g.L + 2 := by
    let T := (diameter I : ℝ)/g.L + 2
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have h : diameter (g.index ∘ I) ≤ ⌊T⌋₊ :=
      CompactQuartic.diameter_le (g.index ∘ I) (fun j k => (Nat.le_floor_iff hT).mpr (hd j k))
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hT)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsr : r/g.L ≤ s := (div_le_iff₀ hL).mpr hscale
  have h₁ := mul_le_mul_of_nonneg_left hc hr
  have h₂ := mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg (diameter I))
  rw [mul_add, mul_div_left_comm] at h₁
  linarith


end SigmaModel.RegularSizeEstimate
