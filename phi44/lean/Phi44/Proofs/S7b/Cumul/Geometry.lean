module

public import Phi44.Defs.S7b.LocalFactor
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Levels.Geometry
public import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# Summing relative positions in Step 3

A fine site carrying the weight anchors the sum. The diameter decay then
sums all fine indices and scalar centres relative to that site. The block
sum of the anchor is the only sum that uses the hypothesis on the weights.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b M : ℕ} [NeZero b] [NeZero M]

/-- The block of the fine site used as the anchor of the geometric sum. -/
@[expose] public noncomputable def cumulantBlock (hb : Odd b) (x : TorusSite (b * M)) : TorusSite M :=
  capacityBlockIndex gaussianReferencePlaneWave hb x

private theorem coarse_anchor_dist (hb : Odd b) (a x : TorusSite (b * M)) (y : TorusSite M) :
    torusDist (cumulantBlock hb a) y ≤
      2 + 2 * (torusDist a x + torusDist x (scaleSite b y)) / b := by
  let z := cumulantBlock hb a
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : inBlock b z a := capacityBlockIndex_mem gaussianReferencePlaneWave hb a
  have h₀ := inBlock_dist1_lt z a hc
  have h₁ := levels_dist1_triangle (scaleSite b z) a (scaleSite b y)
  rw [torusDist1_scaleSite, levels_dist1_symm (scaleSite b z) a] at h₁
  have h₂ := levels_dist1_triangle a x (scaleSite b y)
  have h₁' : (b : ℝ) * (torusDist1 z y : ℝ) ≤
      (torusDist1 a (scaleSite b z) : ℝ) + (torusDist1 a (scaleSite b y) : ℝ) := by
    exact_mod_cast h₁
  have h₂' : (torusDist1 a (scaleSite b y) : ℝ) ≤
      (torusDist1 a x : ℝ) + (torusDist1 x (scaleSite b y) : ℝ) := by
    exact_mod_cast h₂
  have hs := mul_le_mul_of_nonneg_left (levels_dist_le_dist1 z y) hb₀.le
  have hax := convex_dist1_le a x
  have hxy := convex_dist1_le x (scaleSite b y)
  change torusDist z y ≤ _
  rw [← sub_le_iff_le_add', le_div_iff₀ hb₀]
  nlinarith only [hs, h₁', h₂', h₀, hax, hxy]

/-- The summand of the coarse growth envelope at an anchor block. -/
@[expose] public noncomputable def cumulantOutputAt {k : ℕ} (R L : ℝ)
    (y : Fin k → TorusSite M) (φ : TorusField M) (z : TorusSite M) : ℝ :=
  Real.exp (-R * ∑ i, torusDist z (y i)) *
    ∑ y', Real.exp (-R * torusDist z y' + L * |φ y'|)

private theorem cumulant_output_nonneg {k : ℕ} (R L : ℝ)
    (y : Fin k → TorusSite M) (φ : TorusField M) (z : TorusSite M) :
    0 ≤ cumulantOutputAt R L y φ z :=
  mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _)

private theorem cumulant_output_sum {k : ℕ} (R : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (y : Fin k → TorusSite M) (φ w : TorusField M) :
    ∑ z, w z * cumulantOutputAt R L y φ z = envGrowth R w y (L • φ) := by
  unfold envGrowth cumulantOutputAt
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hL, mul_assoc]

/-- The exponent budget at a fixed fine anchor, for all contracted indices
and a selected centre in the conditional growth factor. -/
private theorem anchor_kernel {k : ℕ} (hb : Odd b) {r₀ a R r c₀ : ℝ}
    (ha : 0 < a) (ha₀ : a ≤ r₀) (hr : a ≤ r / 2)
    (hc : r₀ ≤ c₀ / b) (hR : R = b * a / (4 * (k + 1)))
    (y : Fin k → TorusSite M) (φ : TorusField M) (L : ℝ)
    (u : TorusSite (b * M)) (x : Fin k → TorusSite (b * M))
    (v : TorusSite (b * M)) (D T : ℝ) (hT : 0 ≤ T)
    (hx : ∀ i, torusDist u (x i) ≤ D + T) (hv : torusDist u v ≤ D + T) :
    Real.exp (-a * D - (r / 2) * T - ∑ i, (c₀ / b) * torusDist (x i) (scaleSite b (y i))) *
      coarseGrowth b r₀ L v φ ≤
      Real.exp (2 * (k + 1) * R) * Real.exp (-(a / 2) * (D + T)) *
        cumulantOutputAt R L y φ (cumulantBlock hb u) := by
  let z := cumulantBlock hb u
  let e (i : Fin k) := torusDist (x i) (scaleSite b (y i))
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hrate : 2 * R / b = a / (2 * (k + 1)) := by
    rw [hR]
    field_simp
    ring
  have hre : 2 * R / b ≤ (c₀ / b) := by
    rw [hrate]
    refine (div_le_self ha.le ?_).trans (ha₀.trans hc)
    have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hrf : 2 * R / b ≤ r₀ / 2 := by
    rw [hrate]
    calc
      _ ≤ a / 2 := by
        apply div_le_div_of_nonneg_left ha.le (by norm_num)
        have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      _ ≤ _ := by linarith
  have hdist (w : TorusSite (b * M)) (y₀ : TorusSite M) (hw : torusDist u w ≤ D + T) :
      R * torusDist z y₀ ≤ 2 * R + (2 * R / b) * (D + T + torusDist w (scaleSite b y₀)) := by
    have hh := mul_le_mul_of_nonneg_left (coarse_anchor_dist hb u w y₀) hR₀
    apply hh.trans
    rw [show R * (2 + 2 * (torusDist u w + torusDist w (scaleSite b y₀)) / b) =
      2 * R + (2 * R / b) * (torusDist u w + torusDist w (scaleSite b y₀)) by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) (by positivity))
  have hsum : R * ∑ i, torusDist z (y i) ≤
      (k : ℝ) * (2 * R + (2 * R / b) * (D + T)) + (2 * R / b) * ∑ i, e i := by
    calc
      _ = ∑ i, R * torusDist z (y i) := mul_sum ..
      _ ≤ ∑ i, (2 * R + (2 * R / b) * (D + T + e i)) :=
        sum_le_sum fun i _ => hdist (x i) (y i) (hx i)
      _ = _ := by simp only [mul_add, ← add_assoc, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sum]
  have hcost (z' : TorusSite M) :
      R * (∑ i, torusDist z (y i)) + R * torusDist z z' ≤
        2 * (k + 1) * R + (a / 2) * (D + T) +
          (c₀ / b) * ∑ i, e i + (r₀ / 2) * torusDist v (scaleSite b z') := by
    have h₁ := hdist v z' hv
    have h₂ := mul_le_mul_of_nonneg_right hre (show 0 ≤ ∑ i, e i from
      sum_nonneg fun _ _ => coercive_dist_nonneg _ _)
    have h₃ := mul_le_mul_of_nonneg_right hrf (coercive_dist_nonneg v (scaleSite b z'))
    have h₄ : (k + 1 : ℝ) * (2 * R / b) = a / 2 := by rw [hrate]; field_simp
    calc
      _ ≤ (2 * (k + 1) * R + ((k + 1) * (2 * R / b)) * (D + T)) +
          (2 * R / b) * ∑ i, e i + (2 * R / b) * torusDist v (scaleSite b z') := by
        linarith only [hsum, h₁]
      _ ≤ _ := by rw [h₄]; linarith only [h₂, h₃]
  unfold coarseGrowth cumulantOutputAt
  simp only [mul_sum]
  apply sum_le_sum
  intro z' _
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [← mul_sum]
  have hrt := mul_le_mul_of_nonneg_right hr hT
  linarith only [hcost z', hrt]

/-- The uniform cost of summing all relative positions of one term. -/
@[expose] public noncomputable def cumulantPositionCost (H k : ℕ) (a R : ℝ) : ℝ :=
  Real.exp (2 * (k + 1) * R) * max 1 (convexExpMass (a / (2 * H))) ^ H

public theorem cumulant_position_cost_pos (H k : ℕ) (a R : ℝ) :
    0 < cumulantPositionCost H k a R := by
  unfold cumulantPositionCost
  exact mul_pos (Real.exp_pos _) (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)

public theorem cumulant_relative_sum {I : Type} [Fintype I] [DecidableEq I] {H k : ℕ} (hH : Fintype.card I ≤ H)
    (hH₀ : 0 < H) (hb : Odd b) {r₀ a R r c₀ : ℝ}
    (ha : 0 < a) (ha₀ : a ≤ r₀) (hr : a ≤ r / 2)
    (hc : r₀ ≤ c₀ / b) (hR : R = b * a / (4 * (k + 1)))
    (y : Fin k → TorusSite M) (φ : TorusField M) (L : ℝ)
    (ι : Fin k → I) (p v : I) (D : (I → TorusSite (b * M)) → ℝ)
    (hD : ∀ X i j, torusDist (X i) (X j) ≤ D X)
    (w : TorusField (b * M)) (hw : ∀ u, 0 ≤ w u) :
    (∑ X : I → TorusSite (b * M),
      (Real.exp (-a * D X - ∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i))) *
      coarseGrowth b r₀ L (X v) φ) * ∑ u, w u * Real.exp (-(r / 2) * torusDist (X p) u)) ≤
      cumulantPositionCost H k a R * ∑ u, w u * cumulantOutputAt R L y φ (cumulantBlock hb u) := by
  classical
  let τ := a / (2 * (H : ℝ))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let E (u : TorusSite (b * M)) := cumulantOutputAt R L y φ (cumulantBlock hb u)
  let d (X : I → TorusSite (b * M)) (u : TorusSite (b * M)) := torusDist (X p) u
  let S (X : I → TorusSite (b * M)) := ∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i))
  have hsum (u : TorusSite (b * M)) :
      (∑ X : I → TorusSite (b * M), Real.exp (-(a / 2) * (D X + d X u))) ≤
        max 1 (convexExpMass τ) ^ H := by
    have hdist (X : I → TorusSite (b * M)) (j : I) :
        torusDist u (X j) ≤ D X + d X u := by
      have hh := coercive_dist_triangle u (X p) (X j)
      rw [coercive_dist_comm u (X p)] at hh
      exact hh.trans (by linarith only [hD X p j])
    calc
      _ ≤ ∑ X : I → TorusSite (b * M), ∏ j, Real.exp (-τ * torusDist u (X j)) := by
        apply sum_le_sum
        intro X _
        rw [← Real.exp_sum, ← mul_sum]
        apply Real.exp_le_exp.mpr
        have h₁ := sum_le_sum fun j (_ : j ∈ (univ : Finset I)) => hdist X j
        rw [sum_const, card_univ, nsmul_eq_mul] at h₁
        have h₂ : (Fintype.card I : ℝ) * (D X + d X u) ≤ H * (D X + d X u) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hH)
            ((coercive_dist_nonneg u (X p)).trans (hdist X p))
        have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hτ.le
        have h₄ : τ * H = a / 2 := by dsimp only [τ]; field_simp
        rw [← mul_assoc, h₄] at h₃
        linarith only [h₃]
      _ = ∏ _ : I, ∑ x : TorusSite (b * M), Real.exp (-τ * torusDist u x) := by
        rw [Fintype.prod_sum]
      _ ≤ ∏ _ : I, max 1 (convexExpMass τ) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => Real.exp_nonneg _) fun _ _ =>
          (convex_sum_exp τ hτ u).trans (le_max_right _ _)
      _ ≤ _ := by
        rw [prod_const, card_univ]
        exact pow_le_pow_right₀ (le_max_left _ _) hH
  calc
    _ = ∑ u, w u * ∑ X : I → TorusSite (b * M),
        Real.exp (-a * D X - (r / 2) * d X u - S X) * coarseGrowth b r₀ L (X v) φ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun X _ => ?_
      change Real.exp (-a * D X - S X) * coarseGrowth b r₀ L (X v) φ *
        (w u * Real.exp (-(r / 2) * d X u)) = _
      rw [show -a * D X - (r / 2) * d X u - S X =
        (-a * D X - S X) + (-(r / 2) * d X u) by ring, Real.exp_add]
      ring
    _ ≤ ∑ u, w u * (Real.exp (2 * (k + 1) * R) *
        (max 1 (convexExpMass τ) ^ H * E u)) := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hw u)
      have hd (X : I → TorusSite (b * M)) (i : I) :
          torusDist u (X i) ≤ D X + d X u := by
        have ht := coercive_dist_triangle u (X p) (X i)
        rw [coercive_dist_comm u (X p)] at ht
        exact ht.trans (by linarith only [hD X p i])
      calc
        _ ≤ ∑ X : I → TorusSite (b * M), Real.exp (2 * (k + 1) * R) *
            (Real.exp (-(a / 2) * (D X + d X u)) * E u) := by
          refine sum_le_sum fun X _ => ?_
          rw [← mul_assoc]
          exact anchor_kernel hb ha ha₀ hr hc hR y φ L u (X ∘ ι) (X v) (D X) (d X u)
            (coercive_dist_nonneg _ _) (fun i => hd X (ι i)) (hd X v)
        _ ≤ _ := by
          rw [← mul_sum, ← sum_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsum u)
            (cumulant_output_nonneg ..)) (Real.exp_nonneg _)
    _ = _ := by
      unfold cumulantPositionCost
      simp only [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      dsimp only [E, τ]
      ring

/-- Jensen on each odd block transfers the anchor weights using the block mean. -/
public theorem cumulant_block_weight {k : ℕ} (hb : Odd b) {R L σ Cbar : ℝ}
    (hL : 0 ≤ L) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hC : 1 ≤ Cbar)
    (w : TorusField (b * M)) (wbar : TorusField M) (hw : IsWeight w) (hwbar : IsWeight wbar)
    (hmean : ∀ z, ((b : ℝ) ^ 4)⁻¹ * ∑ u ∈ univ.filter (inBlock b z), w u ≤ Cbar * wbar z)
    (y : Fin k → TorusSite M) (φ : TorusField M) :
    ∑ u, w u ^ σ * cumulantOutputAt R L y φ (cumulantBlock hb u) ≤
      ((b : ℝ) ^ 4 * Cbar) * envGrowth R (fun z => wbar z ^ σ) y (L • φ) := by
  classical
  have hb₀ : (0 : ℝ) < (b : ℝ) ^ 4 := by have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b); positivity
  have hblock (z : TorusSite M) :
      ∑ u ∈ univ.filter (inBlock b z), w u ^ σ ≤ (b : ℝ) ^ 4 * Cbar * wbar z ^ σ := by
    let B := univ.filter (inBlock b z)
    let t := ((b : ℝ) ^ 4)⁻¹
    have hc : B.card = b ^ 4 := blockAvg_block_card gaussianReferencePlaneWave b M hb z
    have ht : 0 < t := inv_pos.mpr hb₀
    have hs : ∑ _ ∈ B, t = 1 := by
      rw [sum_const, nsmul_eq_mul, hc, Nat.cast_pow]
      exact mul_inv_cancel₀ hb₀.ne'
    have hJ := (Real.concaveOn_rpow hσ.1 hσ.2).le_map_sum
      (t := B) (w := fun _ => t) (p := w) (fun _ _ => ht.le) hs (fun u _ => (hw u).1)
    have hpow : (Cbar * wbar z) ^ σ ≤ Cbar * wbar z ^ σ := by
      rw [Real.mul_rpow (by linarith : 0 ≤ Cbar) (hwbar z).1]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hσ.2)
        (Real.rpow_nonneg (hwbar z).1 _)
    simp only [smul_eq_mul, ← mul_sum] at hJ
    have hm := Real.rpow_le_rpow (mul_nonneg ht.le (sum_nonneg fun u _ => (hw u).1))
      (hmean z) hσ.1
    have h := mul_le_mul_of_nonneg_left (hJ.trans (hm.trans hpow)) hb₀.le
    rw [← mul_assoc, mul_inv_cancel₀ hb₀.ne', one_mul] at h
    simpa only [mul_assoc] using h
  rw [← capacity_sum_by_block_of gaussianReferencePlaneWave hb, ← cumulant_output_sum R hL]
  calc
    _ = ∑ z, (∑ u ∈ univ.filter (inBlock b z), w u ^ σ) * cumulantOutputAt R L y φ z := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [show cumulantBlock hb u = z from
        capacityBlockIndex_eq gaussianReferencePlaneWave hb (mem_filter.mp hu).2]
    _ ≤ ∑ z, ((b : ℝ) ^ 4 * Cbar * wbar z ^ σ) * cumulantOutputAt R L y φ z :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hblock z) (cumulant_output_nonneg ..)
    _ = _ := by simp only [mul_sum, mul_assoc]

end Phi44.Proofs
