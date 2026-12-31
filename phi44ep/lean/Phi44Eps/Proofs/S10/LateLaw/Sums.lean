module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Calculus.Transport
public import Phi44Eps.Proofs.S7.Bounds.Absolute
public import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned

/-!
# Sums over the lattice with the weight of `‖·‖₁`

Paper `paper/phi44eps.tex`, lines 3416 and 3588–3601. For the measures of Section 7 the norm `‖·‖₁` is a sum over the lattice with the weight `(1 + diam)^400` in units of the length. Here this sum is bounded for a star,
a pair of stars and a contact.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LateFixed

open Present KernelNorm

variable {m : ℕ} {R : ℝ}

/-- The weight `(1 + |y|/R)^400` of one displacement. -/
@[expose] noncomputable def siteWeight (R : ℝ) (y : Site) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖scaledSite R y‖) ^ 400)

/-- `∑_y |q(y)| (1 + |y|/R)^400`. -/
@[expose] noncomputable def siteSum (R : ℝ) (q : Site → ℝ) : ℝ≥0∞ := ∑' y, ENNReal.ofReal |q y| * siteWeight R y

/-- The weight `(1 + diam)^400` of a configuration in units of the length. -/
@[expose] noncomputable def shapeSize (R : ℝ) (x : Fin m → Site) : ℝ≥0∞ := weight fun i => scaledSite R (x i)

/-- `∑_x |w(x)| (1 + diam(x)/R)^400` over the configurations modulo translations. -/
@[expose] noncomputable def shapeSum (R : ℝ) (w : (Fin m → Site) → ℝ) : ℝ≥0∞ := ∑' x : PinnedFamily Site m, ENNReal.ofReal |w x.1| * shapeSize R x.1

theorem shift_shapeSize : Shift (shapeSize R : (Fin m → Site) → ℝ≥0∞) := fun x c => by
  simp only [shapeSize, scaled_add]
  exact weight_add _ _

/-! ### Trees -/

private theorem one_le_norm_prod {ι : Type*} (s : Finset ι) (v : ι → Space) : 1 ≤ ∏ j ∈ s, (1 + ‖v j‖) := by
  have h := prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (g := fun j => 1 + ‖v j‖) (fun j _ => zero_le_one) fun j _ => le_add_of_nonneg_right (norm_nonneg _)
  rwa [prod_const_one] at h

private theorem norm_le_prod {ι : Type*} [Fintype ι] (v : ι → Space) (i : ι) : 1 + ‖v i‖ ≤ ∏ j, (1 + ‖v j‖) := by
  classical
  rw [← mul_prod_erase univ (fun j => 1 + ‖v j‖) (mem_univ i)]
  exact le_mul_of_one_le_right (by positivity) (one_le_norm_prod _ v)

/-- The size of a configuration whose points are near a centre. -/
theorem shapeSize_le (x : Fin m → Site) (c : Space) {X : ℝ} (h : ∀ i, 1 + ‖scaledSite R (x i) - c‖ ≤ X) (hX : 1 ≤ X) : shapeSize R x ≤ ENNReal.ofReal (2 ^ 400) * ENNReal.ofReal (X ^ 400) := by
  refine weight_le zero_le_two ?_
  have h1 : configDiam (fun i => scaledSite R (x i)) ≤ 2 * (X - 1) := configDiam_le (by linarith) fun i j => by
    have h2 := norm_sub_le_norm_sub_add_norm_sub (scaledSite R (x i)) c (scaledSite R (x j))
    have h3 := h i
    have h4 := h j
    rw [norm_sub_rev] at h4
    linarith
  linarith

/-- The size of a configuration in terms of the distances of its points. -/
theorem shapeSize_le_dist (hm : 0 < m) (hR : 0 < R) (x : Fin m → Site) :
    shapeSize R x ≤ ENNReal.ofReal (3 ^ 400) * (1 + ∑ i, ∑ j, ENNReal.ofReal (R⁻¹ ^ 400) * ENNReal.ofReal (siteNorm (x i - x j) ^ 400)) := by
  have : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, hm⟩, ⟨0, hm⟩⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin m × Fin m => ‖scaledSite R (x p.1) - scaledSite R (x p.2)‖
  set d := ‖scaledSite R (x p.1) - scaledSite R (x p.2)‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1 : configDiam (fun i => scaledSite R (x i)) ≤ d := configDiam_le hd0 fun i j => hp (i, j)
  have h2 : (1 + configDiam fun i => scaledSite R (x i)) ^ 400 ≤ 3 ^ 400 * (1 + d ^ 400) := by
    refine (pow_le_pow_left₀ (by linarith [configDiam_nonneg fun i => scaledSite R (x i)]) (add_le_add_right h1 1) 400).trans ?_
    have h := three_add_pow_le 400 zero_le_one hd0 le_rfl
    simpa using h
  have h3 (i j : Fin m) : ENNReal.ofReal (R⁻¹ ^ 400) * ENNReal.ofReal (siteNorm (x i - x j) ^ 400) = ENNReal.ofReal (‖scaledSite R (x i) - scaledSite R (x j)‖ ^ 400) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← norm_scaled hR, LatticeOps.scaledSite_sub]
  rw [shapeSize, weight_eq]
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (pow_nonneg hd0 _), ENNReal.ofReal_one]
  refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
  simp only [h3]
  exact (single_le_sum (f := fun j => ENNReal.ofReal (‖scaledSite R (x p.1) - scaledSite R (x j)‖ ^ 400)) (fun _ _ => zero_le) (mem_univ p.2)).trans
    (single_le_sum (f := fun i => ∑ j, ENNReal.ofReal (‖scaledSite R (x i) - scaledSite R (x j)‖ ^ 400)) (fun _ _ => zero_le) (mem_univ p.1))

theorem shapeSize_star_le (v : Fin m → Site) : shapeSize R v ≤ ENNReal.ofReal (2 ^ 400) * ∏ i, siteWeight R (v i) := by
  refine (shapeSize_le (X := ∏ i, (1 + ‖scaledSite R (v i)‖)) v 0 (fun i => ?_) ?_).trans_eq ?_
  · rw [sub_zero]
    exact norm_le_prod (fun i => scaledSite R (v i)) i
  · exact one_le_norm_prod univ fun i => scaledSite R (v i)
  · rw [← prod_pow, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    rfl

theorem shapeSum_star_le (hm : 0 < m) (q : Fin m → Site → ℝ) : shapeSum R (starShape q) ≤ ENNReal.ofReal (2 ^ 400) * ∏ i, siteSum R (q i) := by
  rw [shapeSum, tsum_pinned hm fun x => ENNReal.ofReal |starShape q x| * shapeSize R x]
  refine (tsum_star_le q shift_shapeSize _).trans ?_
  have h1 (v : Fin m → Site) : (∏ i, ENNReal.ofReal |q i (v i)|) * shapeSize R v ≤ ENNReal.ofReal (2 ^ 400) * ∏ i, ENNReal.ofReal |q i (v i)| * siteWeight R (v i) := by
    rw [prod_mul_distrib, mul_left_comm]
    exact mul_le_mul' le_rfl (shapeSize_star_le v)
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_prod_maps fun i y => ENNReal.ofReal |q i y| * siteWeight R y]
  rfl

private theorem shapeSize_pair_le (B : Finset (Fin m)) (x : Fin m → Site) (a b : Site) :
    shapeSize R x ≤ ENNReal.ofReal (2 ^ 400) * (siteWeight R (b - a) * ∏ i, siteWeight R (x i - if i ∈ B then a else b)) := by
  have hP : 1 ≤ ∏ i, (1 + ‖scaledSite R (x i - if i ∈ B then a else b)‖) := one_le_norm_prod univ fun i => scaledSite R (x i - if i ∈ B then a else b)
  refine (shapeSize_le (X := (1 + ‖scaledSite R (b - a)‖) * ∏ i, (1 + ‖scaledSite R (x i - if i ∈ B then a else b)‖)) x (scaledSite R a) (fun i => ?_) ?_).trans_eq ?_
  · have h1 := norm_le_prod (fun i => scaledSite R (x i - if i ∈ B then a else b)) i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h0 := norm_nonneg (scaledSite R (b - a))
    split_ifs with hi
    · rw [← LatticeOps.scaledSite_sub R (x i) a]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right h0)
    · rw [LatticeOps.scaledSite_sub] at h0 ⊢
      rw [LatticeOps.scaledSite_sub]
      have h2 := norm_sub_le_norm_sub_add_norm_sub (scaledSite R (x i)) (scaledSite R b) (scaledSite R a)
      nlinarith [norm_nonneg (scaledSite R (x i) - scaledSite R b)]
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) hP
  · rw [mul_pow, ← prod_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    rfl

theorem shapeSum_pair_le (B : Finset (Fin m)) (q₀ : Site → ℝ) (q : Fin m → Site → ℝ) {i₀ : Fin m} (h₀ : i₀ ∈ B) :
    shapeSum R (pairShape B q₀ q) ≤ ENNReal.ofReal (2 ^ 400) * (siteSum R q₀ * ∏ i, siteSum R (q i)) := by
  have hs : Shift fun x : Fin m → Site => ENNReal.ofReal |pairShape B q₀ q x| * shapeSize R x := fun x c => by
    change ENNReal.ofReal |pairShape B q₀ q fun i => x i + c| * shapeSize R (fun i => x i + c) = _
    rw [shift_shapeSize x c]
    congr 3
    rw [pairShape, ← ((Equiv.addRight c).prodCongr (Equiv.addRight c)).tsum_eq]
    refine tsum_congr fun p => ?_
    change q₀ (p.2 + c - (p.1 + c)) * ∏ i, q i (x i + c - if i ∈ B then p.1 + c else p.2 + c) = _
    rw [add_sub_add_right_eq_sub]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> rw [add_sub_add_right_eq_sub]
  rw [shapeSum, tsum_pinned (Nat.zero_lt_of_lt i₀.2) fun x => ENNReal.ofReal |pairShape B q₀ q x| * shapeSize R x, tsum_pinMove hs _ i₀]
  have h1 (x : Pin i₀) : ENNReal.ofReal |pairShape B q₀ q x.1| * shapeSize R x.1 ≤ ∑' p : Site × Site, ENNReal.ofReal (2 ^ 400) *
      ((ENNReal.ofReal |q₀ (p.2 - p.1)| * siteWeight R (p.2 - p.1)) *
        ∏ i, ENNReal.ofReal |q i (x.1 i - if i ∈ B then p.1 else p.2)| * siteWeight R (x.1 i - if i ∈ B then p.1 else p.2)) := by
    refine (mul_le_mul' (ofReal_abs_tsum_le _) le_rfl).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => (mul_le_mul' le_rfl (shapeSize_pair_le B x.1 p.1 p.2)).trans_eq ?_
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), abs_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => abs_nonneg _, prod_mul_distrib]
    ring
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [← ENNReal.tsum_prod' (f := fun p : Pin i₀ × Site × Site => ENNReal.ofReal (2 ^ 400) *
      ((ENNReal.ofReal |q₀ (p.2.2 - p.2.1)| * siteWeight R (p.2.2 - p.2.1)) *
        ∏ i, ENNReal.ofReal |q i (p.1.1 i - if i ∈ B then p.2.1 else p.2.2)| * siteWeight R (p.1.1 i - if i ∈ B then p.2.1 else p.2.2))), ENNReal.tsum_mul_left]
  congr 1
  refine ((pairEquiv B i₀ h₀).tsum_eq fun v : Site × (Fin m → Site) => (ENNReal.ofReal |q₀ v.1| * siteWeight R v.1) * ∏ i, ENNReal.ofReal |q i (v.2 i)| * siteWeight R (v.2 i)).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [tsum_prod_maps fun i y => ENNReal.ofReal |q i y| * siteWeight R y]
  rfl

/-! ### Linear operations -/

theorem shapeSum_mono {w w' : (Fin m → Site) → ℝ} {c : ℝ≥0∞} (h : ∀ x, ENNReal.ofReal |w x| ≤ c * ENNReal.ofReal |w' x|) : shapeSum R w ≤ c * shapeSum R w' := by
  rw [shapeSum, shapeSum, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => (mul_le_mul' (h x.1) le_rfl).trans_eq (mul_assoc _ _ _)

theorem shapeSum_const_mul (c : ℝ) (w : (Fin m → Site) → ℝ) : shapeSum R (fun x => c * w x) ≤ ENNReal.ofReal |c| * shapeSum R w :=
  shapeSum_mono fun x => by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]

theorem shapeSum_sub_le (w w' : (Fin m → Site) → ℝ) : shapeSum R (fun x => w x - w' x) ≤ shapeSum R w + shapeSum R w' := by
  rw [shapeSum, shapeSum, shapeSum, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← add_mul, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (abs_sub _ _)) le_rfl

theorem shapeSum_sum_le {κ : Type*} (s : Finset κ) (w : κ → (Fin m → Site) → ℝ) : shapeSum R (fun x => ∑ k ∈ s, w k x) ≤ ∑ k ∈ s, shapeSum R (w k) := by
  simp only [shapeSum]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)) le_rfl

/-! ### The signed measures -/

theorem summable_of_shapeSum {w : (Fin m → Site) → ℝ} (h : shapeSum R w ≠ ⊤) : Summable fun x : PinnedFamily Site m => |w x.1| :=
  (summable_of_ofReal (fun x : PinnedFamily Site m => abs_nonneg (w x.1)) h (ENNReal.tsum_le_tsum fun _ => le_mul_of_one_le_right zero_le (one_le_weight _))).1

/-- `‖·‖₁` of a lattice measure. -/
theorem configNormOne_lattice_le {w : (Fin m → Site) → ℝ} (h : shapeSum R w ≠ ⊤) : configNormOne (latticeMeasure R w).variation ≤ shapeSum R w := by
  have h1 := LatticeOps.lintegral_variation_atoms_le (summable_of_shapeSum h) (fun x : PinnedFamily Site m => fun i => scaledSite R (x.1 i)) (f := weight)
  simp only [configNormOne, ← weight_eq]
  exact h1

end Phi44Eps.Proofs.LateFixed
