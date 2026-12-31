module

public import SigmaModel.Proofs.Grad.PathEstimates.Local
import SigmaModel.Proofs.Compact.LocalCentres.Offsets
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Sums of the path estimates
For `GradPathEstimates.Stmt` (P2:L3348–3355): Jensen for the exponential averages, the sum of
the squared convolutions, the weighted sum of the velocities, and the passage from coarse sites
to the sites of a legal grid. No count of paths is needed: the increments along a path are
bounded by a convolution at a smaller rate.
-/

public section

namespace SigmaModel.GradPathEstimates

open Bg Grad Compact

/-- Jensen for a nonnegative kernel of mass at most `B`. -/
theorem rpow_sum_mul_le {ι : Type*} (s : Finset ι) (K h : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hh : ∀ i, 0 ≤ h i) {p B : ℝ} (hp : 1 ≤ p) (hB : ∑ i ∈ s, K i ≤ B) :
    (∑ i ∈ s, K i * h i) ^ p ≤ B ^ (p - 1) * ∑ i ∈ s, K i * h i ^ p := by
  have hp0 : 0 < p := by linarith
  have hS : 0 ≤ ∑ i ∈ s, K i := Finset.sum_nonneg fun i _ => hK i
  have hT : 0 ≤ ∑ i ∈ s, K i * h i ^ p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (Real.rpow_nonneg (hh i) _)
  have h0 := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hh i))
    (Real.inner_le_weight_mul_Lp_of_nonneg s hp K h hK hh) hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hS _) (Real.rpow_nonneg hT _), ← Real.rpow_mul hS,
    ← Real.rpow_mul hT, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
    show (1 - p⁻¹) * p = p - 1 by field_simp] at h0
  exact h0.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hS hB (by linarith)) hT)

variable {R n : ℕ} [NeZero R] {τ : ℝ} {V : Config (Site R R) n} {w : Site R R → Amb n}

/-- A sum of exponential averages is bounded by the sum. -/
theorem sum_conv_le {α B : ℝ}
    (hB : ∀ o : Site R R, ∑ y, Real.exp (-α * siteDist o y) ≤ B)
    (f : Site R R → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x, ∑ y, Real.exp (-α * siteDist x y) * f y ≤ B * ∑ y, f y := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf y)
  simp only [PathGeometry.dist_comm _ y]
  exact hB y

/-- The squared convolutions are bounded by the projected edge form (L3355). -/
theorem sum_bvar_sq_le {α B : ℝ}
    (hB : ∀ o : Site R R, ∑ y, Real.exp (-α * siteDist o y) ≤ B) :
    ∑ x, bvar α V w x ^ 2 ≤ B ^ 2 * edgeForm V w := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (hB 0)
  have hsq (y : Site R R) : dvar V w y ^ 2 = projectedEdge V w y :=
    Real.sq_sqrt (projectedEdge_nonneg y)
  have h (x : Site R R) : bvar α V w x ^ 2 ≤
      B * ∑ y, Real.exp (-α * siteDist x y) * projectedEdge V w y := by
    have h := rpow_sum_mul_le Finset.univ (fun y => Real.exp (-α * siteDist x y)) (dvar V w)
      (fun _ => Real.exp_nonneg _) dvar_nonneg (p := 2) one_le_two (hB x)
    norm_num only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
    simpa only [bvar, hsq] using h
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [← Finset.mul_sum, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_conv_le hB _ projectedEdge_nonneg) hB0

/-- On a chart the edge variation is of the order of its size. -/
theorem edgeVar_le (hτ : 0 ≤ τ) (hV : V ∈ Compact.chart τ) {B : ℝ}
    (hB : ∀ o : Site R R, ∑ y, Real.exp (-1 * siteDist o y) ≤ B) (x : Site R R) :
    edgeVariation (Bg.ambientConfig V) x ≤ Real.sqrt (Real.exp 1 * B) * τ := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (hB 0)
  have h (y : Site R R) : (if siteDist x y = 1 then
      ‖Bg.ambientConfig V y - Bg.ambientConfig V x‖ ^ 2 else 0) ≤
      Real.exp 1 * τ ^ 2 * Real.exp (-1 * siteDist x y) := by
    split_ifs with h
    · rw [h, mul_right_comm, ← Real.exp_add]
      norm_num
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_sub_rev]
      exact (norm_sub_lt_of_dist_one hV h).le
    · positivity
  have hs : (∑ y, if siteDist x y = 1 then
      ‖Bg.ambientConfig V y - Bg.ambientConfig V x‖ ^ 2 else 0) ≤ Real.exp 1 * B * τ ^ 2 := by
    refine (Finset.sum_le_sum fun y _ => h y).trans ?_
    rw [← Finset.mul_sum, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB x) (Real.exp_nonneg _)) (sq_nonneg _)
  refine (Real.sqrt_le_sqrt hs).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (Real.exp_nonneg _) hB0), Real.sqrt_sq hτ]

/-- The velocities weighted by an exponential average around a site (reverse path, L3348). -/
theorem sum_exp_velocity_le (hτ : 0 ≤ τ) (hw : Tangent V w) (hV : V ∈ Compact.chart τ)
    (h1 : ∀ x y, siteDist x y = 1 → ‖(V x : Amb n) - V y‖ ≤ 1) {α B : ℝ} (hα : 0 ≤ α)
    (hτα : 8 * τ ≤ α)
    (hB : ∀ o : Site R R, ∑ y, Real.exp (-(α / 2) * siteDist o y) ≤ B) (y : Site R R) :
    ∑ x, Real.exp (-α * siteDist x y) * ‖w x‖ ^ 2 ≤
      2 * B * (‖w y‖ ^ 2 + bvar (α / 8) V w y ^ 2) := by
  set S := bvar (α / 8) V w y with hS
  have h (x : Site R R) : Real.exp (-α * siteDist x y) * ‖w x‖ ^ 2 ≤
      2 * (‖w y‖ ^ 2 + S ^ 2) * Real.exp (-(α / 2) * siteDist y x) := by
    rw [PathGeometry.dist_comm x y]
    have hv := norm_velocity_le hτ hw hV h1 (β := α / 8) (by linarith) y x
    set r : ℝ := (siteDist y x : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hv2 : ‖w x‖ ^ 2 ≤
        Real.exp ((τ + α / 8) * r) ^ 2 * (2 * (‖w y‖ ^ 2 + S ^ 2)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (add_sq_le) (sq_nonneg _)
    have he : Real.exp (-α * r) * Real.exp ((τ + α / 8) * r) ^ 2 ≤
        Real.exp (-(α / 2) * r) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (by linarith : 0 ≤ α / 4 - 2 * τ) hr0]
    calc Real.exp (-α * r) * ‖w x‖ ^ 2
        ≤ Real.exp (-α * r) *
          (Real.exp ((τ + α / 8) * r) ^ 2 * (2 * (‖w y‖ ^ 2 + S ^ 2))) :=
          mul_le_mul_of_nonneg_left hv2 (Real.exp_nonneg _)
      _ = Real.exp (-α * r) * Real.exp ((τ + α / 8) * r) ^ 2 *
          (2 * (‖w y‖ ^ 2 + S ^ 2)) := by ring
      _ ≤ Real.exp (-(α / 2) * r) * (2 * (‖w y‖ ^ 2 + S ^ 2)) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := mul_comm _ _
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hB y) (by positivity)).trans_eq ?_
  ring

/-- L3352–3354 on the coarse torus. -/
theorem sum_average_rpow_le (hτ : 0 ≤ τ) (hw : Tangent V w) (hV : V ∈ Compact.chart τ)
    (h1 : ∀ x y, siteDist x y = 1 → ‖(V x : Amb n) - V y‖ ≤ 1) {α m A B₂ Bs κ : ℝ}
    (hα : 0 ≤ α) (hτα : 8 * τ ≤ α) (hm : 5 / 2 ≤ m) (hκ : 0 ≤ κ)
    (hA : ∀ o : Site R R, ∑ y, Real.exp (-α * siteDist o y) ≤ A)
    (hB₂ : ∀ o : Site R R, ∑ y, Real.exp (-(α / 2) * siteDist o y) ≤ B₂)
    (hBs : ∀ o : Site R R, ∑ y, Real.exp (-(α / 8) * siteDist o y) ≤ Bs)
    (hh : ∀ y, edgeVariation (Bg.ambientConfig V) y ≤ κ * τ) :
    ∑ x, edgeAverage α (Bg.ambientConfig V) x ^ m * ‖w x‖ ^ 2 ≤
      A ^ (m - 1) * (2 * B₂) *
        ((κ * τ) ^ (m - 5 / 2) * chordForm V w +
          (κ * τ) ^ m * (Bs ^ 2 * edgeForm V w)) := by
  set h := fun y => edgeVariation (Bg.ambientConfig V) y with hhdef
  have hh0 (y : Site R R) : 0 ≤ h y := edgeVar_nonneg y
  have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (hA 0)
  have hB20 : 0 ≤ B₂ := le_trans (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (hB₂ 0)
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hJ (x : Site R R) : edgeAverage α (Bg.ambientConfig V) x ^ m ≤
      A ^ (m - 1) * ∑ y, Real.exp (-α * siteDist x y) * h y ^ m :=
    rpow_sum_mul_le Finset.univ (fun y => Real.exp (-α * siteDist x y)) h
      (fun _ => Real.exp_nonneg _) hh0 hm1 (hA x)
  have hswap : ∑ x, edgeAverage α (Bg.ambientConfig V) x ^ m * ‖w x‖ ^ 2 ≤
      A ^ (m - 1) * ∑ y, h y ^ m * ∑ x, Real.exp (-α * siteDist x y) * ‖w x‖ ^ 2 := by
    refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hJ x) (sq_nonneg ‖w x‖)).trans_eq ?_
    simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hterm (y : Site R R) :
      h y ^ m * ∑ x, Real.exp (-α * siteDist x y) * ‖w x‖ ^ 2 ≤
        2 * B₂ * ((κ * τ) ^ (m - 5 / 2) * (h y ^ Compact.p * ‖w y‖ ^ 2) +
          (κ * τ) ^ m * bvar (α / 8) V w y ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (sum_exp_velocity_le hτ hw hV h1 hα hτα hB₂ y)
      (Real.rpow_nonneg (hh0 y) _)).trans ?_
    have h52 : h y ^ m ≤ (κ * τ) ^ (m - 5 / 2) * h y ^ Compact.p := by
      have e : h y ^ m = h y ^ (m - 5 / 2) * h y ^ Compact.p := by
        rw [← Real.rpow_add_of_nonneg (hh0 y) (by linarith) (by norm_num [Compact.p])]
        norm_num [Compact.p]
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hh0 y) (hh y) (by linarith))
        (Real.rpow_nonneg (hh0 y) _)
    have hm' : h y ^ m ≤ (κ * τ) ^ m := Real.rpow_le_rpow (hh0 y) (hh y) (by linarith)
    have e1 := mul_le_mul_of_nonneg_right h52 (sq_nonneg ‖w y‖)
    have e2 := mul_le_mul_of_nonneg_right hm' (sq_nonneg (bvar (α / 8) V w y))
    have h3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2)
      (by positivity : 0 ≤ 2 * B₂)
    linear_combination h3
  refine hswap.trans ?_
  rw [mul_assoc (A ^ (m - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA0 _)
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (sum_bvar_sq_le hBs)
    (Real.rpow_nonneg (mul_nonneg hκ hτ) _)

/-- Every block of a legal grid contains its corner. -/
theorem index_surj (g : Grid) (hg : g.Legal) : Function.Surjective g.index := by
  intro Y
  obtain ⟨_, hL, hle, _, hr⟩ := hg
  have hL0 : 0 < g.L := by omega
  have hstrict := CompactLocalCentres.axisStart_strict (r := g.remainder) hL0
  have htop : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hr]
    unfold Grid.remainder
    omega
  have key (y : ZMod g.coarse) :
      ((axisIndex g.L g.remainder
        (axisStart g.L g.remainder y.val : ZMod g.fine).val : ℕ) : ZMod g.coarse) = y := by
    have hlt : axisStart g.L g.remainder y.val < g.fine := htop ▸ hstrict (ZMod.val_lt y)
    rw [ZMod.val_natCast_of_lt hlt, CompactLocalCentres.axisIndex_of_interval hL0 le_rfl
      (hstrict (Nat.lt_succ_self _)), ZMod.natCast_zmod_val]
  exact ⟨((axisStart g.L g.remainder Y.1.val : ZMod g.fine),
    (axisStart g.L g.remainder Y.2.val : ZMod g.fine)), Prod.ext (key Y.1) (key Y.2)⟩

/-- A sum over sites of a block function is at most `4 L²` times the sum over blocks. -/
theorem sum_index_le_sq (g : Grid) (hg : g.Legal) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x, f (g.index x) ≤ 4 * (g.L : ℝ) ^ 2 * ∑ Y, f Y := by
  rw [← Finset.sum_fiberwise Finset.univ g.index (fun x => f (g.index x)), Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f Y)
    (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf Y)
  have h : ((g.block Y).card : ℝ) ≤ ((g.L : ℝ) + 1) ^ 2 := by
    exact_mod_cast CompactMargins.block_card g hg Y
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast le_trans one_le_two hg.2.1
  refine h.trans ?_
  nlinarith

end SigmaModel.GradPathEstimates
