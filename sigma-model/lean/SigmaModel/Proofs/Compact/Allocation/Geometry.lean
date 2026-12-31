module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Defs.Compact.Allocation
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Cut-grid counting and distance sums for CompactAllocationCoefficients (P2:L1139–1143)
-/

public section

open SigmaModel.Compact Finset

namespace SigmaModel.Compact.AllocationProof

theorem site_exp_mass {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * siteDist x y) ≤ B := by
  refine ⟨DriftHighPrediction.latticeExpSum (c / 2),
    DriftHighPrediction.latticeExpSum_pos (by positivity), ?_⟩
  intro R _ x
  have h := (Tools.sum_exp_graphDist_tail hc (SquareTorus.squarePeriods R) x 0).2
  simpa only [tsum_fintype, SquareTorus.graphDist_eq, Nat.cast_nonneg, ite_true,
    mul_zero, Real.exp_zero, mul_one] using h

theorem inputDistance_le_base (g : Grid)
    (ha : ∀ x μ, siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1)
    (j : g.InputChord) (e : Bond g.coarse) :
    siteDist (j.elim (fun f => g.index f.1) id) e.1 ≤ g.inputDistance j e + 2 := by
  have ht : siteDist e.tip e.1 ≤ 1 := by
    rw [Bg.PathGeometry.dist_comm]
    exact Bg.PathGeometry.dist_step_le e
  have hb (Y : g.Y) : siteDist Y e.1 ≤ bondDistance Y e + 1 := by
    unfold bondDistance
    have h := Bg.PathGeometry.dist_triangle Y e.tip e.1
    omega
  cases j with
  | inr Y => simp only [Sum.elim_inr, id_eq, Grid.inputDistance]; have := hb Y; omega
  | inl f =>
    simp only [Sum.elim_inl, Grid.inputDistance]
    have hf : siteDist (g.index f.1) (g.index f.tip) ≤ 1 := ha f.1 f.2
    have h := Bg.PathGeometry.dist_triangle (g.index f.1) (g.index f.tip) e.1
    have h₁ := hb (g.index f.1)
    have h₂ := hb (g.index f.tip)
    omega

theorem input_exp_le (g : Grid)
    (ha : ∀ x μ, siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1)
    {c : ℝ} (hc : 0 < c) (j : g.InputChord) (e : Bond g.coarse) :
    Real.exp (-c * g.inputDistance j e) ≤
      Real.exp (2 * c) * Real.exp (-c * siteDist (j.elim (fun f => g.index f.1) id) e.1) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := inputDistance_le_base g ha j e
  have h' : (siteDist (j.elim (fun f => g.index f.1) id) e.1 : ℝ) ≤
      g.inputDistance j e + 2 := by exact_mod_cast h
  nlinarith

theorem block_card (g : Grid)
    (hi : ∀ x : g.X, ∀ j : Fin 2,
        let a := if j = 0 then x.1.val else x.2.val
        let Y := if j = 0 then (g.index x).1.val else (g.index x).2.val
        axisStart g.L g.remainder Y ≤ a ∧
          a < axisStart g.L g.remainder (Y + 1))
    (Y : g.Y) : (g.block Y).card ≤ (g.L + 1)^2 := by
  classical
  let f (x : g.X) := (x.1.val - axisStart g.L g.remainder Y.1.val,
    x.2.val - axisStart g.L g.remainder Y.2.val)
  have hwidth (i : ℕ) : axisStart g.L g.remainder (i+1) ≤
      axisStart g.L g.remainder i + (g.L+1) := by
    unfold axisStart
    rw [Nat.mul_succ]
    omega
  have hmem (x : g.X) (hx : x ∈ g.block Y) : g.index x = Y := by
    simpa [Grid.block] using hx
  have hcoord (x : g.X) (hx : x ∈ g.block Y) :
      axisStart g.L g.remainder Y.1.val ≤ x.1.val ∧
      x.1.val < axisStart g.L g.remainder Y.1.val + (g.L+1) ∧
      axisStart g.L g.remainder Y.2.val ≤ x.2.val ∧
      x.2.val < axisStart g.L g.remainder Y.2.val + (g.L+1) := by
    have h₁ := hi x 0
    have h₂ := hi x 1
    simp [hmem x hx] at h₁ h₂
    have := hwidth Y.1.val
    have := hwidth Y.2.val
    omega
  calc
    _ ≤ ((range (g.L+1)) ×ˢ (range (g.L+1))).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have hh := hcoord x hx
        simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, f]
        omega
      · intro x hx y hy he
        have h₁ := hcoord x hx
        have h₂ := hcoord y hy
        have he₁ := congrArg Prod.fst he
        have he₂ := congrArg Prod.snd he
        dsimp [f] at he₁ he₂
        exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ (by omega))
    _ = _ := by simp [pow_two]

theorem block_sum_le (g : Grid) (K : ℝ)
    (hcard : ∀ Y, ((g.block Y).card : ℝ) ≤ K)
    (v : g.Y → ℝ) (hv : ∀ Y, 0 ≤ v Y) :
    ∑ x, v (g.index x) ≤ K * ∑ Y, v Y := by
  classical
  rw [← sum_fiberwise univ g.index, mul_sum]
  refine sum_le_sum fun Y _ => ?_
  change ∑ x ∈ g.block Y, v (g.index x) ≤ K * v Y
  calc
    _ = ∑ _x ∈ g.block Y, v Y := by
      apply sum_congr rfl
      intro x hx
      have he : g.index x = Y := by simpa [Grid.block] using hx
      rw [he]
    _ = ((g.block Y).card : ℝ) * v Y := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcard Y) (hv Y)

theorem input_exp_mass {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Grid,
      (∀ x μ, siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1) →
      (∀ Y, (g.block Y).card ≤ (g.L+1)^2) →
      (∀ j, ∑ e, Real.exp (-c * g.inputDistance j e) ≤ B) ∧
      (∀ e, ∑ f : Bond g.fine, Real.exp (-c * g.inputDistance (.inl f) e) ≤
        B * ((g.L : ℝ)+1)^2) ∧
      ∀ e, ∑ Y : g.Y, Real.exp (-c * g.inputDistance (.inr Y) e) ≤ B := by
  obtain ⟨D, hD, hmass⟩ := site_exp_mass hc
  refine ⟨2 * Real.exp (2*c) * D, by positivity, ?_⟩
  intro g ha hcard
  have hcol (Y : g.Y) :
      ∑ Z : g.Y, Real.exp (-c * siteDist Z Y) ≤ D := by
    simpa only [Bg.PathGeometry.dist_comm _ Y] using hmass g.coarse Y
  refine ⟨?_, ?_, ?_⟩
  · intro j
    calc
      _ ≤ ∑ e : Bond g.coarse, Real.exp (2*c) *
          Real.exp (-c * siteDist (j.elim (fun f => g.index f.1) id) e.1) :=
        sum_le_sum fun e _ => input_exp_le g ha hc j e
      _ = 2 * Real.exp (2*c) *
          ∑ Y, Real.exp (-c * siteDist (j.elim (fun f => g.index f.1) id) Y) := by
        rw [Fintype.sum_prod_type]
        simp [mul_sum, mul_comm]
        exact sum_congr (by ext; simp) (fun _ _ => by ring)
      _ ≤ _ := by gcongr; apply hmass
  · intro e
    calc
      _ ≤ ∑ f : Bond g.fine, Real.exp (2*c) *
          Real.exp (-c * siteDist (g.index f.1) e.1) :=
        sum_le_sum fun f _ => input_exp_le g ha hc (.inl f) e
      _ = 2 * Real.exp (2*c) * ∑ x, Real.exp (-c * siteDist (g.index x) e.1) := by
        rw [Fintype.sum_prod_type]
        simp [mul_sum, mul_comm]
        exact sum_congr (by ext; simp) (fun _ _ => by ring)
      _ ≤ 2 * Real.exp (2*c) * (((g.L : ℝ)+1)^2 *
          ∑ Y, Real.exp (-c * siteDist Y e.1)) := by
        gcongr
        exact block_sum_le g _ (fun Y => by exact_mod_cast hcard Y)
          (fun Y => Real.exp (-c * siteDist Y e.1)) (fun _ => by positivity)
      _ ≤ _ := by
        have h := hcol e.1
        calc
          _ ≤ 2 * Real.exp (2*c) * (((g.L : ℝ)+1)^2 * D) := by gcongr
          _ = _ := by ring
  · intro e
    calc
      _ ≤ ∑ Y : g.Y, Real.exp (2*c) * Real.exp (-c * siteDist Y e.1) :=
        sum_le_sum fun Y _ => input_exp_le g ha hc (.inr Y) e
      _ ≤ _ := by
        rw [← mul_sum]
        have h := hcol e.1
        have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (2*c))
        nlinarith [Real.exp_pos (2*c)]

end SigmaModel.Compact.AllocationProof



