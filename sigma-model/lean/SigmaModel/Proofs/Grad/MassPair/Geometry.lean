module

public import SigmaModel.Statements.Grad.Velocity
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Compact.Quartic.Geometry

/-!
# Chords and local scales for GradVelocityMassPair
Uniform exponential path and chart estimates, P2:L3324–3337.
-/

public section

namespace SigmaModel.GradVelocityMassPair

open Compact Grad Bg.PathGeometry

theorem edgeAverage_nonneg {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (v : Site R R → E) (x : Site R R) : 0 ≤ edgeAverage α v x := by
  unfold edgeAverage edgeVariation
  positivity

private theorem edge_le {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (v : Site R R → E) (x y : Site R R) (h : siteDist x y = 1) :
    ‖v y - v x‖ ≤ edgeVariation v x := by
  apply Real.le_sqrt_of_sq_le
  have hsum := Finset.single_le_sum
    (f := fun z => if siteDist x z = 1 then ‖v z - v x‖ ^ 2 else 0)
    (fun z _ => by positivity) (Finset.mem_univ y)
  simpa only [h, ite_true] using hsum

/-- A shortest path bounds a difference by the edge average at one endpoint. -/
theorem norm_sub_le_edgeAverage {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) (v : Site R R → E) (x y : Site R R) :
    ‖v y - v x‖ ≤ Real.exp (α * siteDist x y) * edgeAverage α v x := by
  classical
  let N := (Bg.coordinatePath (Bg.centeredSite (y - x))).length
  let k : Fin N → Site R R := fun j => pathVertex x y j
  have hd (j : Fin N) : siteDist x (k j) = j := dist_vertex x y j.isLt.le
  have hinj : Function.Injective k := fun i j h => Fin.ext (by rw [← hd i, h, hd j])
  have he (j : Fin N) : siteDist (k j) (pathVertex x y (j + 1)) = 1 := by
    have h := bond_vertices x y j
    dsimp only at h
    have hj : siteDist x (pathVertex x y (j + 1)) = j + 1 :=
      dist_vertex x y (Nat.succ_le_of_lt j.isLt)
    have htri := dist_triangle x (k j) (pathVertex x y (j + 1))
    have hle : siteDist (k j) (pathVertex x y (j + 1)) ≤ 1 := by
      dsimp only [k]
      split at h
      · rw [← h.1, ← h.2]
        exact dist_step_le (Bg.pathBond x y j)
      · rw [← h.1, ← h.2, dist_comm]
        exact dist_step_le (Bg.pathBond x y j)
    have hk := hd j
    omega
  rw [← sum_pathIncrement v x y]
  refine (norm_sum_le ..).trans ?_
  rw [edgeAverage, Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin N, edgeVariation v (k j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [increment_eq_sub]
      exact edge_le v (k j) _ (he j)
    _ ≤ ∑ j : Fin N, Real.exp (α * siteDist x y) *
        (Real.exp (-α * siteDist x (k j)) * edgeVariation v (k j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_exp ?_)
      have hj : (siteDist x (k j) : ℝ) ≤ siteDist x y := by
        rw [hd, ← path_length]
        exact_mod_cast j.isLt.le
      nlinarith
    _ ≤ _ := by
      let f (i : Site R R) := Real.exp (α * siteDist x y) *
        (Real.exp (-α * siteDist x i) * edgeVariation v i)
      change (∑ j, f (k j)) ≤ ∑ i, f i
      rw [← Finset.sum_image hinj.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
        dsimp [f, edgeVariation]
        positivity)

/-- The local edge average on a chart is bounded uniformly in the torus side. -/
theorem exists_edgeAverage_le {α : ℝ} (hα : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R n : ℕ) [NeZero R] (τ : ℝ), 0 ≤ τ →
      ∀ V : Config (Site R R) n, V ∈ chart τ → ∀ x,
        edgeAverage α (Bg.ambientConfig V) x ≤ A * τ := by
  obtain ⟨B₁, hB₁, h₁⟩ := CompactLocalCentres.exp_siteDist_sum (a := 1) one_pos
  obtain ⟨Bα, hBα, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hα
  let c := Real.sqrt (Real.exp 1 * B₁)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) (by linarith))
  refine ⟨Bα * c, mul_pos (by linarith) hc,
    fun R n _ τ hτ V hV x => ?_⟩
  have he (y : Site R R) : edgeVariation (Bg.ambientConfig V) y ≤ c * τ := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have ht (z : Site R R) :
        (if siteDist y z = 1 then ‖Bg.ambientConfig V z - Bg.ambientConfig V y‖ ^ 2 else 0) ≤
          (Real.exp 1 * τ ^ 2) * Real.exp (-1 * siteDist y z) := by
      split_ifs with h
      · rw [h, mul_right_comm, ← Real.exp_add]
        norm_num
        exact pow_le_pow_left₀ (norm_nonneg _)
          (CompactQuartic.chord_lt_of_dist_le_one V hV _ _ h.le).le 2
      · positivity
    refine (Finset.sum_le_sum fun z _ => ht z).trans ?_
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (show 0 ≤ Real.exp 1 * B₁ by positivity)]
    calc
      _ ≤ (Real.exp 1 * τ ^ 2) * B₁ := mul_le_mul_of_nonneg_left (h₁ R y) (by positivity)
      _ = _ := by ring
  unfold edgeAverage
  refine (Finset.sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (he y) (Real.exp_nonneg _))).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsum R x) (by positivity)

end SigmaModel.GradVelocityMassPair
