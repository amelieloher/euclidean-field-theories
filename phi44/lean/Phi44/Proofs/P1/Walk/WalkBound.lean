module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.P1.Walk.Adjacency
import Phi44.Proofs.P1.Walk.Comparison
import Phi44.Proofs.P1.Walk.Kernel

/-! Positivity and mass bounds for the torus and killed walk equations, paper line 4477. -/

public section

open Set
open scoped Matrix

namespace Phi44.Proofs.Walk

theorem torus_nonneg (L : ℕ) [NeZero L] (lam : ℝ) (V u : ℝ → TorusField L)
    (hl : ∀ t x, lam ≤ V t x) (hu : IsTorusWalkSolution L V u)
    {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) : 0 ≤ u t x := by
  classical
  refine nonneg_of_system (adjacency id (torusStep L))
    (adjacency_nonneg _ _) (fun s y => -8 - V s y) u
    (fun s y => (laplacian L *ᵥ u s) y - V s y * u s y) (|lam| + 1)
    (fun s y _ => ?_) (fun y => ?_) (fun s y hs => hu.2 y s hs)
    (fun s y _ => ?_) ht x
  · rw [torus_adj_sum]
    linarith only [hl s y, neg_le_abs lam]
  · rw [hu.1, Pi.single_apply]
    split <;> norm_num
  · rw [torus_adj_apply, torus_lap_step]
    linarith only []

theorem torus_walkbound (L : ℕ) [NeZero L] (lam : ℝ) (V u : ℝ → TorusField L)
    (_hV : ∀ x, Continuous fun t => V t x) (hl : ∀ t x, lam ≤ V t x)
    (hu : IsTorusWalkSolution L V u) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x, 0 ≤ u t x) ∧ ∑ x, u t x ≤ Real.exp (|lam| * t) := by
  classical
  have hn := fun s (hs : 0 ≤ s) => torus_nonneg L lam V u hl hu hs
  refine ⟨hn t ht, ?_⟩
  let f (s : ℝ) := ∑ x, u s x
  let d (s : ℝ) := -∑ x, V s x * u s x
  have hd s (hs : 0 ≤ s) : HasDerivWithinAt f (d s) (Ici 0) s := by
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun x _ => hu.2 x s hs).congr_deriv ?_
    dsimp [d]
    simp only [torus_lap_step, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset Direction))]
    simp_rw [torus_sum_step L]
    simp [Direction]
  have hi : f 0 = 1 := by simp [f, hu.1, Pi.single_apply]
  have h := le_exp_mul_of_right_deriv (d := d) (q := fun _ => 0) (a := |lam|) ht
    (fun s hs => (hd s hs).continuousWithinAt) continuousOn_const
    (fun s hs => (hd s hs).mono (Ici_subset_Ici.mpr hs))
    (fun s hs => by
      simp only [d, f, add_zero, ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hl s y, neg_le_abs lam]) (hn s hs y))
  simpa [f, hi] using (show f t ≤ _ from h)

private theorem eq_extend (ρ : ℕ) (u : ℝ → Field)
    (hu : ∀ s x, x ∉ box ρ → u s x = 0) (s : ℝ) (x : Site) :
    extend (box ρ) (fun (j : box ρ) => u s j) x = u s x := by
  by_cases hx : x ∈ box ρ
  · simp [extend, hx]
  · simp [extend, hx, hu s x hx]

private theorem box_nonneg (ρ : ℕ) (lam : ℝ) (V u : ℝ → Field)
    (hl : ∀ t x, lam ≤ V t x) (hu : IsBoxWalkSolution ρ V u)
    {t : ℝ} (ht : 0 ≤ t) (x : Site) : 0 ≤ u t x := by
  classical
  by_cases hx : x ∈ box ρ
  · exact nonneg_of_system (I := box ρ) (adjacency Subtype.val step)
      (adjacency_nonneg _ _) (fun s y => -8 - V s y) (fun s y => u s y)
      (fun s y => latticeLaplacian (u s) y - V s y * u s y) (|lam| + 1)
      (fun s y _ => by have := lattice_adj_sum_le (box ρ) y
                       linarith only [this, hl s y, neg_le_abs lam])
      (fun y => by rw [hu.1, Pi.single_apply]; split <;> norm_num)
      (fun s y hs => hu.2.2 y y.property s hs)
      (fun s y _ => by
        rw [lattice_adj_apply, lattice_lap_step]
        simp_rw [eq_extend ρ u hu.2.1 s]
        ring_nf
        exact le_rfl) ht ⟨x, hx⟩
  · rw [hu.2.1 t x hx]

theorem box_walkbound (ρ : ℕ) (lam : ℝ) (V u : ℝ → Field)
    (_hV : ∀ x, Continuous fun t => V t x) (hl : ∀ t x, lam ≤ V t x)
    (hu : IsBoxWalkSolution ρ V u) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x, 0 ≤ u t x ∧ u t x ≤ Real.exp (|lam| * t) * walkKernel t x) ∧
      ∑ x ∈ box ρ, u t x ≤ Real.exp (|lam| * t) := by
  classical
  let v (s : ℝ) (x : Site) := Real.exp (|lam| * s) * walkKernel s x
  have hv s x (hs : 0 ≤ s) : 0 ≤ v s x :=
    mul_nonneg (Real.exp_pos _).le (walkKernel_nonneg hs x)
  have hvd s x : HasDerivAt (fun r => v r x)
      ((∑ d, v s (x + step d)) + (|lam| - 8) * v s x) s := by
    refine ((((hasDerivAt_id s).const_mul |lam|).exp).mul (walkKernel_deriv s x)).congr_deriv ?_
    simp only [v, mul_one, id_eq, ← Finset.mul_sum]
    ring
  have huv x : u t x ≤ v t x := by
    by_cases hx : x ∈ box ρ
    · have h := nonneg_of_system (I := box ρ) (adjacency Subtype.val step)
        (adjacency_nonneg _ _) (fun s y => -8 - V s y) (fun s y => v s y - u s y)
        (fun s y => ((∑ d, v s (y + step d)) + (|lam| - 8) * v s y) -
          (latticeLaplacian (u s) y - V s y * u s y)) (|lam| + 1)
        (fun s y _ => by have := lattice_adj_sum_le (box ρ) y
                         linarith only [this, hl s y, neg_le_abs lam])
        (fun y => by simp [v, hu.1, walkKernel_eq_raw, rawKernel_zero, Pi.single_apply])
        (fun s y hs => (hvd s y).hasDerivWithinAt.sub (hu.2.2 y y.property s hs)) ?_ ht ⟨x, hx⟩
      · exact sub_nonneg.mp h
      · intro s y hs
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [lattice_adj_apply, lattice_adj_apply, lattice_lap_step]
        simp_rw [eq_extend ρ u hu.2.1 s]
        have hsum : ∑ d, extend (box ρ) (fun (j : box ρ) => v s j) (y + step d) ≤
            ∑ d, v s (y + step d) := by
          apply Finset.sum_le_sum
          intro d _
          unfold extend
          split
          · exact le_rfl
          · exact hv _ _ hs
        have hpot := mul_nonneg (show 0 ≤ |lam| + V s y by
          linarith only [hl s y, neg_le_abs lam]) (hv s y hs)
        linarith only [hsum, hpot]
    · rw [hu.2.1 t x hx]
      exact hv t x ht
  refine ⟨fun x => ⟨box_nonneg ρ lam V u hl hu ht x, huv x⟩, ?_⟩
  calc
    _ ≤ ∑ x ∈ box ρ, v t x := Finset.sum_le_sum fun x _ => huv x
    _ ≤ Real.exp (|lam| * t) := by
      simp only [v, ← Finset.mul_sum]
      have hmass := ((walkKernel_summable ht).sum_le_tsum (box ρ)
        (fun x _ => walkKernel_nonneg ht x)).trans (walkKernel_tsum_le ht)
      exact mul_le_of_le_one_right (Real.exp_pos _).le hmass

end Phi44.Proofs.Walk
