module

public import SigmaModel.Proofs.Obs.EdgeMap.Gradient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Signed coordinate-path convolution for the preliminary edge map, L956–L959 and
L6705–L6709, and the coarse path correction, L975–L980. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- Convolution along the signed coordinate segment from zero to (n e_μ). -/
noncomputable def segment (n : ℤ) (μ : Fin 2) (w : Lattice → ℝ) (x : Lattice) : ℝ :=
  if 0 ≤ n then
    ∑ k ∈ Finset.range n.natAbs, w (x - Pi.single μ (k : ℤ))
  else
    -∑ k ∈ Finset.range n.natAbs, w (x + Pi.single μ ((k : ℤ) + 1))

/-- The backward divergence of a signed segment is its endpoint charge. -/
theorem segment_div (n : ℤ) (μ : Fin 2) (w : Lattice → ℝ) (x : Lattice) :
    segment n μ w (x - unitStep μ) - segment n μ w x =
      w (x - Pi.single μ n) - w x := by
  by_cases hn : 0 ≤ n
  · simp only [segment, ite_eq_left hn, ← Finset.sum_sub_distrib]
    let f (k : ℕ) := w (x - Pi.single μ (k : ℤ))
    have he (k : ℕ) : x - unitStep μ - Pi.single μ (k : ℤ) =
        x - Pi.single μ ((k + 1 : ℕ) : ℤ) := by
      simp only [unitStep, Nat.cast_add, Nat.cast_one, Pi.single_add]
      abel
    simp_rw [he]
    change (∑ k ∈ Finset.range n.natAbs, (f (k + 1) - f k)) = _
    rw [Finset.sum_range_sub]
    have hc : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
    simp [f, hc]
  · simp only [segment, ite_eq_right hn]
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    let f (k : ℕ) := w (x + Pi.single μ (k : ℤ))
    have he (k : ℕ) : x - unitStep μ + Pi.single μ ((k : ℤ) + 1) =
        x + Pi.single μ (k : ℤ) := by
      simp only [unitStep, Pi.single_add]
      abel
    simp_rw [he]
    change (∑ k ∈ Finset.range n.natAbs, (f (k + 1) - f k)) = _
    rw [Finset.sum_range_sub]
    have hc : (n.natAbs : ℤ) = -n := by omega
    simp only [f, hc, Nat.cast_zero, Pi.single_zero, add_zero, Pi.single_neg, sub_eq_add_neg]

/-- Convolution along the two successive coordinate segments from zero to (d). -/
noncomputable def pathFlow (d : Lattice) (w : Lattice → ℝ) (e : EdgeOf Lattice) : ℝ :=
  if e.2 = 0 then segment (d 0) 0 w e.1
  else segment (d 1) 1 w (e.1 - Pi.single 0 (d 0))

/-- The divergence of the coordinate-path flow is the difference of its two endpoints. -/
theorem pathFlow_div (d : Lattice) (w : Lattice → ℝ) (x : Lattice) :
    (∑ μ, (pathFlow d w (x - unitStep μ, μ) - pathFlow d w (x, μ))) =
      w (x - d) - w x := by
  rw [Fin.sum_univ_two]
  simp only [pathFlow, Fin.zero_ne_one.symm, ite_false, ite_true]
  rw [segment_div]
  have he : x - unitStep 1 - Pi.single 0 (d 0) =
      x - Pi.single 0 (d 0) - unitStep 1 := by abel
  rw [he, segment_div]
  have hd : Pi.single 0 (d 0) + Pi.single 1 (d 1) = d := by
    funext μ; fin_cases μ <;> simp
  rw [sub_sub, hd]
  ring

/-- The preliminary map is a coordinate-path flow convolved with the block bump. -/
noncomputable def preMap (g : StepGrid) (e f : EdgeOf Lattice) : ℝ :=
  pathFlow (g.mat *ᵥ unitStep f.2) g.weight (e.1 - g.mat *ᵥ f.1, e.2)

/-- The preliminary map intertwines the fine gradient and the coarsened gradient. -/
theorem preMap_identity (g : StepGrid) :
    kerMul (kerT (preMap g)) (gradKer unitStep) =
      kerMul (gradKer unitStep) g.avg := by
  funext f x
  rw [kerMul_grad_right, kerMul_grad_left]
  have he (μ : Fin 2) : x - unitStep μ - g.mat *ᵥ f.1 =
      x - g.mat *ᵥ f.1 - unitStep μ := by abel
  simp only [kerT, preMap, he]
  rw [pathFlow_div]
  simp only [StepGrid.avg, Matrix.mulVec_add, sub_add_eq_sub_sub]

/-- Block translations preserve the preliminary edge map. -/
theorem preMap_translate (g : StepGrid) (e f : EdgeOf Lattice) (Z : Lattice) :
    preMap g (e.1 + g.mat *ᵥ Z, e.2) (f.1 + Z, f.2) = preMap g e f := by
  simp only [preMap, Matrix.mulVec_add, add_sub_add_right_eq_sub]

/-- Finite path convolution commutes with translations and differences of its input. -/
theorem segment_difference (n : ℤ) (μ : Fin 2) (w : Lattice → ℝ) (x b : Lattice) :
    segment n μ (fun y => w (y + b) - w y) x =
      segment n μ w (x + b) - segment n μ w x := by
  have h0 (k : ℕ) : x - Pi.single μ (k : ℤ) + b =
      x + b - Pi.single μ (k : ℤ) := by abel
  have h1 (k : ℕ) : x + Pi.single μ ((k : ℤ) + 1) + b =
      x + b + Pi.single μ ((k : ℤ) + 1) := by abel
  by_cases hn : 0 ≤ n
  · simp only [segment, ite_eq_left hn, h0, Finset.sum_sub_distrib]
  · simp only [segment, ite_eq_right hn, h1, Finset.sum_sub_distrib]
    ring

/-- Coordinate-path convolution commutes with fine differences, also after translating
its base point. -/
theorem pathFlow_latticeDiff (ds : List (Fin 2)) (d : Lattice) (w : Lattice → ℝ)
    (x t : Lattice) (μ : Fin 2) :
    latticeDiff ds (fun z => pathFlow d w (z + t, μ)) x =
      pathFlow d (latticeDiff ds w) (x + t, μ) := by
  induction ds generalizing w with
  | nil => rfl
  | cons i ds ih =>
    have he : (fun z => pathFlow d w (z + unitStep i + t, μ) -
        pathFlow d w (z + t, μ)) =
        fun z => pathFlow d (fun y => w (y + unitStep i) - w y) (z + t, μ) := by
      funext z
      rw [add_right_comm z (unitStep i) t]
      by_cases h : μ = 0
      · simp only [pathFlow, h, ite_true]
        exact (segment_difference _ _ w _ _).symm
      · simp only [pathFlow, h, ite_false]
        rw [show z + t + unitStep i - Pi.single 0 (d 0) =
          z + t - Pi.single 0 (d 0) + unitStep i by abel]
        exact (segment_difference _ _ w _ _).symm
    simp only [latticeDiff, he, ih]

/-- A signed segment sum is bounded by its length times the pointwise bound. -/
theorem segment_abs_le (w : Lattice → ℝ) {M : ℝ} (hM : ∀ x, |w x| ≤ M)
    (n : ℤ) (μ : Fin 2) (x : Lattice) : |segment n μ w x| ≤ (n.natAbs : ℝ) * M := by
  by_cases hn : 0 ≤ n
  · rw [segment, ite_eq_left hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range n.natAbs, M := Finset.sum_le_sum fun k _ => hM _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [segment, ite_eq_right hn, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range n.natAbs, M := Finset.sum_le_sum fun k _ => hM _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SigmaModel.ObsEdgeMap
