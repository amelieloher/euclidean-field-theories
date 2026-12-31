module

public import SigmaModel.Proofs.Drift.MapFolding.ChartAction

/-!
# The block observation vertices of L2255 and L2435

Each observation row uses a common tensor on the fixed block coordinate
space. In particular its coefficients do not depend on the period.
-/

public section

namespace SigmaModel.DriftMapFold

/-- The radial chart coefficient tensor on a fixed block. -/
noncomputable def blockChartTensor {d : ℕ} {J : Type} [Fintype J] (weight : J → ℝ)
    (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => (J → Amb d) × (Unit → Amb d)) ℝ :=
  (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m
    (fun z : (J → Amb d) × (Unit → Amb d) =>
      driftChartDiscrepancy (fun (_ : Unit) => weight) z.1 z.2) 0

theorem chart_term_eq_blockChartTensor {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X]
    [Fintype Y] [DecidableEq X] (weight : J → ℝ) (hw : (∑ k, weight k) ≠ 0)
    (site : Y → J → X) (m : ℕ) (u : X → Amb d) (v : Y → Amb d) :
    driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v =
      ∑ y, blockChartTensor weight m (fun _ => ((fun k => u (site y k)), fun _ => v y)) := by
  classical
  let Q : Matrix Y X ℝ := fun y x => ∑ k, if site y k = x then weight k else 0
  have hrow (y : Y) : (∑ x, Q y x) ≠ 0 := by
    unfold Q
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hw
  let Q₀ : Matrix Unit J ℝ := fun _ => weight
  rw [chart_term_sum_rows m Q hrow]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmean (t : ℝ) :
      (∑ x, Q y x • driftChart (t • u x)) =
        ∑ k, weight k • driftChart (t • u (site y k)) := by
    simp only [Q, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have he : driftChartTerm m (fun (_ : Unit) x => Q y x) u (fun _ => v y) =
      driftChartTerm m Q₀ (fun k => u (site y k)) (fun _ => v y) := by
    unfold driftChartTerm
    congr 1
    apply congrArg (fun f : ℝ → ℝ => iteratedFDeriv ℝ m f 0 (fun _ => 1))
    funext t
    simp only [driftChartDiscrepancy, Pi.smul_apply, hmean, Q₀]
  rw [he, chart_term_eq_diagonal _ _ (fun _ => hw)]
  simp only [blockChartTensor, smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem chart_term_by_fixed_block {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X]
    [Fintype Y] [DecidableEq X] (weight : J → ℝ) (hw : (∑ k, weight k) ≠ 0)
    (site : Y → J → X) (m : ℕ) :
    ∃ A : ContinuousMultilinearMap ℝ
        (fun _ : Fin m => (J → Amb d) × (Unit → Amb d)) ℝ,
      ∀ (u : X → Amb d) (v : Y → Amb d),
        driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v =
        ∑ y, A (fun _ => ((fun k => u (site y k)), fun _ => v y)) := by
  exact ⟨blockChartTensor weight m, chart_term_eq_blockChartTensor weight hw site m⟩

private noncomputable def chartCoordinate {d : ℕ} {J : Type} [DecidableEq J] :
    (J ⊕ Unit) × Fin d → (J → Amb d) × (Unit → Amb d)
  | ⟨Sum.inl j, k⟩ => (Pi.single j (EuclideanSpace.single k 1), 0)
  | ⟨Sum.inr j, k⟩ => (0, Pi.single j (EuclideanSpace.single k 1))

private theorem chartCoordinate_expansion {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (u : J → Amb d) (v : Unit → Amb d) :
    (∑ p : (J ⊕ Unit) × Fin d, Sum.elim u v p.1 p.2 • chartCoordinate p) = (u, v) := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hcoord {X : Type} [Fintype X] [DecidableEq X] (f : X → Amb d) :
      (∑ x, ∑ k : Fin d, f x k • Pi.single x (EuclideanSpace.single k 1)) = f := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (f j)
  let F := ContinuousLinearMap.fst ℝ (J → Amb d) (Unit → Amb d)
  let G := ContinuousLinearMap.snd ℝ (J → Amb d) (Unit → Amb d)
  apply Prod.ext
  · have hF (x : (J → Amb d) × (Unit → Amb d)) : x.1 = F x := rfl
    conv_lhs => rw [hF]
    simp only [map_add, map_sum, map_smul]
    simpa only [← hF, chartCoordinate, Sum.elim_inl, Sum.elim_inr, smul_zero,
      Finset.sum_const_zero, add_zero] using hcoord u
  · have hG (x : (J → Amb d) × (Unit → Amb d)) : x.2 = G x := rfl
    conv_lhs => rw [hG]
    simp only [map_add, map_sum, map_smul]
    simpa only [← hG, chartCoordinate, Sum.elim_inl, Sum.elim_inr, smul_zero,
      Finset.sum_const_zero, zero_add] using hcoord v

/-- Labelled slots for the chart tensor. The finite set of slot types depends only
on the block, the derivative order and the spin dimension. -/
theorem chart_block_slot_sum {d m : ℕ} {J : Type} [Fintype J]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => (J → Amb d) × (Unit → Amb d)) ℝ) :
    ∃ a : (Fin m → (J ⊕ Unit) × Fin d) → ℝ,
      ∀ (u : J → Amb d) (v : Unit → Amb d),
        A (fun _ => (u, v)) =
          ∑ k, a k * ∏ i, Sum.elim u v (k i).1 (k i).2 := by
  classical
  refine ⟨fun k => A (fun i => chartCoordinate (k i)), fun u v => ?_⟩
  conv_lhs => rw [← chartCoordinate_expansion u v]
  rw [A.map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [A.map_smul_univ, smul_eq_mul, mul_comm]

/-- A common collection of chart slot coefficients for all fine and coarse tori. -/
theorem chart_block_slots_uniform {d m : ℕ} {J : Type} [Fintype J] (weight : J → ℝ)
    (hw : (∑ k, weight k) ≠ 0) :
    ∃ a : (Fin m → (J ⊕ Unit) × Fin d) → ℝ,
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] (site : Y → J → X)
        (u : X → Amb d) (v : Y → Amb d),
      driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v =
        ∑ y, ∑ k, a k * ∏ i, Sum.elim (fun j => u (site y j)) (fun _ => v y) (k i).1 (k i).2 := by
  obtain ⟨a, ha⟩ := chart_block_slot_sum (d := d) (m := m) (blockChartTensor weight m)
  refine ⟨a, fun site u v => ?_⟩
  rw [chart_term_eq_blockChartTensor weight hw site]
  exact Finset.sum_congr rfl fun y _ => ha (fun j => u (site y j)) (fun _ => v y)

end SigmaModel.DriftMapFold
