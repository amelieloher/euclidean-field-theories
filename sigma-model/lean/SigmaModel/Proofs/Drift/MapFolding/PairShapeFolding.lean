module

public import SigmaModel.Proofs.Drift.MapFolding.PairBounds
public import SigmaModel.Proofs.Drift.MapFolding.DiagramFoldEstimate

/-!
# Uniform folding for a fixed connected pair shape

L2435–L2438. The sextic case has an exact fold; the lower orders
use the winding estimate for the same product series.
-/

public section

open Finset
open scoped ENNReal

namespace SigmaModel.DriftMapFold

open Classical in
theorem pair_shape_folding {d n l m : ℕ} (hn : n + l ≤ 8) (hm : m + 1 ≤ 6)
    {g : StepGrid} (hg : g.IsLawful) {c cs A B : ℝ} (hc : 0 < c)
    (hcs : 9 * c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (s : ConnectedShape n l (m + 1)) :
    ∃ H : ℝ, 0 ≤ H ∧ (m = 5 → H = 0) ∧
      ∀ (C : Lattice → Lattice → ℝ),
      (∀ x y, |C x y| ≤ A * (g.side : ℝ) ^ 2 *
        Real.exp (-cs * euclNorm (x - y) / g.side)) →
      (∀ x Y, |g.pred C x Y| +
        (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
          A * Real.exp (-cs * euclNorm (g.index x - Y))) →
      ∀ (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ),
      CoarseVertexBound g (128 * c) B b → CoarseVertexBound g (128 * c) B b' →
      let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
      let D (J : U) := pairOffsets g s J.1 J.2 0
      let f w (J : U) := pairLiftWeight hg C (g.pred C) b b' s J.1 J.2 w
      TensorFoldEstimate c H
        (fun s₀ _ I w => ∑' J : U, (D J).torusDiagramSum (Periods.square s₀ s₀)
          (some (pairJoin s)) I (f w J))
        (fun x w => ∑' J : U, (D J).planePointSum (some (pairJoin s)) 0 x (f w J)) := by
  classical
  let M := max (A * (g.side : ℝ) ^ 2 * Real.exp (4 * cs)) (max A 1)
  have hM : 0 ≤ M := (zero_le_one.trans (le_max_right A 1)).trans (le_max_right _ _)
  let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
  obtain ⟨H, hH, hest⟩ := bounded_diagram_products (A := U)
    (J := ↥s.2.2.1.val.parts) (d := d) (n := m) hc.le hc hM
    (mul_nonneg (mul_nonneg hB hB) (Real.exp_pos (256 * c)).le)
  refine ⟨if m = 5 then 0 else H, by split_ifs <;> positivity,
    fun h => ite_eq_left h, ?_⟩
  intro C hC hK b b' hb hb' U' D f
  let C₀ (J : U) (j : s.2.2.1.val.parts) :=
    planeCovarianceEdge hg C (pairNoiseLeft s J.1 J.2 j) (pairNoiseRight s J.1 J.2 j)
  let R (w : Fin (m + 1) → Amb d) (J : U) (i : Fin (m + 1)) :=
    planeExternalEdge hg (g.pred C) (pairExternal s J.1 J.2 w i)
  have hdecay (z : Lattice) :
      Real.exp (-cs * euclNorm z) ≤ Real.exp (-(8 * c + c) * euclNorm z) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcs (ObsTorus.euclNorm_nonneg z)]
  have hC₀ (J : U) (j : s.2.2.1.val.parts) (z : Lattice) :
      |C₀ J j z| ≤ M * Real.exp (-(8 * c + c) * euclNorm z) :=
    (covariance_edge_bound hg hA (by linarith) C hC _ _ z).trans
      (mul_le_mul (le_max_left _ _) (hdecay z) (Real.exp_pos _).le hM)
  have hR (w : Fin (m + 1) → Amb d) (J : U) (i : Fin (m + 1)) (z : Lattice) :
      |R w J i z| ≤ M * max 1 ‖w i‖ * Real.exp (-(8 * c + c) * euclNorm z) :=
    (slot_outer_value_bound hg hA (le_max_right _ _) C hK
      (pairSlot J.1 J.2 (s.2.2.2 i).val) (s.2.2.2 i).val.isRight (w i) z).trans
      (mul_le_mul_of_nonneg_left (hdecay z)
        (mul_nonneg hM (zero_le_one.trans (le_max_left _ _))))
  have hj (J : U) (j : s.2.2.1.val.parts) (h : some (pairJoin s) = some j) :
      (D J).crosses j = true := by
    rw [← Option.some.inj h]
    exact pair_offsets_join g s J.1 J.2 0
  obtain ⟨hW, hWB⟩ := pair_shape_weight_bound hn hm hg hc.le hB s b b' hb hb'
  obtain ⟨hf, hF, _, hbound⟩ := hest D (some (pairJoin s))
    (fun J => b J.1 * b' J.2 * pairSpinWeight s J.1 J.2) C₀ R hj hC₀ hR hW hWB
  by_cases h : m = 5
  · subst m
    simp only [ite_true]
    apply diagram_tree_bound D (some (pairJoin s)) f hf hF c hj
    intro s₀ _ P I w
    exact pair_tree_exact hn hg C (g.pred C) b b' s w (fun J J' => hf w (J, J')) s₀ 0 I
  · rw [ite_eq_right h]
    exact diagram_estimate_of_bounds D (some (pairJoin s)) f hf hF hj hbound

end SigmaModel.DriftMapFold

