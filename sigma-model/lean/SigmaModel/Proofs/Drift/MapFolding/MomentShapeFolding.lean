module

public import SigmaModel.Proofs.Drift.MapFolding.MomentBounds
public import SigmaModel.Proofs.Drift.MapFolding.DiagramFoldEstimate

/-!
# Uniform folding for a fixed single-vertex shape

L2435–L2438. Higher input norms control the coefficient majorant;
the uniform Schur bounds control every covariance and mean entry.
-/

public section

open Finset
open scoped ENNReal

namespace SigmaModel.DriftMapFold

open Classical in
theorem moment_shape_folding {d n m : ℕ} (hn : n ≤ 6) (hm : m + 1 ≤ 6)
    {g : StepGrid} (hg : g.IsLawful) {c cs A B : ℝ} (hc : 0 < c)
    (hcs : 9 * c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (s : MomentShape n (m + 1)) :
    ∃ H : ℝ, 0 ≤ H ∧ (n ≤ m + 1 → H = 0) ∧
      ∀ (C : Lattice → Lattice → ℝ),
      (∀ x y, |C x y| ≤ A * (g.side : ℝ) ^ 2 *
        Real.exp (-cs * euclNorm (x - y) / g.side)) →
      (∀ x Y, |g.pred C x Y| +
        (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
          A * Real.exp (-cs * euclNorm (g.index x - Y))) →
      ∀ (b : (Fin n → DriftVertexSlot d) → ℝ),
      CoarseVertexBound g (128 * c) B b →
      let D (J : Fin n → DriftVertexSlot d) := momentOffsets g s J 0
      let f w J := momentLiftWeight hg C (g.pred C) b s J w
      TensorFoldEstimate c H
        (fun s₀ _ I w => ∑' J, (D J).torusDiagramSum (Periods.square s₀ s₀)
          none I (f w J))
        (fun x w => ∑' J, (D J).planePointSum none 0 x (f w J)) := by
  classical
  let M := max (A * (g.side : ℝ) ^ 2 * Real.exp (4 * cs)) (max A 1)
  have hM : 0 ≤ M := (zero_le_one.trans (le_max_right A 1)).trans (le_max_right _ _)
  obtain ⟨H, hH, hest⟩ := bounded_diagram_products (A := Fin n → DriftVertexSlot d)
    (J := ↥s.2.1.val.parts) (d := d) (n := m) hc.le hc hM
    (mul_nonneg hB (Real.exp_pos (256 * c)).le)
  refine ⟨if n ≤ m + 1 then 0 else H, by split_ifs <;> positivity,
    fun h => ite_eq_left h, ?_⟩
  intro C hC hK b hb D f
  let C₀ (J : Fin n → DriftVertexSlot d) (j : s.2.1.val.parts) :=
    planeCovarianceEdge hg C (momentNoiseLeft s J j) (momentNoiseRight s J j)
  let R (w : Fin (m + 1) → Amb d) (J : Fin n → DriftVertexSlot d) (i : Fin (m + 1)) :=
    planeExternalEdge hg (g.pred C) (momentExternal s J w i)
  have hdecay (z : Lattice) :
      Real.exp (-cs * euclNorm z) ≤ Real.exp (-(8 * c + c) * euclNorm z) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcs (ObsTorus.euclNorm_nonneg z)]
  have hC₀ (J : Fin n → DriftVertexSlot d) (j : s.2.1.val.parts) (z : Lattice) :
      |C₀ J j z| ≤ M * Real.exp (-(8 * c + c) * euclNorm z) :=
    (covariance_edge_bound hg hA (by linarith) C hC _ _ z).trans
      (mul_le_mul (le_max_left _ _) (hdecay z) (Real.exp_pos _).le hM)
  have hR (w : Fin (m + 1) → Amb d) (J : Fin n → DriftVertexSlot d)
      (i : Fin (m + 1)) (z : Lattice) :
      |R w J i z| ≤ M * max 1 ‖w i‖ * Real.exp (-(8 * c + c) * euclNorm z) :=
    (slot_outer_value_bound hg hA (le_max_right _ _) C hK
      (J (s.2.2 i).val) false (w i) z).trans
        (mul_le_mul_of_nonneg_left (hdecay z)
          (mul_nonneg hM (zero_le_one.trans (le_max_left _ _))))
  obtain ⟨hW, hWB⟩ := moment_shape_weight_bound hn hm hg hc.le s b hb
  obtain ⟨hf, hF, _, hbound⟩ := hest D none (fun J => b J * momentSpinWeight s J)
    C₀ R (by simp) hC₀ hR hW hWB
  by_cases h : n ≤ m + 1
  · rw [ite_eq_left h]
    apply diagram_tree_bound D none f hf hF c (by simp)
    intro s₀ _ P I w
    exact moment_tree_exact h hg C (g.pred C) b s w (hf w) s₀ 0 I
  · rw [ite_eq_right h]
    exact diagram_estimate_of_bounds D none f hf hF (by simp) hbound

end SigmaModel.DriftMapFold

