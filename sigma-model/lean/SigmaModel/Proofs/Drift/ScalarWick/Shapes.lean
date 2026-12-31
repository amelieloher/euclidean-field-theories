module

public import SigmaModel.Proofs.Drift.ScalarWick.Area
public import SigmaModel.Proofs.Drift.MapFolding.MomentBounds
public import SigmaModel.Proofs.Drift.MapFolding.PairBounds

/-!
# Scalar moment and connected pair shapes, L2257–2263 and L2238–2241.
No prediction edge survives evaluation at zero.
-/

public section

open Finset
open scoped Matrix
namespace SigmaModel.DriftScalarWick
open DriftMapFold

noncomputable section

open Classical in
theorem moment_shape_area {d n : ℕ} (hn : n ≤ 6) {g : StepGrid} (hg : g.IsLawful)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9*c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (p : MomentShape n 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (C : Lattice → Lattice → ℝ),
      (∀ x y, |C x y| ≤ A * (g.side : ℝ)^2 * Real.exp (-cs * euclNorm (x - y) / g.side)) →
      ∀ (b : (Fin n → DriftVertexSlot d) → ℝ), CoarseVertexBound g (128*c) B b →
      AreaLimit c H (fun s _ => ∑' J,
        (momentOffsets g p J 0).torusDiagramSum (Periods.square s s) none 0
          (momentLiftWeight hg C 0 b p J 0)) := by
  let M := A * (g.side : ℝ)^2 * Real.exp (4 * cs)
  have hM : 0 ≤ M := by positivity
  obtain ⟨H, hH, hprod⟩ := scalar_diagram_products (A := Fin n → DriftVertexSlot d)
    (J := ↥p.2.1.val.parts) hc hM (mul_nonneg hB (Real.exp_pos (256*c)).le)
  refine ⟨H, hH, fun C hC b hb => ?_⟩
  let D (J : Fin n → DriftVertexSlot d) := momentOffsets g p J 0
  let E (J : Fin n → DriftVertexSlot d) j := planeCovarianceEdge hg C
    (momentNoiseLeft p J j) (momentNoiseRight p J j)
  have hE (J) (j) (z : Lattice) : |E J j z| ≤ M * Real.exp (-(8*c+c)*euclNorm z) := by
    refine (covariance_edge_bound hg hA (show 0 ≤ cs by linarith) C hC _ _ z).trans ?_
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcs (ObsTorus.euclNorm_nonneg z)]
  obtain ⟨hW, hWB⟩ := moment_shape_weight_bound hn (by decide : 0 ≤ 6) hg hc.le p b hb
  have h := hprod D none (by simp) (fun J => b J * momentSpinWeight p J) E hE hW hWB
  obtain ⟨b₀, hb₀⟩ := h
  refine ⟨b₀, fun s _ => ?_⟩
  have he (J : Fin n → DriftVertexSlot d) :
      momentLiftWeight hg C 0 b p J 0 =
        fun z => (b J * momentSpinWeight p J) * ((∏ j, E J j (z.1 j)) * ∏ _ : Fin 0, (0 : ℝ)) := by
    funext z
    simp only [momentLiftWeight, E, Fintype.prod_empty, mul_one]
  simp_rw [he]
  exact hb₀ s

open Classical in
theorem pair_shape_area {d n l : ℕ} (hn : n+l ≤ 8) {g : StepGrid} (hg : g.IsLawful)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9*c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (p : ConnectedShape n l 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (C : Lattice → Lattice → ℝ),
      (∀ x y, |C x y| ≤ A * (g.side : ℝ)^2 * Real.exp (-cs * euclNorm (x - y) / g.side)) →
      ∀ (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ),
      CoarseVertexBound g (128*c) B b → CoarseVertexBound g (128*c) B b' →
      AreaLimit c H (fun s _ => ∑' J : (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d),
        (pairOffsets g p J.1 J.2 0).torusDiagramSum (Periods.square s s) (some (pairJoin p)) 0
          (pairLiftWeight hg C 0 b b' p J.1 J.2 0)) := by
  let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
  let M := A * (g.side : ℝ)^2 * Real.exp (4 * cs)
  have hM : 0 ≤ M := by positivity
  obtain ⟨H, hH, hprod⟩ := scalar_diagram_products (A := U)
    (J := ↥p.2.2.1.val.parts) hc hM (mul_nonneg (mul_nonneg hB hB) (Real.exp_pos (256*c)).le)
  refine ⟨H, hH, fun C hC b b' hb hb' => ?_⟩
  let D (J : U) := pairOffsets g p J.1 J.2 0
  let E (J : U) j := planeCovarianceEdge hg C (pairNoiseLeft p J.1 J.2 j)
    (pairNoiseRight p J.1 J.2 j)
  have hE (J) (j) (z : Lattice) : |E J j z| ≤ M * Real.exp (-(8*c+c)*euclNorm z) := by
    refine (covariance_edge_bound hg hA (show 0 ≤ cs by linarith) C hC _ _ z).trans ?_
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcs (ObsTorus.euclNorm_nonneg z)]
  have hj (J : U) j (h : some (pairJoin p) = some j) : (D J).crosses j = true := by
    rw [← Option.some.inj h]
    exact pair_offsets_join g p J.1 J.2 0
  obtain ⟨hW, hWB⟩ := pair_shape_weight_bound hn (by decide : 0 ≤ 6) hg hc.le hB p b b' hb hb'
  have h := hprod D (some (pairJoin p)) hj
    (fun J => b J.1 * b' J.2 * pairSpinWeight p J.1 J.2) E hE hW hWB
  obtain ⟨b₀, hb₀⟩ := h
  refine ⟨b₀, fun s _ => ?_⟩
  have he (J : U) :
      pairLiftWeight hg C 0 b b' p J.1 J.2 0 =
        fun z => (b J.1 * b' J.2 * pairSpinWeight p J.1 J.2) *
          ((∏ j, E J j (z.1 j)) * ∏ _ : Fin 0, (0 : ℝ)) := by
    funext z
    simp only [pairLiftWeight, E, Fintype.prod_empty, mul_one]
  simp_rw [he]
  exact hb₀ s

end
end SigmaModel.DriftScalarWick
