module

public import SigmaModel.Proofs.Drift.MapFolding.PairShapeFolding
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Folding the derivative of the complete centered pair

L2435–L2438. Sum over the finite joined shapes after evaluating the
two independent vertex families, with no winding in the sextic case.
-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftMapFold

open Classical in
@[expose] noncomputable def projectedPairSquare {d n l m L : ℕ} [NeZero L]
    (φ : ℝ → ℝ) (C K : Lattice → Lattice → ℝ)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (s : ℕ) [NeZero s] : DriftTensor d (Site s s) m :=
  let P := Periods.square (L * s) (L * s)
  let Q := Periods.square s s
  let C' := foldKernel P.lift P.proj C
  let K' := foldKernel P.lift Q.proj K
  let S : Matrix (Site (L * s) (L * s) × Fin d) (Site (L * s) (L * s) × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C' x.1 y.1 else 0
  fun I w => ∑ x, ∑ y, driftDerivative
    ((projectedVertex (ordinaryGrid φ L) P Q b x).gaussianPairCovariance
      (projectedVertex (ordinaryGrid φ L) P Q b' y) K' S) I w

open Classical in
theorem pair_family_folding {d n l m L : ℕ} [NeZero L] (hn : n + l ≤ 8) (hm : m + 1 ≤ 6)
    (hd : 0 < d) {φ : ℝ → ℝ} {ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular ag)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9 * c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let g := ordinaryGrid φ L
    ∃ H : ℝ, 0 ≤ H ∧ (m = 5 → H = 0) ∧
      ∀ (C : Lattice → Lattice → ℝ),
        (∀ x y, |C x y| ≤ A * (g.side : ℝ) ^ 2 *
          Real.exp (-cs * euclNorm (x - y) / g.side)) →
        (∀ x Y, |g.pred C x Y| +
          (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
            A * Real.exp (-cs * euclNorm (g.index x - Y))) →
        (∀ a x y, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = C x y) →
        (∀ a x y, g.pred C (g.mat *ᵥ a + x) (a + y) = g.pred C x y) →
        (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square (L * s) (L * s)
          let C' := foldKernel P.lift P.proj C
          (Matrix.of (fun x y : Site (L * s) (L * s) × Fin d =>
            if x.2 = y.2 then C' x.1 y.1 else 0)).PosSemidef) →
        ∀ (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ),
          CoarseVertexBound g (128 * c) B b → CoarseVertexBound g (128 * c) B b' →
          ∃ T : DriftTensor d Lattice (m + 1),
            TensorFoldEstimate (d := d) (n := m) c H
              (fun s _ => projectedPairSquare (m := m + 1) (L := L) φ C (g.pred C) b b' s) T := by
  classical
  intro g
  choose H hH hzero hfold using
    fun s : ConnectedShape n l (m + 1) => pair_shape_folding (d := d) hn hm hg.lawful hc hcs hA hB s
  refine ⟨∑ s, H s, sum_nonneg (fun s _ => hH s), fun h => sum_eq_zero (fun s _ => hzero s h), ?_⟩
  intro C hC hK hCt hKt hS b b' hb hb'
  let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
  let F (s : ConnectedShape n l (m + 1)) (s₀ : ℕ) [NeZero s₀]
      (I : Fin (m + 1) → Site s₀ s₀) (w : Fin (m + 1) → Amb d) :=
    ∑' J : U, (pairOffsets g s J.1 J.2 0).torusDiagramSum (Periods.square s₀ s₀)
      (some (pairJoin s)) I (pairLiftWeight hg.lawful C (g.pred C) b b' s J.1 J.2 w)
  let T (s : ConnectedShape n l (m + 1)) (I : Fin (m + 1) → Lattice)
      (w : Fin (m + 1) → Amb d) :=
    ∑' J : U, (pairOffsets g s J.1 J.2 0).planePointSum (some (pairJoin s)) 0 I
      (pairLiftWeight hg.lawful C (g.pred C) b b' s J.1 J.2 w)
  have h := tensor_fold_linear_combination c H (fun _ => 1) hH F T
    (fun s => hfold s C hC hK b b' hb hb')
  simp only [abs_one, one_mul] at h
  refine ⟨fun I w => ∑ s, T s I w, ?_⟩
  have he : (fun (s₀ : ℕ) [NeZero s₀] I w => ∑ s, F s s₀ I w) =
      (fun (s₀ : ℕ) [NeZero s₀] => projectedPairSquare (L := L) φ C (g.pred C) b b' s₀) := by
    funext s₀ inst I w
    let P := Periods.square (L * s₀) (L * s₀)
    let Q := Periods.square s₀ s₀
    have hcs₀ : 0 < cs := by linarith
    have hC₁ (s : ConnectedShape n l (m + 1)) (J : Fin n → DriftVertexSlot d)
        (J' : Fin l → DriftVertexSlot d) j :
        Summable fun z => |planeCovarianceEdge hg.lawful C
          (pairNoiseLeft s J J' j) (pairNoiseRight s J J' j) z| :=
      ((summable_lattice_exp hcs₀).mul_left _).of_nonneg_of_le
        (fun _ => abs_nonneg _) fun z => covariance_edge_bound hg.lawful hA hcs₀.le C hC _ _ z
    have hK₁ (s : ConnectedShape n l (m + 1)) (J : Fin n → DriftVertexSlot d)
        (J' : Fin l → DriftVertexSlot d) i :
        Summable fun z => |planeExternalEdge hg.lawful (g.pred C) (pairExternal s J J' w i) z| :=
      ((summable_lattice_exp hcs₀).mul_left _).of_nonneg_of_le
        (fun _ => abs_nonneg _) fun z => outer_edge_bound_scaled hg.lawful hA C hK _ z
    have h' := pair_family_formula hg.lawful P Q (ObsFold.square_coarse φ L s₀)
      C (g.pred C) hCt hKt b b' (coarse_abs_summable (by positivity) hb)
      (coarse_abs_summable (by positivity) hb') I w (0, ⟨0, hd⟩) hC₁ hK₁ (hS s₀)
    simpa only [F, projectedPairSquare, pair_offsets_independent] using h'.symm
  rw [he] at h
  exact h

end SigmaModel.DriftMapFold

