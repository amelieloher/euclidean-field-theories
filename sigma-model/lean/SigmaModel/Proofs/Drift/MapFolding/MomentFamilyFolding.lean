module

public import SigmaModel.Proofs.Drift.MapFolding.MomentShapeFolding
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Folding the derivative of a complete projected vertex expectation

L2435–L2438. The finitely many diagram shapes share a uniform
coefficient bound and the same covariance and prediction estimates.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg
open scoped Matrix

namespace SigmaModel.DriftMapFold

open Classical in
@[expose] noncomputable def projectedMomentSquare {d n m L : ℕ} [NeZero L]
    (φ : ℝ → ℝ) (C K : Lattice → Lattice → ℝ)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (s : ℕ) [NeZero s] :
    DriftTensor d (Site s s) m :=
  let P := Periods.square (L * s) (L * s)
  let Q := Periods.square s s
  let C' := foldKernel P.lift P.proj C
  let K' := foldKernel P.lift Q.proj K
  let S : Matrix (Site (L * s) (L * s) × Fin d) (Site (L * s) (L * s) × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C' x.1 y.1 else 0
  fun I w => ∑ x, driftDerivative (fun v =>
    ∫ z, (projectedVertex (ordinaryGrid φ L) P Q b x).eval
      (ActionMonomial.gaussianField K' z v) v ∂gaussianCoords 0 S) I w

open Classical in
theorem moment_family_folding {d n m L : ℕ} [NeZero L] (hn : n ≤ 6) (hm : m + 1 ≤ 6)
    (hd : 0 < d) {φ : ℝ → ℝ} {ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular ag)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9 * c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let g := ordinaryGrid φ L
    ∃ H : ℝ, 0 ≤ H ∧ (n ≤ m + 1 → H = 0) ∧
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
        ∀ (b : (Fin n → DriftVertexSlot d) → ℝ), CoarseVertexBound g (128 * c) B b →
          ∃ T : DriftTensor d Lattice (m + 1),
            TensorFoldEstimate (d := d) (n := m) c H
              (fun s _ => projectedMomentSquare (m := m + 1) (L := L) φ C (g.pred C) b s) T := by
  classical
  intro g
  choose H hH hzero hfold using
    fun s : MomentShape n (m + 1) => moment_shape_folding (d := d) hn hm hg.lawful hc hcs hA hB s
  refine ⟨∑ s, H s, sum_nonneg (fun s _ => hH s), fun h => sum_eq_zero (fun s _ => hzero s h), ?_⟩
  intro C hC hK hCt hKt hS b hb
  let F (s : MomentShape n (m + 1)) (s₀ : ℕ) [NeZero s₀]
      (I : Fin (m + 1) → Site s₀ s₀) (w : Fin (m + 1) → Amb d) :=
    ∑' J, (momentOffsets g s J 0).torusDiagramSum (Periods.square s₀ s₀) none I
      (momentLiftWeight hg.lawful C (g.pred C) b s J w)
  let T (s : MomentShape n (m + 1)) (I : Fin (m + 1) → Lattice)
      (w : Fin (m + 1) → Amb d) :=
    ∑' J, (momentOffsets g s J 0).planePointSum none 0 I
      (momentLiftWeight hg.lawful C (g.pred C) b s J w)
  have h := tensor_fold_linear_combination c H (fun _ => 1) hH F T
    (fun s => hfold s C hC hK b hb)
  simp only [abs_one, one_mul] at h
  refine ⟨fun I w => ∑ s, T s I w, ?_⟩
  have he : (fun (s₀ : ℕ) [NeZero s₀] I w => ∑ s, F s s₀ I w) =
      (fun (s₀ : ℕ) [NeZero s₀] => projectedMomentSquare (L := L) φ C (g.pred C) b s₀) := by
    funext s₀ inst I w
    let P := Periods.square (L * s₀) (L * s₀)
    let Q := Periods.square s₀ s₀
    have hcs₀ : 0 < cs := by linarith
    have hC₁ (s : MomentShape n (m + 1)) (J : Fin n → DriftVertexSlot d) j :
        Summable fun z => |planeCovarianceEdge hg.lawful C
          (momentNoiseLeft s J j) (momentNoiseRight s J j) z| :=
      ((summable_lattice_exp hcs₀).mul_left _).of_nonneg_of_le
        (fun _ => abs_nonneg _) fun z => covariance_edge_bound hg.lawful hA hcs₀.le C hC _ _ z
    have hK₁ (s : MomentShape n (m + 1)) (J : Fin n → DriftVertexSlot d) i :
        Summable fun z => |planeExternalEdge hg.lawful (g.pred C) (momentExternal s J w i) z| :=
      ((summable_lattice_exp hcs₀).mul_left _).of_nonneg_of_le
        (fun _ => abs_nonneg _) fun z => outer_edge_bound_scaled hg.lawful hA C hK _ z
    have h' := moment_family_formula hg.lawful P Q (ObsFold.square_coarse φ L s₀)
      C (g.pred C) hCt hKt b (coarse_abs_summable (by positivity) hb) I w
      (0, ⟨0, hd⟩) hC₁ hK₁ (hS s₀)
    simpa only [F, projectedMomentSquare, moment_offsets_independent] using h'.symm
  rw [he] at h
  exact h

end SigmaModel.DriftMapFold

