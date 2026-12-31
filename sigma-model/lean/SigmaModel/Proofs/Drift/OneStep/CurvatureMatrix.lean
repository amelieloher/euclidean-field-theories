module

public import SigmaModel.Proofs.Drift.OneStep.InsertionDifference
public import SigmaModel.Proofs.Drift.OneStep.AverageMatrixBounds
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Averaged two-insertion matrix bounds

L2406–L2408 and L2418. The weighted inverse and insertion
bounds yield the corresponding averaged curvature bounds.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

open Bg

@[expose] noncomputable def averageWeightBound (g : StepGrid) (b : ℝ) : ℝ :=
  ∑ j : g.block, ∑ l : g.block, Real.exp (b*euclNorm (l.val-j.val))

theorem averageWeightBound_nonneg (g : StepGrid) (b : ℝ) :
    0 ≤ averageWeightBound g b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _

theorem averaged_curvature_bounds {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {b M B D E N : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hN : 0 ≤ N)
    (H H' V V' : Matrix X X ℝ) (hH : IsUnit H) (hH' : IsUnit H')
    (hC : KernelBound P.dist b (H⁻¹ : Matrix X X ℝ) M M)
    (hC' : KernelBound P.dist b (H'⁻¹ : Matrix X X ℝ) M M)
    (hV : KernelBound P.dist b V B B) (hV' : KernelBound P.dist b V' B B)
    (hHδ : KernelBound P.dist b (H'-H) (D*E) (D*E))
    (hVδ : KernelBound P.dist b (V'-V) (D*N) (D*N)) (x y : Y) :
    let A := driftAverageMatrix g P Q
    let Z := H⁻¹*V*H⁻¹*V*H⁻¹
    let Z' := H'⁻¹*V'*H'⁻¹*V'*H'⁻¹
    let W := averageWeightBound g b
    |(A*Z*Aᵀ) x y| ≤ W*(M^3*B^2)*Real.exp (-(b*g.side)*Q.dist x y) ∧
      |(A*Z'*Aᵀ) x y-(A*Z*Aᵀ) x y| ≤
        W*(3*M^4*B^2*D*E+2*M^3*B*D*N)*Real.exp (-(b*g.side)*Q.dist x y) := by
  intro A Z Z' W
  have hCovδ := matrix_resolvent_change hb (DriftHighPrediction.dist_nonneg P)
    (DriftHighPrediction.dist_triangle P) H H' hH hH' hM (mul_nonneg hD hE) hC hC' hHδ
  have hCurvδ := matrix_second_insertion_change hb (DriftHighPrediction.dist_nonneg P)
    (DriftHighPrediction.dist_triangle P) hM hB (by positivity : 0 ≤ M*(D*E)*M)
    (mul_nonneg hD hN) hC hC' hV hV' hCovδ hVδ
  have hZ : KernelBound P.dist b Z (M^3*B^2) (M^3*B^2) := by
    have f {C C' : Matrix X X ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
        (hC : KernelBound P.dist b C s s) (hC' : KernelBound P.dist b C' t t) :=
      matrix_bound_mul hb (DriftHighPrediction.dist_nonneg P)
        (DriftHighPrediction.dist_triangle P) hs ht hC hC'
    have hz := f (by positivity : 0 ≤ M*B*M*B) hM
      (f (by positivity : 0 ≤ M*B*M) hB
        (f (mul_nonneg hM hB) hM (f hM hB hC hV) hC) hV) hC
    change KernelBound P.dist b (H⁻¹*V*H⁻¹*V*H⁻¹ : Matrix X X ℝ) (M^3*B^2) (M^3*B^2)
    rw [show M^3*B^2 = M*B*M*B*M by ring]
    exact hz
  refine ⟨average_matrix_bound hg P Q hPQ hb (by positivity) Z hZ x y,?_⟩
  have heq : (A*Z'*Aᵀ) x y-(A*Z*Aᵀ) x y = (A*(Z'-Z)*Aᵀ) x y := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
  rw [heq]
  have h := average_matrix_bound hg P Q hPQ hb (by positivity) _ hCurvδ x y
  change _ ≤ W*(3*M^2*B^2*(M*(D*E)*M)+2*M^3*B*(D*N))*Real.exp (-(b*g.side)*Q.dist x y) at h
  exact h.trans_eq (by ring)

end SigmaModel.DriftMapOneStepBounds
