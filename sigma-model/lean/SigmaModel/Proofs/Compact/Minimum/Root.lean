module

public import SigmaModel.Proofs.Compact.Minimum.Quadratic
public import SigmaModel.Proofs.Compact.Minimum.ForceDeriv
public import SigmaModel.Statements.Geom.Implicit

/-!
# Critical point and strict minimum (P2:L1049–1051).

The sup-norm contraction gives the root in a small coordinate cube. A
coercive Hessian identifies this root as the unique minimum on the larger
convex coordinate domain.
-/

public section

open scoped ENat Matrix

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] def scalarForce (f : (X → ℝ) → ℝ) (z : X → ℝ) (i : X) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

theorem scalarForce_zero (f : (X → ℝ) → ℝ) (z : X → ℝ) (h : scalarForce f z = 0) :
    fderiv ℝ f z = 0 := by
  ext v
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, zero_apply]
  change ∑ x, v x • scalarForce f z x = 0
  simp [h]

theorem scalarForce_deriv (f : (X → ℝ) → ℝ) (z : X → ℝ)
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) (x y : X) :
    fderiv ℝ (scalarForce f) z (Pi.single y 1) x =
      iteratedFDeriv ℝ 2 f z ![Pi.single y 1, Pi.single x 1] := by
  have h := coordinateForce_deriv f (fun x : X => Pi.single x 1) hf 1
    ![Pi.single y 1] x
  rw [iteratedFDeriv_one_apply] at h
  have he : (![Pi.single y (1 : ℝ), Pi.single x 1] : Fin 2 → X → ℝ) =
      Fin.snoc ![Pi.single y 1] (Pi.single x 1) := by
    funext i
    fin_cases i <;> rfl
  rw [← he] at h
  unfold scalarForce
  simpa only [Matrix.cons_val_zero] using h

/-- A uniform inverse row bound, small gradient and small Hessian perturbation
give a critical point which is strictly minimal on the entire convex set. -/
theorem critical_minimum (hRoot : ImplicitBallRoot.Stmt)
    (s : Set (X → ℝ)) (hs : Convex ℝ s) (r N γ ε : ℝ) (hr : 0 < r) (hN : 0 < N)
    (hε : ε < γ) (hεN : ε ≤ 1 / (2 * N))
    (hball : Metric.ball 0 (2 * r) ⊆ s)
    (f : (X → ℝ) → ℝ) (hf : ∀ z ∈ s, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z)
    (A : Matrix X X ℝ) (hA : A.IsSymm) (hunit : IsUnit A)
    (hcoerc : ∀ v, γ * ∑ x, v x ^ 2 ≤ quadratic A v)
    (hinv : ∀ x, ∑ y, |A⁻¹ x y| ≤ N)
    (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hws : ∀ x y, w x y = w y x)
    (hrow : ∀ x, ∑ y, w x y ≤ ε)
    (hhess : ∀ z ∈ s, ∀ x y,
      |iteratedFDeriv ℝ 2 f z ![Pi.single x 1, Pi.single y 1] - A x y| ≤ w x y)
    (hforce : ‖scalarForce f 0‖ ≤ r / (4 * N)) :
    ∃ z ∈ Metric.ball 0 r, fderiv ℝ f z = 0 ∧ ‖z‖ ≤ 2 * N * ‖scalarForce f 0‖ ∧
      (∀ v ∈ s, v ≠ z → f z < f v) ∧
      ∀ v ∈ Metric.closedBall 0 r, scalarForce f v = 0 → v = z := by
  have hF : ContDiffOn ℝ 1 (scalarForce f) (Metric.ball 0 (2 * r)) := by
    intro z hz
    exact ((coordinateForce_smooth f (fun x : X => Pi.single x 1) (hf z (hball hz))).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffWithinAt
  have hJac (z : X → ℝ) (hz : z ∈ Metric.closedBall 0 r) (x : X) :
      ∑ y, |fderiv ℝ (scalarForce f) z (Pi.single y 1) x - A x y| ≤ 1 / (2 * N) := by
    have hz' : z ∈ s := hball (Metric.mem_ball.mpr (show dist z 0 < 2 * r from
      lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))
    apply le_trans _ ((hrow x).trans hεN)
    apply Finset.sum_le_sum
    intro y _
    rw [scalarForce_deriv f z (hf z hz') x y]
    have hs' : A x y = A y x := congrFun (congrFun hA y) x
    rw [hs', hws x y]
    exact hhess z hz' y x
  obtain ⟨z, hz, hzero, hnorm, huniq⟩ := hRoot X r N hr hN A hunit hinv _ hF hforce hJac
  have hcrit := scalarForce_zero f z hzero
  have hpos (z : X → ℝ) (hz : z ∈ s) (d : X → ℝ) (hd : d ≠ 0) :
      0 < iteratedFDeriv ℝ 2 f z ![d, d] := by
    have h := scalar_quadratic_perturbation A _ w hw hws hrow hcoerc (hhess z hz) d
    rw [← scalar_hessian_eval] at h
    apply lt_of_lt_of_le _ h
    apply mul_pos (sub_pos.mpr hε)
    obtain ⟨x, hx⟩ : ∃ x, d x ≠ 0 := by
      by_contra! hn
      apply hd
      funext x
      exact hn x
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hx)
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  refine ⟨z, hz, hcrit, hnorm, ?_, huniq⟩
  exact strict_min_of_hessian s hs f (fun z hz => (hf z hz).of_le (by simp)) hpos z
    (hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (by linarith)))) hcrit

end

end SigmaModel.CompactMinimumTools
