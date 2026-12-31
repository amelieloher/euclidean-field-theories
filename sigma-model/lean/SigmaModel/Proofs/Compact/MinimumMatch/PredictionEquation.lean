module

public import SigmaModel.Proofs.Compact.MinimumMatch.ResidualRead
public import SigmaModel.Statements.Compact.Kernels

/-!
# Prediction residual identity, P2:L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

/-- A row equation and its inverse apply unchanged to vector-valued fields. -/
theorem matrix_apply_comp {X Y Z E : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ)
    (v : Z → E) (x : X) :
    ∑ y, A x y • (∑ z, B y z • v z) = ∑ z, (A * B) x z • v z := by
  simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
  exact Finset.sum_comm

theorem prediction_residual_identity {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hCA : g.C φ K * g.A φ K = 1) (V : Config g.Y n) (w : g.X → Amb n) (x : g.X) :
    w x - g.predict φ K V x =
      ∑ y, g.C φ K x y • ((∑ z, g.A φ K y z • w z) -
        ∑ Y, g.Q φ Y y • (V Y : Amb n)) := by
  simp only [smul_sub, Finset.sum_sub_distrib, Grid.predict]
  rw [matrix_apply_comp (g.C φ K) (g.A φ K) w x, hCA]
  have h₁ : (∑ z, (1 : Matrix g.X g.X ℝ) x z • w z) = w x := by
    classical
    simp [Matrix.one_apply]
  rw [h₁]
  congr 1
  exact (matrix_apply_comp (g.C φ K) (g.Q φ).transpose (fun Y => (V Y : Amb n)) x).symm

/-- Local approximate normal equations imply local prediction agreement. -/
theorem prediction_residual_bound {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hCA : g.C φ K * g.A φ K = 1) (V : Config g.Y n) (w : g.X → Amb n)
    (x : g.X) {r a A B M e : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hmass : ∑ y, Real.exp (-(a / 2) * siteDist x y) ≤ B)
    (hC : ∀ y, |g.C φ K x y| ≤ A * Real.exp (-a * siteDist x y))
    (hres : ∀ y, ‖(∑ z, g.A φ K y z • w z) -
      ∑ Y, g.Q φ Y y • (V Y : Amb n)‖ ≤ M)
    (hlocal : ∀ y, (siteDist x y : ℝ) ≤ r →
      ‖(∑ z, g.A φ K y z • w z) - ∑ Y, g.Q φ Y y • (V Y : Amb n)‖ ≤ e) :
    ‖w x - g.predict φ K V x‖ ≤ A * B * (e + M * Real.exp (-(a / 2) * r)) := by
  rw [prediction_residual_identity φ K hCA V w x]
  exact local_residual_read (fun y => (siteDist x y : ℝ)) ha hA hM he
    (fun _ => by positivity) hmass _ hC _ hres hlocal

end SigmaModel.CompactMinimumComparison
