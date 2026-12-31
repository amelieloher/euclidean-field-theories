module

public import YMFlow.M2.Proofs.LaplaceAsymp.Scale
public import YMFlow.M2.Proofs.LaplaceAsymp.Y0
import YMFlow.Lib.Laplace.RQ10
public import YMFlow.Lib.SUChart.SUChart06

/-!
# Norms in the orthonormal coordinates

`Σ_f ‖X_f(z)‖² = ‖z‖²`, `‖X_f(z)‖ ≤ ‖z‖`, `‖emb z‖ ≤ ‖z‖` (sup norm).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset
open scoped RealInnerProductSpace

variable {N : ℕ}

theorem sum_norm_coordE_sq {ι : Type} [Fintype ι] (z : EuclideanSpace ℝ (ι × LieIdx N)) :
    ∑ f, ‖Lib.SUChart.coordE ι N z f‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [Lib.Laplace.norm_coordE_sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type]

theorem norm_emb_le {b : ℕ} {L : ℕ+} (z : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    ‖(emb z : Field (Torus L) (Lie N))‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  by_cases he : inTreeT b e
  · simp [emb, he]
  · rw [show e = (⟨e, he⟩ : FreeT b L).1 from rfl, emb_free]
    exact Lib.Laplace.norm_coordE_le z _

theorem emb_tree {b : ℕ} {L : ℕ+} (z : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (e : Link (Torus L))
    (he : inTreeT b e) : (emb z : Field (Torus L) (Lie N)) e = 0 := by
  simp [emb, he]

theorem norm_le_of_forall {L : ℕ+} {B : Field (Torus L) (Lie N)} {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) : ‖B‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 hB

end YMFlow.M2.Proofs.LaplaceAsymp
