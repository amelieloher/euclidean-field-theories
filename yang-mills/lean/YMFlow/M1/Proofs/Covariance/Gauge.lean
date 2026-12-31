module

public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Taylor.Taylor20

/-!
# Covariance: the axial gauge

Every finitely supported field `A` is, up to the gradient of a finitely supported function, a field which
vanishes on the tree `𝒯` (`inTree`): `∇lamF A = A` on `𝒯`. (The path sums along the axial tree, as in
Statement 4.9, copied into this namespace.)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

theorem gauge_exists {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ →₀ ℝ) :
    ∃ φ : Pt ℤ →₀ ℝ, ∀ e, inTree b e → grad ⇑φ e = A e :=
  ⟨Lib.Taylor.lamF hb A, fun _ he => Lib.Taylor.grad_lamA_tree hb A he⟩

end YMFlow.M1.Covariance
