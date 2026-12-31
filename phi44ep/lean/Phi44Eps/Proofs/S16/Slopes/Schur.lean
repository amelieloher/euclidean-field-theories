module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Response.Signs

/-!
# Schur's bound for the smoothed response

Paper `paper/phi44eps.tex`, e.obs.schur (line 6652). The target is `responseSchur`. The kernel `K_ρ^{1/2} Γ_κ K_ρ^{1/2}` is symmetric since `Γ_κ` and `K_ρ^{1/2}` are, and nonnegative since the entries of the
three factors are. For a symmetric nonnegative kernel `S`, `2 u(x) u(y) ≤ u(x)² + u(y)²` gives `⟨u, S u⟩ ≤ ∑ₓ (∑_y S(x,y)) u(x)²`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace ObsSlopes

/-- Schur's bound for a symmetric nonnegative kernel. -/
private theorem schur {X : Type*} [Fintype X] {S : Matrix X X ℝ} (hS : S.IsSymm) (h0 : ∀ x y, 0 ≤ S x y) (u : X → ℝ) :
    u ⬝ᵥ (S *ᵥ u) ≤ ∑ x, (∑ y, S x y) * u x ^ 2 := by
  have h1 : u ⬝ᵥ (S *ᵥ u) ≤ ∑ x, ∑ y, (S x y * u x ^ 2 / 2 + S x y * u y ^ 2 / 2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    nlinarith only [mul_nonneg (h0 x y) (sq_nonneg (u x - u y))]
  have h2 : ∑ x, ∑ y, S x y * u y ^ 2 / 2 = ∑ x, ∑ y, S x y * u x ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hS.apply]
  refine h1.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

private theorem smooth_nonneg (M : ObsModel) (s : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth s x y :=
  Kernels.torusHeatKernel_nonneg M.N (by positivity) (x - y)

private theorem smooth_isSymm (M : ObsModel) (s : ℝ) : (M.smooth s).IsSymm :=
  Matrix.IsSymm.ext fun x y => by
    change torusHeatKernel M.N (s ^ 2 / 2) (y - x) = torusHeatKernel M.N (s ^ 2 / 2) (x - y)
    rw [← neg_sub x y]
    exact (torusFourier M.N).2.2.2.2.2.1 _ _

end ObsSlopes

open ObsSlopes

/-- **Schur's bound for the smoothed response** (`Phi44Eps.ResponseSchur.Stmt`, e.obs.schur, line 6652). -/
theorem responseSchur : Phi44Eps.ResponseSchur.Stmt := by
  intro M hM ρ h hρ κ hκ
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith only [h0, hρ]
  have hb : M.IsBase (.ofReal ρ) h :=
    ⟨⟨ENNReal.ofReal_pos.2 hρ0, fun e => absurd e ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith only [h0, hρ])⟩
  obtain ⟨hform, hpsd, -⟩ := responseBilinear M hM _ h hb κ hκ
  have hK := smooth_isSymm M ρ
  have hΓ : (M.responseMat (.ofReal ρ) h κ).IsSymm := (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hpsd.isHermitian.eq
  have hΓ0 (x y : TorusSite M.N) : 0 ≤ M.responseMat (.ofReal ρ) h κ x y :=
    ((obsOrderSigns M hM _ h ⟨hb, ENNReal.ofReal_le_ofReal hρ⟩ κ hκ).2 x y).1
  have hS : (M.smoothResponse ρ h κ).IsSymm := by
    rw [Matrix.IsSymm, ObsModel.smoothResponse, Matrix.transpose_mul, Matrix.transpose_mul, hK.eq, hΓ.eq, Matrix.mul_assoc]
  have hS0 (x y : TorusSite M.N) : 0 ≤ M.smoothResponse ρ h κ x y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (smooth_nonneg M ρ x w) (hΓ0 w z)) (smooth_nonneg M ρ z y)
  refine ⟨hS, hS0, fun u => ?_⟩
  have e : M.response (.ofReal ρ) h κ (M.smooth ρ *ᵥ u) (M.smooth ρ *ᵥ u) = u ⬝ᵥ (M.smoothResponse ρ h κ *ᵥ u) := by
    rw [hform, ObsModel.smoothResponse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, ← Matrix.mulVec_transpose, hK.eq]
  rw [e]
  exact schur hS hS0 u

end Phi44Eps.Proofs
