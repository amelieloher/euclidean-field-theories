module

public import YMFlow.M2.Proofs.DetInterp.Grad
public import YMFlow.Lib.SUChart.PJ1

/-!
# x.detinterp, helper: `𝒦̃ = 𝒢 · blk(𝒦(t/b²)) · 𝒢*` (Step 1, 11:32-35, 11:162)

`Ũ^{(t)} = g_∘U^{(t/b²)}` (`magTilde`) and the gauge covariance of the Hessian of the gauge invariant
`W_{∞,0}`, `H(gU)(e,e',X',Y') = H(U)(e,e',Ad_{g(x_e)⁻¹}X',Ad_{g(x_{e'})⁻¹}Y')`, with its bilinearity
(`actionHess_gauge`, `actionHess_basis_left`, `actionHess_basis_right` of `YMFlow.Lib.SUChart.PJ1`), give `𝒦̃ = Φ(𝒦)` (`hess_eq`).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Taylor Matrix

namespace YMFlow.M2.Proofs.DetInterp

variable {N : ℕ}

theorem mul_gCt_apply {κ : Type} (X : Lie N) (b : ℕ) (t : ℝ) (y : Pt ℤ) (M : Matrix κ (CellIdx b N) ℝ)
    (i : κ) (a : CellIdx b N) :
    (M * (gC X b t y).transpose) i a = ∑ l, M i (a.1, a.2.1, l) * Ead X (t * wB b y a.1) a.2.2 l := by
  have e : M * (gC X b t y).transpose = (gC X b t y * M.transpose).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e, Matrix.transpose_apply, gC_mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- **The pointwise identity**: the Hessian at `Ũ^{(t)}` is `g_∘ H(U^{(t/b²)}) g_∘*`. -/
theorem hess_pt {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') {b : ℕ} (X : Lie N)
    (t : ℝ) (y y' : Pt ℤ) (a a' : CellIdx b N) :
    actionHess W (magTilde b X t) (a.link y) (a'.link y') (lieBasis N a.2.2) (lieBasis N a'.2.2) =
      (gC X b t y * (bkF b ((b : ℝ) ^ 2)⁻¹ (fun t x x' (i j : CellIdx 1 N) => actionHess W (magField X t) (i.link x)
        (j.link x') (lieBasis N i.2.2) (lieBasis N j.2.2)) t y y' * (gC X b t y').transpose)) a a' := by
  have hs : t / (b : ℝ) ^ 2 = ((b : ℝ) ^ 2)⁻¹ * t := div_eq_inv_mul _ _
  rw [magTilde, YMFlow.Lib.SUChart.actionHess_gauge, YMFlow.Lib.SUChart.actionHess_basis_left, gC_mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [YMFlow.Lib.SUChart.actionHess_basis_right, mul_gCt_apply, Finset.mul_sum]
  rw [cellTreeGaugeZ_magField, YMFlow.Lib.SUChart.inner_inv_Ead]
  have e1 : t / (b : ℝ) ^ 2 * phB b (a.link y).1 = t * wB b y a.1 := by
    rw [wB]; show t / (b : ℝ) ^ 2 * phB b (fp b y a.1) = _; ring
  rw [e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [cellTreeGaugeZ_magField, YMFlow.Lib.SUChart.inner_inv_Ead]
  have e2 : t / (b : ℝ) ^ 2 * phB b (a'.link y').1 = t * wB b y' a'.1 := by
    rw [wB]; show t / (b : ℝ) ^ 2 * phB b (fp b y' a'.1) = _; ring
  rw [e2]
  simp only [bkF, link_one, hs]
  have e3 : CellIdx.link y a = (fp b y a.1, a.2.1) := rfl
  have e4 : CellIdx.link y' a' = (fp b y' a'.1, a'.2.1) := rfl
  rw [e3, e4]
  ring

theorem th1_bound (l : Link ℤ) : |thB 1 l| ≤ 1 * |(l.1 0 : ℝ)| + 0 := by
  rw [thB_one, YMFlow.Lib.Laplace.th1]
  split_ifs <;> simp

/-- **`𝒦̃ = Φ(𝒦)`**. -/
theorem hess_eq {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) {b : ℕ}
    (X : Lie N) : Ktilde b W0 X = bconj b ((b : ℝ) ^ 2)⁻¹ (dG X b) (dG X b) (Kcoarse W0 X) := by
  have hO : ∀ n x x' (i j : CellIdx 1 N), Kcoarse W0 X n x x' i j = taylorCoeff n (fun t =>
      actionHess W0.toLocalTerms (magField X t) (i.link x) (j.link x') (lieBasis N i.2.2) (lieBasis N j.2.2)) :=
    fun _ _ _ _ _ => rfl
  have hf : ∀ x x' (i j : CellIdx 1 N), ∃ d, TD (fun t => actionHess W0.toLocalTerms (magField X t) (i.link x)
      (j.link x') (lieBasis N i.2.2) (lieBasis N j.2.2)) d := fun x x' i j => by
    rw [show magField X = linF_CovOps (thB 1) X from funext (magField_eq_CovOps X)]
    exact ⟨_, hess_TD W0.toLocalTerms (thB 1) zero_le_one le_rfl th1_bound X _ _ _ _⟩
  have hT := TDK_bconj (b := b) ((b : ℝ) ^ 2)⁻¹ hO hf (G := gC X b) (fun y i j => TD_gfun X _ _ _ y i j)
    (G' := gC X b) (fun y i j => TD_gfun X _ _ _ y i j)
  refine TDK_unique hT fun n y y' a a' => ?_
  show taylorCoeff n _ = _
  congr 1
  funext t
  exact hess_pt W0.toLocalTerms X t y y' a a'

end YMFlow.M2.Proofs.DetInterp
