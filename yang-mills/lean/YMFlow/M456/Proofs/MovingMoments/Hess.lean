module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Haar.Haar02

/-!
# l.movingmoments: the Hessian of a smooth function as a quadratic form

`Hess H(V)(B,B)` is `D²G(0)[B,B]` for `G(a) = H(e^a V)` (the curve `t ↦ e^{tB}V` is the image of a line
in the chart), hence `Σ_{a,b} B^a B^b formMat(Hess H(V))_{ab}` (13:270, "the Hessian of `H_m` at `U^♮` is
read by its matrix"). The difference of two such quadratic forms is bounded through the operator norms of
the blocks (`abs_quad_le`), which is how (e.rootmatrix) enters the energy.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- 13:270: the Hessian of a smooth function is the quadratic form of its matrix. -/
theorem vHess_eq_formMat {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H)
    (V : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess H V B = ∑ a, ∑ b, cmp B a * cmp B b * formMat (fun B' => HS.vHess H V B') a b := by
  set G : Field (Torus L) (Lie N) → ℝ := fun a => H (HS.expMul a V)
  have hG : ContDiffAt ℝ 2 G 0 := (hH V).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hq : ∀ B' : Field (Torus L) (Lie N), HS.vHess H V B' = iteratedFDeriv ℝ 2 G 0 ![B', B'] := by
    intro B'
    rw [← YMFlow.Lib.Taylor.iteratedDeriv_line_TorusMoment hG B']
    rfl
  have hf : ∀ a b, formMat (fun B' => HS.vHess H V B') a b =
      iteratedFDeriv ℝ 2 G 0 ![HS.basisAt a, HS.basisAt b] := by
    intro a b
    have : (fun B' => HS.vHess H V B') = fun B' => iteratedFDeriv ℝ 2 G 0 ![B', B'] := funext hq
    rw [formMat, this, YMFlow.Lib.Taylor.bilinOf_hess hG]
    rfl
  simp only [hf]
  rw [hq B]
  conv_lhs => rw [recon B]
  rw [YMFlow.Lib.OneStep.map_sum_two]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hab := (iteratedFDeriv ℝ 2 G 0).map_smul_univ ![cmp B a, cmp B b] ![HS.basisAt a, HS.basisAt b]
  rw [Fin.prod_univ_two, smul_eq_mul] at hab
  refine Eq.trans (congrArg _ ?_) hab
  funext i
  fin_cases i <;> rfl

section Quad

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `|xᵀMy| ≤ |x| |y| ‖M‖`. -/
theorem abs_bilin_le (M : Matrix n n ℝ) (x y : n → ℝ) :
    |∑ i, ∑ j, x i * y j * M i j| ≤
      ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * matOpNorm M := by
  have h := Matrix.inner_toEuclideanCLM M (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have e : ∑ i, ∑ j, x i * y j * M i j =
      inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M (WithLp.toLp 2 y)) := by
    rw [h]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show _ = x i * (M i j * y j)
    ring
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_assoc, matOpNorm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mul_comm]
  exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M).le_opNorm _

end Quad

/-- The coordinates of a vector of the Lie algebra in the basis have the norm of the vector. -/
theorem norm_coords (v : Lie N) :
    ‖WithLp.toLp 2 (fun i => inner ℝ v (lieBasis N i))‖ = ‖v‖ := by
  have : WithLp.toLp 2 (fun i => inner ℝ v (lieBasis N i)) = (lieBasis N).repr v := by
    ext i
    rw [(lieBasis N).repr_apply_apply, real_inner_comm]
  rw [this, LinearIsometryEquiv.norm_map]

theorem inner_eq_sum_cmp (B : Field (Torus L) (Lie N)) (e e' : Link (Torus L)) :
    inner ℝ (B e) (B e') = ∑ i, cmp B (e, i) * cmp B (e', i) := by
  rw [← (lieBasis N).sum_inner_mul_inner (B e) (B e')]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = inner ℝ (B e) (lieBasis N i) * inner ℝ (B e') (lieBasis N i)
  rw [real_inner_comm (lieBasis N i) (B e')]

theorem quad_split {ι : Type} [Fintype ι] (M : Matrix (HS.VecIdx ι N) (HS.VecIdx ι N) ℝ)
    (x : HS.VecIdx ι N → ℝ) :
    ∑ a, ∑ b, x a * x b * M a b = ∑ e, ∑ e', ∑ i, ∑ j, x (e, i) * x (e', j) * M (e, i) (e', j) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]

/-- The quadratic form of `M` against the scalar kernel `k`, block by block (for (e.rootmatrix)). -/
theorem abs_quad_sub_le (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ)
    (k : Link (Torus L) → Link (Torus L) → ℝ) (B : Field (Torus L) (Lie N)) :
    |∑ a, ∑ b, cmp B a * cmp B b * M a b - ∑ e, ∑ e', k e e' * inner ℝ (B e) (B e')| ≤
      ∑ e, ∑ e', ‖B e‖ * ‖B e'‖ *
        matOpNorm (blockOf M e e' - k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
  rw [quad_split M (cmp B)]
  change |∑ e, ∑ e', ∑ i, ∑ j, cmp B (e, i) * cmp B (e', j) * blockOf M e e' i j - _| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ => ?_)
  have hk : k e e' * inner ℝ (B e) (B e') = ∑ i, ∑ j, cmp B (e, i) * cmp B (e', j) *
      (k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) i j := by
    rw [inner_eq_sum_cmp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj]) (by simp)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  rw [hk, ← Finset.sum_sub_distrib]
  have e2 : ∀ i, ∑ j, cmp B (e, i) * cmp B (e', j) * blockOf M e e' i j -
      ∑ j, cmp B (e, i) * cmp B (e', j) * (k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) i j =
      ∑ j, cmp B (e, i) * cmp B (e', j) *
        (blockOf M e e' - k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) i j := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply]
    ring
  simp only [e2]
  have h := abs_bilin_le (blockOf M e e' - k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ))
    (fun i => cmp B (e, i)) (fun j => cmp B (e', j))
  have n1 : ‖WithLp.toLp 2 (fun i => cmp B (e, i))‖ = ‖B e‖ := norm_coords (B e)
  have n2 : ‖WithLp.toLp 2 (fun i => cmp B (e', i))‖ = ‖B e'‖ := norm_coords (B e')
  rw [n1, n2] at h
  exact h

end YMFlow.M456.Proofs.MovingMoments
