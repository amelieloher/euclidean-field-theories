module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! Diagonal coordinate estimates for `JoinContLinearRounding`, P2:L4146–4152. -/

public section

namespace SigmaModel.JoinContLinearRounding

/-- A map taking paired basis vectors to their scalar multiples has a diagonal matrix. -/
theorem toMatrix_eq_diagonal_of_apply_basis {𝕜 E F ι : Type*} [CommSemiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) (c : Module.Basis ι 𝕜 F)
    (T : E →ₗ[𝕜] F) (s : ι → 𝕜) (h : ∀ i, T (b i) = s i • c i) :
    LinearMap.toMatrix b c T = Matrix.diagonal s := by
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, c.repr_self]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The squared norm of a diagonal map is a weighted sum of squared input coordinates. -/
theorem norm_sq_of_apply_orthonormalBasis [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis ι 𝕜 F)
    (T : E →ₗ[𝕜] F) (s : ι → 𝕜) (h : ∀ i, T (b i) = s i • c i) (x : E) :
    ‖T x‖ ^ 2 = ∑ i, ‖s i‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
  classical
  have hm := toMatrix_eq_diagonal_of_apply_basis b.toBasis c.toBasis T s h
  have hc (i : ι) : c.repr (T x) i = s i * b.repr x i := by
    have he := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis c.toBasis T x) i
    rw [hm, Matrix.mulVec_diagonal, b.coe_toBasis_repr_apply, c.coe_toBasis_repr_apply] at he
    exact he.symm
  rw [← c.repr.norm_map (T x), EuclideanSpace.norm_sq_eq]
  simp only [hc, norm_mul, mul_pow]

private theorem re_trace_adjoint_comp_eq_sum [Fintype ι]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) (T : E →ₗ[𝕜] F) :
    RCLike.re (LinearMap.trace 𝕜 E (LinearMap.adjoint T ∘ₗ T)) = ∑ i, ‖T (b i)‖ ^ 2 := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [map_sum, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

/-- The sum of squared images of an orthonormal basis is independent of that basis. -/
theorem sum_norm_sq_eq_of_orthonormalBases [Fintype ι] [Fintype κ]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis κ 𝕜 E) (T : E →ₗ[𝕜] F) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖T (c i)‖ ^ 2 :=
  (re_trace_adjoint_comp_eq_sum b T).symm.trans (re_trace_adjoint_comp_eq_sum c T)

end SigmaModel.JoinContLinearRounding
