module

public import YMFlow.M1.Proofs.Lowest.Log
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The gauge-transformed link in the exponential chart (helper)

For `u, v ∈ 𝔰𝔲(N)` (the values of `φ` at the two ends of a link) the map
`(b, τ) ↦ log(exp(τu) exp(b) exp(-τv))` is `C^∞` near `(0, 0)`, equals `b` at `τ = 0`, has `τ`-derivative
`u - v` at `(0, 0)`, and `exp` of it is the product. It is `π ∘ Λ ∘ (product)` where `Λ` is the local
inverse of `exp` (`Log.lean`) and `π` a continuous linear left inverse of `Lie.mat`.
-/

public section

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Lowest

variable {N : ℕ}

/-- The inclusion `𝔰𝔲(N) → Mat` as a continuous linear map. -/
@[expose] noncomputable def matL (N : ℕ) : Lie N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem matL_apply (X : Lie N) : matL N X = X.mat := rfl

theorem exists_proj (N : ℕ) : ∃ π : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Lie N,
    ∀ Y : Lie N, π Y.mat = Y := by
  have hinj : Function.Injective (matL N).toLinearMap := by
    intro X Y h
    exact Subtype.ext h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (matL N).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨LinearMap.toContinuousLinearMap g, fun Y => ?_⟩
  exact congrArg (fun L => L Y) hg

theorem fderiv_log_one {Λ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 1)
    (h2 : ∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), Λ (exp Y) = Y) (y : Matrix (Fin N) (Fin N) ℂ) :
    fderiv ℝ Λ 1 y = y := by
  have h1 : HasFDerivAt Λ (fderiv ℝ Λ 1) (exp (0 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [NormedSpace.exp_zero]
    exact (hΛ.differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.comp 0 (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ))
  have h4 : HasFDerivAt (Λ ∘ exp) (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ)) 0 :=
    (hasFDerivAt_id (0 : Matrix (Fin N) (Fin N) ℂ)).congr_of_eventuallyEq h2
  have := congrArg (fun L => L y) (h3.unique h4)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, one_apply_eq_self] at this
  exact this

theorem contDiff_exp_mat : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

/-- The product `exp(τu) exp(b) exp(-τv)` in `SU(N)`, as a matrix, is smooth in `(b, τ)`. -/
theorem contDiff_prod (u v : Lie N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : Lie N × ℝ => ((expSU (p.2 • u) * expSU p.1 * expSU (-(p.2 • v)) : SU N) :
      Matrix (Fin N) (Fin N) ℂ)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Lie N × ℝ =>
      exp (p.2 • u.mat)) :=
    contDiff_exp_mat.comp (contDiff_snd.smul contDiff_const)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Lie N × ℝ => exp p.1.mat) :=
    contDiff_exp_mat.comp ((matL N).contDiff.comp contDiff_fst)
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Lie N × ℝ =>
      exp (-(p.2 • v.mat))) :=
    contDiff_exp_mat.comp ((contDiff_snd.smul contDiff_const).neg)
  exact (h1.mul h2).mul h3

/-- The product at `(0, τ)`: `exp(τu) exp(-τv)`. -/
theorem hasDerivAt_prod (u v : Lie N) :
    HasDerivAt (fun τ : ℝ => ((expSU (((0 : Lie N), τ).2 • u) * expSU ((0 : Lie N), τ).1 *
      expSU (-(((0 : Lie N), τ).2 • v)) : SU N) : Matrix (Fin N) (Fin N) ℂ))
      (u.mat - v.mat) 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) u.mat (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-v.mat) (0 : ℝ)
  have h3 := h1.mul h2
  have e : (fun τ : ℝ => ((expSU (((0 : Lie N), τ).2 • u) * expSU ((0 : Lie N), τ).1 *
      expSU (-(((0 : Lie N), τ).2 • v)) : SU N) : Matrix (Fin N) (Fin N) ℂ)) =
      fun τ : ℝ => exp (τ • u.mat) * exp (τ • (-v.mat)) := by
    funext τ
    have : ((expSU (0 : Lie N) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      show exp ((0 : Lie N).mat) = 1
      exact NormedSpace.exp_zero
    show exp (τ • u.mat) * ((expSU (0 : Lie N) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      exp (-(τ • v.mat)) = _
    rw [this, mul_one, smul_neg]
  rw [e]
  refine (HasDerivAt.congr_deriv h3 ?_)
  simp [sub_eq_add_neg]

theorem exists_link_chart (N : ℕ) : ∃ G : Lie N → Lie N → Lie N × ℝ → Lie N,
    (∀ u v, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G u v) (0, 0)) ∧
    (∀ u v, ∀ᶠ p in 𝓝 ((0 : Lie N), (0 : ℝ)),
      expSU (G u v p) = expSU (p.2 • u) * expSU p.1 * expSU (-(p.2 • v))) ∧
    (∀ u v, ∀ᶠ b in 𝓝 (0 : Lie N), G u v (b, 0) = b) ∧
    (∀ u v, HasDerivAt (fun τ : ℝ => G u v (0, τ)) (u - v) 0) := by
  obtain ⟨Λ, hΛ, hL2, hL3, hL4⟩ := exists_log N
  obtain ⟨π, hπ⟩ := exists_proj N
  have hP0 : ∀ u v : Lie N, (fun p : Lie N × ℝ => ((expSU (p.2 • u) * expSU p.1 *
      expSU (-(p.2 • v)) : SU N) : Matrix (Fin N) (Fin N) ℂ)) ((0 : Lie N), (0 : ℝ)) = 1 := by
    intro u v
    have h0 : ((expSU (0 : Lie N) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      show exp ((0 : Lie N).mat) = 1
      exact NormedSpace.exp_zero
    simp [h0]
  refine ⟨fun u v p => π (Λ ((expSU (p.2 • u) * expSU p.1 * expSU (-(p.2 • v)) : SU N) :
      Matrix (Fin N) (Fin N) ℂ)), ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro u v
    have hPm := contDiff_prod u v
    have hΛ' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ ((fun p : Lie N × ℝ =>
        ((expSU (p.2 • u) * expSU p.1 * expSU (-(p.2 • v)) : SU N) :
        Matrix (Fin N) (Fin N) ℂ)) ((0 : Lie N), (0 : ℝ))) := by
      rw [hP0 u v]
      exact hΛ
    have h1 := ContDiffAt.comp ((0 : Lie N), (0 : ℝ)) hΛ' hPm.contDiffAt
    exact ContDiffAt.comp ((0 : Lie N), (0 : ℝ)) π.contDiff.contDiffAt h1
  · -- the exponential of the log is the product
    intro u v
    have hT : Tendsto (fun p : Lie N × ℝ => ((expSU (p.2 • u) * expSU p.1 * expSU (-(p.2 • v)) :
        SU N) : Matrix (Fin N) (Fin N) ℂ)) (𝓝 ((0 : Lie N), (0 : ℝ))) (𝓝 1) := by
      have := (contDiff_prod u v).continuous.tendsto ((0 : Lie N), (0 : ℝ))
      have e := hP0 u v
      beta_reduce at e
      rwa [e] at this
    filter_upwards [hT.eventually hL3, hT.eventually hL4] with p h1 h2
    set W : SU N := expSU (p.2 • u) * expSU p.1 * expSU (-(p.2 • v)) with hW
    have hmem := h2 W rfl
    have hπ' : π (Λ (W : Matrix (Fin N) (Fin N) ℂ)) = ⟨Λ (W : Matrix (Fin N) (Fin N) ℂ), hmem⟩ :=
      hπ ⟨Λ (W : Matrix (Fin N) (Fin N) ℂ), hmem⟩
    show expSU (π (Λ (W : Matrix (Fin N) (Fin N) ℂ))) = W
    rw [hπ']
    exact Subtype.ext h1
  · -- the value at `τ = 0`
    intro u v
    have hT : Tendsto (fun b : Lie N => matL N b) (𝓝 0) (𝓝 0) := by
      simpa using (matL N).continuous.tendsto 0
    filter_upwards [hT.eventually hL2] with b hb
    show π (Λ ((expSU ((0 : ℝ) • u) * expSU b * expSU (-((0 : ℝ) • v)) : SU N) :
      Matrix (Fin N) (Fin N) ℂ)) = b
    have : ((expSU ((0 : ℝ) • u) * expSU b * expSU (-((0 : ℝ) • v)) : SU N) :
        Matrix (Fin N) (Fin N) ℂ) = exp b.mat := by
      have h0 : ((expSU (0 : Lie N) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
        show exp ((0 : Lie N).mat) = 1
        exact NormedSpace.exp_zero
      simp [h0]
      rfl
    rw [this]
    exact (congrArg π hb).trans (hπ b)
  · -- the derivative in `τ`
    intro u v
    have h1 := hasDerivAt_prod u v
    have hΛ0 : HasFDerivAt Λ (fderiv ℝ Λ 1) 1 :=
      (hΛ.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => Λ (((expSU (((0 : Lie N), τ).2 • u) *
        expSU ((0 : Lie N), τ).1 * expSU (-(((0 : Lie N), τ).2 • v)) : SU N) :
        Matrix (Fin N) (Fin N) ℂ))) (u.mat - v.mat) 0 := by
      have h0 : (fun τ : ℝ => ((expSU (((0 : Lie N), τ).2 • u) * expSU ((0 : Lie N), τ).1 *
          expSU (-(((0 : Lie N), τ).2 • v)) : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 = 1 := by
        simpa using hP0 u v
      have hΛ1 : HasFDerivAt Λ (fderiv ℝ Λ 1)
          ((fun τ : ℝ => ((expSU (((0 : Lie N), τ).2 • u) * expSU ((0 : Lie N), τ).1 *
          expSU (-(((0 : Lie N), τ).2 • v)) : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0) := by
        rw [h0]; exact hΛ0
      have := hΛ1.comp_hasDerivAt (0 : ℝ) h1
      exact this.congr_deriv (fderiv_log_one hΛ hL2 _)
    have h3 := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have h4 : π (u.mat - v.mat) = u - v := hπ (u - v)
    exact h3.congr_deriv h4

end YMFlow.M1.Lowest
