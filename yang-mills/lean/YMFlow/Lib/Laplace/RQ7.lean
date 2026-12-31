module

public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A first derivative invariant under the constant adjoint action vanishes

If `φ` is differentiable at `0` and invariant near `0` under `B ↦ Ad_g B` (the same `g` at every link), then
`D φ(0)[Y at f] = 0`: the functional `Y ↦ Dφ(0)[Y at f]` is invariant under conjugation, hence `0` (M1
Statement 2.10 (4), proved in the library as `YMFlow.Lib.Misc.commutant`).

Taken from `YMFlow.M3.Proofs.Reproduction.AdZero`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.Lib.Laplace

variable {N : ℕ}

/-- The constant adjoint action `B ↦ (f ↦ Ad_g B_f)` on fields, as a linear map. -/
def adFieldL {ι : Type} (g : SU N) : (ι → Lie N) →ₗ[ℝ] (ι → Lie N) where
  toFun B f := adSU g (B f)
  map_add' _ _ := funext fun _ => YMFlow.Lib.SUChart.adSU_add g _ _
  map_smul' r _ := funext fun _ => YMFlow.Lib.SUChart.adSU_smul g r _

theorem adFieldL_single {ι : Type} [DecidableEq ι] (g : SU N) (f : ι) (Y : Lie N) :
    adFieldL g (Pi.single f Y) = Pi.single f (adSU g Y) := by
  funext f'
  by_cases h : f' = f
  · subst h; simp [adFieldL]
  · simp [adFieldL, h, YMFlow.Lib.SUChart.adSU_zero]

/-- The derivative at `0` of a function invariant near `0` under the constant adjoint action. -/
theorem fderiv_adField {ι : Type} [Fintype ι] {φ : (ι → Lie N) → ℝ} (hφ : DifferentiableAt ℝ φ 0)
    (g : SU N) (hinv : ∀ᶠ B in 𝓝 0, φ (adFieldL g B) = φ B) (v : ι → Lie N) :
    fderiv ℝ φ 0 (adFieldL g v) = fderiv ℝ φ 0 v := by
  set T : (ι → Lie N) →L[ℝ] (ι → Lie N) := LinearMap.toContinuousLinearMap (adFieldL g) with hT
  have hT0 : T 0 = 0 := map_zero T
  have h1 : fderiv ℝ (φ ∘ T) 0 = fderiv ℝ φ 0 := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hinv] with B hB using hB
  have h2 : fderiv ℝ (φ ∘ T) 0 = (fderiv ℝ φ 0).comp T := by
    rw [fderiv_comp (0 : ι → Lie N) (by rw [hT0]; exact hφ) T.differentiableAt, hT0, T.fderiv]
  have h3 := congrArg (fun L : (ι → Lie N) →L[ℝ] ℝ => L v) (h2.symm.trans h1)
  simpa [T] using h3

/-- **The first derivative at the flat field vanishes** for a function invariant under the constant adjoint
action near `0`. -/
theorem dirDeriv_one_eq_zero {L : ℕ+} {φ : Field (Torus L) (Lie N) → ℝ} (hφ : DifferentiableAt ℝ φ 0)
    (hinv : ∀ g : SU N, ∀ᶠ B in 𝓝 0, φ (adFieldL g B) = φ B) (f : Link (Torus L)) (Y : Lie N) :
    dirDeriv φ 0 ![f] ![Y] = 0 := by
  have ef : (![f] : Fin 1 → Link (Torus L)) = fun _ => f := by funext i; fin_cases i; rfl
  have eY : (![Y] : Fin 1 → Lie N) = fun _ => Y := by funext i; fin_cases i; rfl
  have hline : HasDerivAt (fun t : ℝ => φ (0 + t • atLink f Y)) (fderiv ℝ φ 0 (atLink f Y)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (0 : Field (Torus L) (Lie N)) + t • atLink f Y) (atLink f Y) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (atLink f Y)
    have hφ' : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : Field (Torus L) (Lie N)) + (0 : ℝ) • atLink f Y) := by
      simpa using hφ.hasFDerivAt
    exact hφ'.comp_hasDerivAt (0 : ℝ) hl
  rw [ef, eY, dirDeriv_one φ 0 f Y hline]
  set ℓ : Lie N →ₗ[ℝ] ℝ := (fderiv ℝ φ 0).toLinearMap.comp (LinearMap.single ℝ (fun _ => Lie N) f)
    with hℓ
  have hinvℓ : ∀ (V : SU N) (X : Lie N), ℓ (adSU V X) = ℓ X := by
    intro V X
    simp only [hℓ, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearMap.coe_single]
    rw [← adFieldL_single, fderiv_adField hφ V (hinv V)]
  have h0 := (YMFlow.Lib.Misc.commutant N).2.2.2 ℓ hinvℓ
  have := congrArg (fun m : Lie N →ₗ[ℝ] ℝ => m Y) h0
  simpa [hℓ, atLink] using this

end YMFlow.Lib.Laplace
