module

public import Phi44.Statements.S7b.MixtureCoercivity
import Phi44.Proofs.S7b.Shift.Coercive
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Regularity and admissible inputs to the column and mode estimates at
one step of the transported form. -/

public section

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Every step-admissible energy is itself a one-component mixture. -/
theorem shift_mixture_self {K : AdmConstants} {m : ℕ} {ε ε₀ : ℝ}
    {H : TorusField (b * n) → ℝ} (hε : ε ≤ ε₀)
    (hH : IsStepAdmissible K b m (b * n) ε H) :
    IsMixture K b m (b * n) ε₀ H := by
  refine ⟨0, subset_convexHull ℝ _ ?_⟩
  have h := IsMixtureComponent.shifted H ε 0 0 hε hH
  simpa only [add_zero, zero_dotProduct, sub_zero, Set.mem_ofPred_eq] using h

/-- A mixture remains a mixture at any larger common bound on its sizes. -/
theorem shift_mixture_mono {K : AdmConstants} {m : ℕ} {ε ε₀ : ℝ}
    {V : TorusField (b * n) → ℝ} (hε : ε ≤ ε₀)
    (hV : IsMixture K b m (b * n) ε V) : IsMixture K b m (b * n) ε₀ V := by
  obtain ⟨a, ha⟩ := hV
  refine ⟨a, convexHull_mono ?_ ha⟩
  intro F hF
  change IsMixtureComponent K b m (b * n) ε F at hF
  change IsMixtureComponent K b m (b * n) ε₀ F
  cases hF with
  | shifted H η z f hη hH => exact IsMixtureComponent.shifted H η z f (hη.trans hε) hH
  | quadratic H η z hη hH => exact IsMixtureComponent.quadratic H η z (hη.trans hε) hH
  | reference ν t hν ht => exact IsMixtureComponent.reference ν t hν ht

/-- The multiplier-one instance of mixture coercivity. -/
theorem shift_mixture_hessianGE {c a ζ : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hζ : 0 ≤ ζ)
    {V : TorusField (b * n) → ℝ} (hV : HasBoundedHigherDerivs V)
    (h : ∀ ρ : TorusField (b * n), IsMultiplier b a ζ ρ → ∀ φ f : TorusField (b * n),
        c * (f ⬝ᵥ ((-laplacian (b * n) +
          ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)) *ᵥ f)) ≤
        (fun x => ρ x * f x) ⬝ᵥ ((hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ fun x => f x / ρ x))
    (p : TorusField n) :
    HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b V p) := by
  have hone : IsMultiplier b a ζ (fun _ : TorusSite (b * n) => 1) := by
    refine ⟨fun _ => 0, 0, 0, ?_, le_rfl, hζ, ?_⟩
    · intro x y
      simpa only [sub_self, abs_zero, torusDist] using
        div_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (Nat.cast_nonneg (α := ℝ) b)
    · intro x
      rw [Real.exp_zero, Real.rpow_zero, one_mul]
  exact shift_conditional_hessianGE (hV.contDiff.of_le (by simp)) hc p (fun φ f => by
    simpa only [one_mul, div_one] using h _ hone φ f)

variable {N : ℕ} [NeZero N]

/-- The Hessian is symmetric at each field. -/
theorem shift_hessian_symm {H : TorusField N → ℝ} (h : ContDiff ℝ ∞ H)
    (φ : TorusField N) : (hessian H φ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (h.contDiffAt.isSymmSndFDerivAt (by norm_num)) _ _

/-- Translation invariance of the energy gives a convolution Hessian at zero. -/
theorem shift_hessian_convolution {H : TorusField N → ℝ}
    (h : IsRegularEnergy H) : IsConvolution (hessian H 0) := by
  classical
  intro a x y
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
  have he : H ∘ L = H := funext (h.2.2.1.1 a)
  have hb (u : TorusSite N) : L (Pi.single (u + a) 1) = Pi.single u 1 := by
    ext i
    change (Pi.single (u + a) 1 : TorusField N) (i + a) = (Pi.single u 1 : TorusField N) i
    simp [Pi.single_apply]
  have hd := L.iteratedFDeriv_comp_right h.1 (x := (0 : TorusField N))
    (i := 2) (by norm_num)
  rw [he, map_zero] at hd
  change iteratedFDeriv ℝ 2 H 0 (fun i => Pi.single (![x + a, y + a] i) 1) =
    iteratedFDeriv ℝ 2 H 0 (fun i => Pi.single (![x, y] i) 1)
  rw [hd]
  change iteratedFDeriv ℝ 2 H 0 (fun i => L (Pi.single (![x + a, y + a] i) 1)) = _
  congr 1
  funext i
  fin_cases i
  · exact hb x
  · exact hb y

end Phi44.Proofs
