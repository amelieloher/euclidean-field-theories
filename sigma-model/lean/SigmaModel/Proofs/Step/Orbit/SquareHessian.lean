module

public import SigmaModel.Statements.Step.Poly
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Bilinear cancellation in the deterministic orbit (L1859–L1864). -/

public section

namespace SigmaModel.Orbit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup F] [Module ℝ F]

section Square

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

private theorem polarize_zero (B : W →ₗ[ℝ] W →ₗ[ℝ] F)
    (L : V →ₗ[ℝ] W) (hs : ∀ a b, B a b = B b a)
    (h : ∀ a, B (L a) (L a) = 0) (v w : V) : B (L v) (L w) = 0 := by
  have hz := h (v + w)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at hz
  rw [hs (L w) (L v)] at hz
  have ht : (2 : ℝ) • B (L v) (L w) = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

/-- The square average cancels the Hessian evaluated on any pair of linear arrays.
The two axial tests and symmetry under interchange of the tangent vectors are the
only cancellation assumptions. This holds also for the four quarter turns. -/
theorem square_linear_hessian_zero (B : W →ₗ[ℝ] W →ₗ[ℝ] F)
    (L : Fin 2 → V →ₗ[ℝ] W) (sym : Finset (Bool × Bool × Bool))
    (hsym : sym = turnCodes ∨ sym = Finset.univ)
    (hs : ∀ a b, B a b = B b a)
    (hax : ∀ μ v, B (L μ v) (L μ v) = 0)
    (hcross : ∀ a b, B (L 0 a) (L 1 b) = B (L 0 b) (L 1 a))
    (v w a b : V) :
    let S := fun (γ : Bool × Bool × Bool) (c d : V) =>
      L (if γ.1 then 1 else 0) (if γ.2.1 then -c else c) +
        L (if γ.1 then 0 else 1) (if γ.2.2 then -d else d)
    ∑ γ ∈ sym, B (S γ v w) (S γ a b) = 0 := by
  have hdiag : ∀ μ c d, B (L μ c) (L μ d) = 0 :=
    fun μ => polarize_zero B (L μ) hs (hax μ)
  have hreverse : ∀ c d, B (L 1 c) (L 0 d) = B (L 0 c) (L 1 d) :=
    fun c d => (hs _ _).trans (hcross d c)
  dsimp only
  rcases hsym with rfl | rfl
  · simp [turnCodes, map_add, hdiag, hreverse]
    abel
  · simp [Fintype.sum_prod_type, map_add, hdiag, hreverse]
    abel

/-- The mixed linear-quadratic contribution vanishes by pairing each square symmetry
with its negative. -/
theorem square_mixed_zero (B : W →ₗ[ℝ] W →ₗ[ℝ] F)
    (l q : Bool × Bool × Bool → W) (sym : Finset (Bool × Bool × Bool))
    (hsym : sym = turnCodes ∨ sym = Finset.univ)
    (hl : ∀ a b c, l (a, !b, !c) = -l (a, b, c))
    (hq : ∀ a b c, q (a, !b, !c) = q (a, b, c)) :
    ∑ γ ∈ sym, B (l γ) (q γ) = 0 := by
  have h (a b c : Bool) : B (l (a, !b, !c)) (q (a, !b, !c)) =
      -B (l (a, b, c)) (q (a, b, c)) := by
    rw [hl, hq, LinearMap.map_neg₂]
  have h₁ (a : Bool) := h a false false
  have h₂ (a : Bool) := h a false true
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rcases hsym with rfl | rfl
  · simp [turnCodes, h₁, h₂]
  · simp [Fintype.sum_prod_type, h₁, h₂]

end Square

end SigmaModel.Orbit
