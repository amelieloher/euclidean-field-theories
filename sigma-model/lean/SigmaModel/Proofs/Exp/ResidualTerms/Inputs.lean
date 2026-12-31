module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry

/-!
# Numerical inputs used by the residual coefficient bound (L1598–L1628)

The restricted domains supply absolute scalar row and column bounds, the ordinary
chord row bound, and invertibility. The centre estimate supplies the mean jet.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

/-- The unweighted consequences of the restricted window and rotation estimates. -/
structure Inputs (m : ℕ) (K : ℝ) : Prop where
  grid : X.g.IsLawful
  range : ∀ x y, X.prec x y ≠ 0 → X.T.dist x y ≤ X.range
  precision : ∀ s : StepState n G G', ∀ P, (∀ i, ∑ j : X.freeIn s P, |X.walkA s P i j| ≤ K) ∧
    (∀ j, ∑ i : X.freeIn s P, |X.walkA s P i j| ≤ K)
  windows : ∀ s : StepState n G G', ∀ P v, 0 ≤ v →
    let C := windowCov X.prec X.T.dist (X.free s.B s.m) X.range v
    let U := windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v
    let e := K * Real.exp (-(X.M : ℝ) / K)
    (∀ i : X.freeIn s P, ∑ j : X.freeIn s P, |C i j| ≤ K / (1 + v)) ∧
    (∀ j : X.freeIn s P, ∑ i : X.freeIn s P, |C i j| ≤ K / (1 + v)) ∧
    (∀ i : X.freeIn s P, ∑ j : X.freeIn s P, |U i j| ≤ e / (1 + v)) ∧
    (∀ j : X.freeIn s P, ∑ i : X.freeIn s P, |U i j| ≤ e / (1 + v))
  unit : ∀ s : StepState n G G', ∀ P, IsUnit (1 + Matrix.of (fun i j : X.freeIn s P =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 i j))
  chords : ∀ (s : StepState n G G') (P : Finset G'),
    wide X.g X.T' X.M 1 P ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 P) →
      ∀ i : X.freeIn s P, ∑ j : X.freeIn s P,
        |X.walkA s P i j| * ‖(X.walkT s P i : Amb n) - X.walkT s P j‖ ≤
          K * X.big ^ m * X.u
  mean : ∀ (s : StepState n G G') (o : G'), wide X.g X.T' X.M 1 {o} ⊆ s.B →
    X.IsGood s (wide X.g X.T' X.M 1 {o}) → ∀ x ∈ X.free s.B s.m,
      X.T.blockOf X.g X.T' x = o →
        JetAt 8 X.u' (fun V => X.mu {s with V := V} x) s.V (K * X.big ^ m * X.u)

theorem wide_mono {g : StepGrid} {T : Periods G'} {M : ℕ} {s t : ℝ}
    (hst : s ≤ t) {P Q : Finset G'} (hPQ : P ⊆ Q) : wide g T M s P ⊆ wide g T M t Q := by
  intro x hx
  obtain ⟨Y, hY, him⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp him
  refine Finset.mem_biUnion.mpr ⟨Y, hPQ hY, Finset.mem_image.mpr ⟨z, ?_, he⟩⟩
  apply (mem_planeBall_iff _ _ _).mpr
  refine ((mem_planeBall_iff _ _ _).mp hz).trans ?_
  have h := mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg (α := ℝ) M)
  linarith [div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) g.side)]

theorem good_mono {s : StepState n G G'} {P Q : Finset G'} (hPQ : P ⊆ Q)
    (hg : X.IsGood s Q) : X.IsGood s P := by
  intro f hf hmark
  apply hg f _ hmark
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hf ⊢
  exact ⟨hPQ hf.1, hPQ hf.2⟩

end SigmaModel.ResidualWalks
