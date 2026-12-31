module

public import Phi44Eps.Proofs.S17.Upper.LongAlgebra
public import Phi44Eps.Proofs.S17.Upper.Weighted
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Combining the four long-length contributions in a cell

The long-length derivative is the sum of the three static terms of
line 7449 and the derivative of the fast part minus noise. The weighted
square of the sum is bounded by four times the sum of the four squares.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

/-- The weighted triangle estimate for the long-length decomposition. -/
theorem long_cell_bound (ha : M.IsAdmissible) (J : JunctionConstants) (T : ℝ) {κ s : ℝ}
    (hκ : 0 < κ) (hℓ : 0 < M.length (.ofReal T) κ) (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ)
    (h u : M.Fld) (x₀ : TorusSite M.N) :
    let R := M.farLength J T κ
    let r := M.midLength J T κ
    let b := M.smooth r *ᵥ M.cellWave J T κ u
    let a := M.smooth R *ᵥ u
    let v := a + M.window s (.ofReal R) *ᵥ b
    let G := M.cov (.ofReal s)
    let GR := M.cov (.ofReal R)
    let Q := M.smooth r * M.smooth r
    let X := G * (1 + M.window s (.ofReal R) * GR) - GR
    let F := M.fastMinusNoise T R h κ s b
    Differentiable ℝ F →
    ∀ A₁ A₂ A₃ B : ℝ≥0∞,
      M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ ((G - M.covAt (.ofReal s) q) *ᵥ v)) ≤ A₁ →
      M.weightedSq R h x₀ s (fun _ => M.smooth s *ᵥ ((Q * X) *ᵥ a)) ≤ A₂ →
      M.weightedSq R h x₀ s (fun _ => M.smooth s *ᵥ (((1 - Q) * G) *ᵥ a)) ≤ A₃ →
      M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ spinGradient F q) ≤ B →
      M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) ≤
        4 * (A₂ + A₃ + (ENNReal.ofReal ((M.length (.ofReal T) κ ^ (-M.α)) ^ 2) * B + A₁)) := by
  dsimp only
  intro hf A₁ A₂ A₃ B hA₁ hA₂ hA₃ hB
  let R := M.farLength J T κ
  let r := M.midLength J T κ
  let a := M.smooth R *ᵥ u
  let b := M.smooth r *ᵥ M.cellWave J T κ u
  let D := M.window s (.ofReal R)
  let G := M.cov (.ofReal s)
  let GR := M.cov (.ofReal R)
  let Q := M.smooth r * M.smooth r
  let X := G * (1 + D * GR) - GR
  let v := a + D *ᵥ b
  let F := M.fastMinusNoise T R h κ s b
  let c := M.length (.ofReal T) κ ^ (-M.α)
  let f₁ : M.Fld → M.Fld := fun q => M.smooth s *ᵥ ((G - M.covAt (.ofReal s) q) *ᵥ v)
  let f₂ : M.Fld := M.smooth s *ᵥ ((Q * X) *ᵥ a)
  let f₃ : M.Fld := M.smooth s *ᵥ (((1 - Q) * G) *ᵥ a)
  let f₄ : M.Fld → M.Fld := fun q => M.smooth s *ᵥ spinGradient F q
  have eb : b = Q *ᵥ (GR *ᵥ a) := by
    change M.smooth r *ᵥ (M.smooth r *ᵥ (GR *ᵥ a)) = _
    rw [Matrix.mulVec_mulVec]
  have he (q : M.Fld) : M.covAt (.ofReal s) q *ᵥ v - b =
      -((G - M.covAt (.ofReal s) q) *ᵥ v) + (Q * X) *ᵥ a + ((1 - Q) * G) *ᵥ a := by
    rw [show v = a + D *ᵥ b from rfl, eb]
    exact static_decomposition M s R r u q
  have e : (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) =
      fun q => (f₂ + f₃) + ((-c) • f₄ q + (-1 : ℝ) • f₁ q) := by
    funext q
    rw [long_cellDerivative ha J T hκ hℓ hs hsR h u q hf]
    change M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ v - b - c • spinGradient F q) = _
    rw [he, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
    change -f₁ q + f₂ + f₃ - c • f₄ q = _
    rw [neg_smul, neg_smul, one_smul]
    abel
  have hm4 : Measurable f₄ := by
    apply Measurable.of_eval
    intro x
    simp only [f₄, Matrix.mulVec, dotProduct, spinGradient]
    exact Finset.measurable_sum _ fun z _ => (measurable_fderiv_apply_const ℝ F (Pi.single z 1)).const_mul (M.smooth s x z)
  have hs0 := (ha.s₀_pos.trans hs).le
  have h23 : M.weightedSq R h x₀ s (fun _ => f₂ + f₃) ≤ 2 * (A₂ + A₃) :=
    (weighted_add hs0 h x₀ (measurable_const (a := f₂))).trans (mul_le_mul' le_rfl (add_le_add hA₂ hA₃))
  have h41 : M.weightedSq R h x₀ s (fun q => (-c) • f₄ q + (-1 : ℝ) • f₁ q) ≤
      2 * (ENNReal.ofReal (c ^ 2) * B + A₁) := by
    refine (weighted_add hs0 h x₀ (hm4.const_smul (-c))).trans ?_
    rw [weighted_smul]
    have e4 : (-c • f₄) = fun q => (-c) • f₄ q := by funext q; simp only [Pi.smul_apply]
    rw [e4, weighted_smul, neg_sq]
    norm_num
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hB) hA₁)
  rw [e]
  refine (weighted_add hs0 h x₀ (measurable_const (a := f₂ + f₃))).trans ?_
  exact (mul_le_mul' le_rfl (add_le_add h23 h41)).trans_eq (by ring)

end Phi44Eps.Proofs.Upper
