module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Defs.S7.Capacity
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.Foundations.S7.CapacityNormalization
public import Phi44.Statements.S7.Coercivity
import Mathlib.Tactic.Linarith

/-!
# Matrix identities for the renewed curvature

The minimum in paper line 1050 and the bilinear identity in line 1183.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

/-- The Schur expression evaluated at its minimising field. -/
public theorem capacity_schur_minimum_of (hSquare : CompletingSquare.Stmt)
    {b N' : ℕ} [NeZero b] [NeZero N']
    {S D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ}
    (hA : (S + (blockAvg b N')ᵀ * blockAvg b N').PosDef)
    (hAD : (S + (blockAvg b N')ᵀ * blockAvg b N' + D).PosDef) (h : TorusField N') :
    let A := S + (blockAvg b N')ᵀ * blockAvg b N'
    let f := columnMatrix b S D *ᵥ h
    let j := A⁻¹ *ᵥ ((blockAvg b N')ᵀ *ᵥ h)
    (∀ u, h ⬝ᵥ (renewedCurvature b S D *ᵥ h) ≤
      u ⬝ᵥ (D *ᵥ u) + (u - j) ⬝ᵥ (A *ᵥ (u - j))) ∧
    h ⬝ᵥ (renewedCurvature b S D *ᵥ h) =
      f ⬝ᵥ (D *ᵥ f) + (f - j) ⬝ᵥ (A *ᵥ (f - j)) := by
  intro A f j
  let T := blockAvg b N'
  let g := Tᵀ *ᵥ h
  have hf : f = (A + D)⁻¹ *ᵥ g := by
    change ((A + D)⁻¹ * Tᵀ) *ᵥ h = _
    rw [Matrix.mulVec_mulVec]
  have hj : j = A⁻¹ *ᵥ g := rfl
  have hform : h ⬝ᵥ (renewedCurvature b S D *ᵥ h) =
      g ⬝ᵥ ((A⁻¹ - (A + D)⁻¹) *ᵥ g) := by
    change h ⬝ᵥ ((T * (A⁻¹ - (A + D)⁻¹) * Tᵀ) *ᵥ h) = _
    simp only [← Matrix.mulVec_mulVec]
    symm
    change (Tᵀ *ᵥ h) ⬝ᵥ ((A⁻¹ - (A + D)⁻¹) *ᵥ (Tᵀ *ᵥ h)) = _
    rw [dotProduct_comm (Tᵀ *ᵥ h), dotProduct_transpose_mulVec T]
  obtain ⟨hmin, heq⟩ := hSquare _ A D g hA hAD
  rw [hform, hf, hj, ← heq]
  exact ⟨hmin, rfl⟩

/-- Positive definiteness from a comparison with the screened Dirichlet form. -/
public theorem capacity_posDef_of_screened (hSob : GaussianReference.inequalities.Stmt)
    {b N : ℕ} [NeZero N] (hb : 1 ≤ b) (hbN : b ≤ N) {c : ℝ} (hc : 0 < c)
    {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : A.IsSymm)
    (hform : FormLE (c • (-laplacian N + ((b : ℝ) ^ 2)⁻¹ • 1)) A) :
    A.PosDef := by
  obtain ⟨C, hC, hSob⟩ := hSob.2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hA) ?_
  intro f hf
  rw [star_trivial]
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  have hx4 : 0 < f x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hx) _
  have hsum : 0 < ∑ x, f x ^ 4 :=
    hx4.trans_le (Finset.single_le_sum (f := fun y => f y ^ 4) (fun y _ => by positivity) (Finset.mem_univ x))
  have hs := (Real.sqrt_pos.mpr hsum).trans_le
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)).trans
      (hSob b hb N hbN x f))
  have hq : 0 < f ⬝ᵥ ((-laplacian N + ((b : ℝ) ^ 2)⁻¹ • 1) *ᵥ f) :=
    pos_of_mul_pos_right hs hC.le
  exact (mul_pos hc hq).trans_le (by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using hform f)

public theorem capacity_compensated_form_lower {N : ℕ} [NeZero N] {γ δ Λ ϱ : ℝ}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ} {w : TorusField N}
    (hD : CurvatureBounds γ δ Λ ϱ D w) (u : TorusField N) :
    γ * (∑ x, w x * u x ^ 2) ≤ u ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ u) := by
  have h := hD.1 u
  have hsum : u ⬝ᵥ (Matrix.diagonal w *ᵥ u) = ∑ x, w x * u x ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hsum] at h
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  exact le_sub_iff_add_le.mpr h

private theorem capacity_one_multiplier {b N : ℕ} [NeZero b] [NeZero N]
    {c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ) :
    IsMultiplier b c₀ ζ (fun _ : TorusSite N => 1) := by
  refine ⟨fun _ => 0, 0, 0, ?_, le_rfl, hζ, ?_⟩
  · intro x y
    simpa only [sub_self, abs_zero, torusDist] using
      div_nonneg (mul_nonneg hc₀ (Real.sqrt_nonneg _)) (Nat.cast_nonneg (α := ℝ) b)
  · intro x
    rw [Real.exp_zero, Real.rpow_zero, one_mul]

/-- At fixed parameters, the multiplier inequality at one gives a positive
definite inverse, and the compensated form gives an attained capacity. -/
public theorem capacity_posDef_attained_of (hSob : GaussianReference.inequalities.Stmt)
    (hNorm : CapacityNormalization.Stmt) {b N' : ℕ} [NeZero b] [NeZero N']
    (hb : 3 ≤ b) (hbOdd : Odd b) (hN' : Even N') {c c₀ ζ γ δ Λ ϱ : ℝ}
    (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ) (hγ : 0 ≤ γ)
    {A D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ} {w : TorusField (b * N')}
    (hA : A.IsSymm) (hD : D.IsSymm) (hw : IsWeight w)
    (hcurv : CurvatureBounds γ δ Λ ϱ D w)
    (hcoercive : ∀ ρ : TorusField (b * N'), IsMultiplier b c₀ ζ ρ →
      ∀ f : TorusField (b * N'),
        c * (f ⬝ᵥ ((-laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ • 1) *ᵥ f)) +
          (1 / 2) * (f ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ f)) ≤
        (fun x => ρ x * f x) ⬝ᵥ ((A + D) *ᵥ fun x => f x / ρ x)) :
    (A + D).PosDef ∧ CapacityAttained b ϱ δ D w := by
  have hcomp (f : TorusField (b * N')) :
      0 ≤ f ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ f) :=
    (mul_nonneg hγ (Finset.sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))).trans
      (capacity_compensated_form_lower hcurv f)
  refine ⟨?_, (hNorm b hb hbOdd N' hN' ϱ δ D w ?_).1⟩
  · apply capacity_posDef_of_screened hSob (by omega)
      (Nat.le_mul_of_pos_right _ (NeZero.pos N')) hc (hA.add hD)
    intro f
    have h := hcoercive (fun _ => 1) (capacity_one_multiplier hc₀ hζ) f
    simp only [one_mul, div_one] at h
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hcomp f))).trans h
  · intro f
    simpa only [zero_mulVec, dotProduct_zero] using hcomp f

end Phi44.Proofs
