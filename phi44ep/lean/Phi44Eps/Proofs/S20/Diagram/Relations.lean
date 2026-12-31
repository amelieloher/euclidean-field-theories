module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Kernels.Calculus

/-!
# The exact relations of `Ψ` (e.lower.exact)

Paper `paper/phi44eps.tex`, lines 9026–9033. The target is `psiRelations`. With `∂_s D_s = α d_s e^{r_s²Δ}` the derivative of `-(A+D_s)⁻¹` is `α d_s e^{r_s²Δ} (A+D_s)⁻²`, and
`d_s/d_t = e^{-α(t-s)}`. The second relation is `(A+D_0)⁻¹ - (A+D_s)⁻¹ = (D_s-D_0)(A+D_0)⁻¹(A+D_s)⁻¹`.
-/

public section

namespace Phi44Eps.Proofs

namespace LowerDiagram

variable {B : LowerBlock}

private theorem d_ne_zero (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (t : ℝ) : B.d t ≠ 0 := by
  have h := ((torusFunctionalCalculus B.N).2.2.2 B.ε ⟨hε, hε1⟩ _ (B.len_pos hr t)).2 0 le_rfl
  exact (h.1.trans_le h.2.1).ne'

private theorem d_eq (hr : 0 < B.r₀) (s t : ℝ) : B.d s = Real.exp (-(B.α * (t - s))) * B.d t := by
  have h (u : ℝ) : B.len u ^ (-alphaExp B.ε) = B.r₀ ^ (-alphaExp B.ε) * Real.exp (alphaExp B.ε * u) := by
    rw [LowerBlock.len, Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [LowerBlock.d, LowerBlock.d, cutMass, cutMass, h, h, LowerBlock.α, mul_div_assoc', mul_left_comm, ← Real.exp_add]
  congr 4
  ring

/-- `∂_s D_s = α d_s e^{r_s²Δ}` (line 8658). -/
private theorem hasDerivAt_symD (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (s : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    HasDerivAt (fun s' => B.symD s' X) (B.α * B.d s * B.symHeat s X) s := by
  have hl := B.len_pos hr s
  have h1 := (((torusFunctionalCalculus B.N).2.2.2 B.ε ⟨hε, hε1⟩ _ hl).2 X hX).2.2
  have h2 : HasDerivAt B.len (-B.len s) s := by
    have h := ((hasDerivAt_neg s).exp).const_mul B.r₀
    exact h.congr_deriv (by rw [LowerBlock.len]; ring)
  refine (h1.comp s h2).congr_deriv ?_
  rw [LowerBlock.d, LowerBlock.symHeat, LowerBlock.α]
  field_simp

private theorem denominator_pos (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (s : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 < B.symA X + B.symD s X :=
  add_pos_of_nonneg_of_pos (Real.rpow_nonneg hX _) (((torusFunctionalCalculus B.N).2.2.2 B.ε ⟨hε, hε1⟩ _ (B.len_pos hr s)).2 X hX).1

end LowerDiagram

open LowerDiagram

theorem psiRelations : Phi44Eps.PsiRelations.Stmt := by
  intro B hε hε1 hr s t X hX
  have hs := denominator_pos hε hε1 hr s hX
  have h0 := denominator_pos hε hε1 hr 0 hX
  have hd := d_ne_zero hε hε1 hr t
  constructor
  · have h1 : HasDerivAt (fun s' => B.symG s' X) (-(B.α * B.d s * B.symHeat s X) / (B.symA X + B.symD s X) ^ 2) s :=
      ((hasDerivAt_symD hε hε1 hr s hX).const_add (B.symA X)).inv hs.ne'
    refine ((h1.const_sub (B.symG 0 X)).const_mul ((B.d t)⁻¹ * B.symF t X * (B.symA X + B.symD t X))).congr_deriv ?_
    rw [LowerBlock.symKer, LowerBlock.symU, d_eq hr s t, LowerBlock.symG]
    field_simp
  · rw [LowerBlock.symCov, LowerBlock.symPsi, LowerBlock.symG, LowerBlock.symG]
    field_simp
    ring

end Phi44Eps.Proofs
