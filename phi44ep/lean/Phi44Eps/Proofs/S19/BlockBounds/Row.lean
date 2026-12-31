module

public import Phi44Eps.Statements.S19.KernelStatements
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S19.BlockBounds.Static
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The matrices `𝒬` and `𝒬 - 𝒬₂`

Paper `paper/phi44eps.tex`, lines 8206–8222 (e.upper.row). The rows are bounded by part (ii) of Definition 15.2, with `d_r r^α ≤ C` and `g_r ≤ Cε`; the bounds of the matrices follow with
`BlockWeights.sum_mulVec_sq_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace BlockRow

private theorem Q_symm (B : UpperBlock) (k : B.Fld) (x y : TorusSite B.N) : B.Q k x y = B.Q k y x := by
  have h (k : B.Fld) : B.G k x y = B.G k y x := covariance_comm _ _
  simp only [UpperBlock.Q, Matrix.smul_apply, Matrix.sub_apply, h]

private theorem V₂_symm (B : UpperBlock) (x y z w : TorusSite B.N) : B.V₂ ![x, y, z, w] = B.V₂ ![y, x, z, w] := by
  have e : (![y, x, z, w] : Fin 4 → TorusSite B.N) = ![x, y, z, w] ∘ Equiv.swap (0 : Fin 4) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (FlowEquations.signedCumulant_comp_equiv (B.law 0) (Equiv.swap (0 : Fin 4) 1) ![x, y, z, w]).symm

private theorem Q₂_symm (B : UpperBlock) (k : B.Fld) (x y : TorusSite B.N) : B.Q₂ k x y = B.Q₂ k y x := by
  simp only [UpperBlock.Q₂, V₂_symm B x y]

private theorem abs_Q (B : UpperBlock) (hd : 0 < B.d) (k : B.Fld) (x y : TorusSite B.N) : |B.Q k x y| = B.d * |B.G 0 x y - B.G k x y| := by
  rw [UpperBlock.Q, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hd]

private theorem abs_Q_sub (B : UpperBlock) (hd : 0 < B.d) (k : B.Fld) (x y : TorusSite B.N) :
    |(B.Q k - B.Q₂ k) x y| = B.d * |B.G 0 x y - B.G k x y - 1 / 2 * ∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * k w| := by
  have e : (B.Q k - B.Q₂ k) x y = B.d * (B.G 0 x y - B.G k x y - 1 / 2 * ∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * k w) := by
    change B.d * (B.G 0 x y - B.G k x y) - B.d / 2 * ∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * k w = _
    ring
  rw [e, abs_mul, abs_of_pos hd]

/-- A row bound of Definition 15.2(ii) in units of `d_r`. -/
private theorem row_le {ι : Type} [Fintype ι] {d t w A : ℝ} (hd : 0 < d) (hw : 0 ≤ w) {θ M M' : ι → ℝ} (hM : ∀ y, |M y| = d * |M' y|) (h : ∑ y, θ y * |M' y| ≤ t * w) (hA : d * t ≤ A) :
    ∑ y, θ y * |M y| ≤ A * w := by
  calc ∑ y, θ y * |M y| = d * ∑ y, θ y * |M' y| := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by rw [hM]; ring
    _ ≤ d * (t * w) := mul_le_mul_of_nonneg_left h hd.le
    _ ≤ A * w := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hA hw

end BlockRow

open BlockRow

/-- **The matrices `𝒬` and `𝒬 - 𝒬₂`** (`Phi44Eps.BlockBounds.partRow.Stmt`). -/
theorem blockBoundsRow : Phi44Eps.BlockBounds.partRow.Stmt := by
  refine BlockLate.forUpperConstants_of_late fun T C c hC _ => ?_
  have hT := T.Ck_pos
  set A₁ := T.Ck 8 * (3 + C) * C with hA₁
  set A₂ := T.Ck 16 * (3 + C) ^ 2 * C with hA₂
  have hA₁0 : 0 < A₁ := mul_pos (mul_pos (hT 8) (by positivity)) hC
  have hA₂0 : 0 < A₂ := mul_pos (mul_pos (hT 16) (by positivity)) hC
  refine ⟨A₁ ^ 2 + A₂ ^ 2, by positivity, fun Rstar ε hRs h0 hε H B hBε hB k => ?_⟩
  subst hBε
  obtain ⟨hr1, hG⟩ := BlockLate.of_setting hB hRs h0 hε
  have hF := H B.g B.lam B.N B.r hB.late hG
  have hr := hB.pos
  have hd : 0 < B.d := hF.mass_pos
  have hgr := BlockStatic.coupling_le hC h0 (by linarith) hF.coupling_le
  have hg0 := hF.coupling_pos
  have hdp : B.d * B.r ^ alphaExp B.ε ≤ C := hF.mass_mul_le
  have hp : 0 < B.r ^ alphaExp B.ε := Real.rpow_pos_of_pos hr _
  set gr := runningCoupling B.ε B.g (criticalMass B.ε B.g) B.r with hgrdef
  have hmem : B.r ∈ Set.Icc Rstar B.r := ⟨hr1, le_rfl⟩
  refine ⟨fun x y => ?_, fun f => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := SourceTangent.fieldCov_bounds (N := B.N) h0.le (by linarith : B.ε ≤ 1 / 5) hG.ferroParam hr k x y
    have h3 : B.Q k x y = B.d * (B.G 0 x y - B.G k x y) := rfl
    rw [h3]
    exact ⟨mul_nonneg hd.le (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left (sub_le_self _ h1) hd.le⟩
  · have hK : B.d * (T.Ck 8 * gr * B.r ^ alphaExp B.ε) ≤ A₁ * B.ε := by
      calc _ = T.Ck 8 * gr * (B.d * B.r ^ alphaExp B.ε) := by ring
        _ ≤ T.Ck 8 * ((3 + C) * B.ε) * C := mul_le_mul (mul_le_mul_of_nonneg_left hgr (hT 8).le) hdp (mul_pos hd hp).le (mul_nonneg (hT 8).le (by positivity))
        _ = _ := by rw [hA₁]; ring
    have h1 := BlockWeights.sum_mulVec_sq_le (ε := B.ε) (k := 8) (K := A₁ * B.ε) hr k (Q_symm B k) (mul_pos hA₁0 h0).le
      (fun x => row_le hd (pow_nonneg (BlockWeights.amp_nonneg hr k x) 8) (abs_Q B hd k x) (hG.source_first B.r hmem k x 8) hK) f
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun y _ => mul_nonneg (pow_nonneg (BlockWeights.amp_nonneg hr k y) _) (sq_nonneg _)))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · have hK : B.d * (T.Ck 16 * gr ^ 2 * B.r ^ alphaExp B.ε) ≤ A₂ * B.ε ^ 2 := by
      have hg2 : gr ^ 2 ≤ ((3 + C) * B.ε) ^ 2 := pow_le_pow_left₀ hg0.le hgr 2
      calc _ = T.Ck 16 * gr ^ 2 * (B.d * B.r ^ alphaExp B.ε) := by ring
        _ ≤ T.Ck 16 * ((3 + C) * B.ε) ^ 2 * C := mul_le_mul (mul_le_mul_of_nonneg_left hg2 (hT 16).le) hdp (mul_pos hd hp).le (mul_nonneg (hT 16).le (by positivity))
        _ = _ := by rw [hA₂]; ring
    have h1 := BlockWeights.sum_mulVec_sq_le (ε := B.ε) (M := B.Q k - B.Q₂ k) (k := 16) (K := A₂ * B.ε ^ 2) hr k
      (fun x y => by rw [Matrix.sub_apply, Matrix.sub_apply, Q_symm B k x y, Q₂_symm B k x y]) (by positivity)
      (fun x => row_le hd (pow_nonneg (BlockWeights.amp_nonneg hr k x) 16) (abs_Q_sub B hd k x) (hG.source_second B.r hmem k x 16) hK) f
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun y _ => mul_nonneg (pow_nonneg (BlockWeights.amp_nonneg hr k y) _) (sq_nonneg _)))
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

end Phi44Eps.Proofs
