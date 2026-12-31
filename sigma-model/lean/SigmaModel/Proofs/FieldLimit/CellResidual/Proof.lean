module

public import SigmaModel.Statements.FieldLimit.LiftLocal
public import SigmaModel.Proofs.FieldLimit.CellResidual.Fibre
public import SigmaModel.Proofs.FieldLimit.CellResidual.Moment
public import SigmaModel.Proofs.Mob.Residual.Proof

/-!
# FieldLiftCellResidual
The cell projection estimate in L8014–L8023. Freeze the neighbouring rotation,
project the infinite-radius residual and use the integrated Gram discrepancy.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel

open FormCalc MobResidualProof FieldCellResidual

private theorem squared_triangle {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v - w‖ ^ 2 := by
  have h : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    rw [show u - w = (u - v) + (v - w) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖)]

theorem FieldLiftCellResidual.proof : FieldLiftCellResidual.Stmt := by
  intro n hn p hp
  obtain ⟨C, hC, hres⟩ := MobResidual.proof n hn
  refine ⟨2 * C + 35, by positivity, ?_⟩
  intro L R _ _ hR j hfit ρ c β B a h₀ D hβ hB hh₀ hD
  dsimp only
  intro hdir htrace u hu V hVm hV hVext hVgap
  let Q := square a (L ^ j)
  let μ := torusLaw β R R n
  let δ := D * (B j) ^ (-(1 / 3 : ℝ))
  let y := mobDirection (n := n) (L := L) ρ c B j
  let e := mobRightDir (n := n) a (L ^ j)
  let A := fun η => Matrix.vecMulVec u (V η) - Matrix.vecMulVec (V η) u
  let F := fun q : Q → Amb n => ⟪u, mobBoxDirection (L := L) ρ c B j a q⟫_ℝ
  let U := fun q : Config (Site R R) n => rotArr (fun _ => (1 : ℝ)) (fun _ => A q) q
  let t := Real.sqrt (B j / β * Q.card)
  let H := fun η => ‖t⁻¹ • pointProjection β Q U η -
    t • cls (condLaw β Q η) (gradArray F)‖
  change eLpNorm H (ENNReal.ofReal p) μ ≤
    ENNReal.ofReal ((2 * C + 35) * (1 + D) * (B j) ^ (-(1 / 6 : ℝ)))
  have hn' : 0 < n := by omega
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn' β R R
  have hB' : 0 < B j := by linarith
  have hδ : 0 ≤ δ := by positivity
  have hp' : 2 ≤ 2 * p := by linarith
  obtain ⟨E, hEm, _, hEn, hE⟩ :=
    hres R L hR j hfit ρ c β B a h₀ (2 * p) δ hβ hB' hh₀ hp' hδ hdir htrace
  obtain ⟨hy, _, _, hg⟩ := hdir
  let g := fun η => ‖mobGram (B j / β) y (mobCellSpins a η) - mobProjection (e η)‖
  have hgm : Measurable (fun η => mobGram (B j / β) y (mobCellSpins a η) -
      mobProjection (e η)) := (measurable_errors a (B j / β) y hy).2
  have hgn : eLpNorm g (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal δ := by
    dsimp only [g]
    rw [eLpNorm_norm _ hgm.aestronglyMeasurable]
    exact hg
  let X := fun η => ∫ q, g (glue Q q η) ∂condLaw β Q η
  obtain ⟨hXm, _, hXn, hX₀, _⟩ := conditional_average hn' β Q (by linarith : 1 ≤ 2 * p)
    hδ g hgm.norm (fun _ => norm_nonneg _) hgn
  let J := fun η => ‖V η - e η‖
  have hJm : Measurable (fun η => V η - e η) := hVm.sub (measurable_meanDir _)
  have hJn : eLpNorm J (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (D / Real.sqrt (B j)) := by
    dsimp only [J]
    rw [eLpNorm_norm _ hJm.aestronglyMeasurable]
    exact hVgap
  have hs : 0 < L ^ j := pow_pos (NeZero.pos L) _
  have hQ : Q.Nonempty := by
    apply Finset.card_pos.mp
    rw [(SquareGeometry.proof R (L ^ j) a (by omega)).1]
    positivity
  have ht : 0 < B j / β * (Q.card : ℝ) := mul_pos (div_pos hB' hβ)
    (by exact_mod_cast hQ.card_pos)
  have hright : (square (a + (((L ^ j : ℕ) : ZMod R), 0)) (L ^ j)).Nonempty := by
    apply Finset.card_pos.mp
    rw [(SquareGeometry.proof R (L ^ j) _ (by omega)).1]
    positivity
  have hunit := MeanSpinNonzero.proof n (by omega) β R _ hright
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := by
    apply ContDiff.inner ℝ contDiff_const
    rw [boxDirection_eq ρ c B j a (by omega : L ^ j ≤ R)]
    exact hy.comp (cellRead a (by omega : L ^ j ≤ R)).contDiff
  have hHm : Measurable H := measurable_cell_residual hn' β t Q F hF u V hVm hVext
  let M := fun η => 2 * E η + 16 * J η + 18 * X η
  have hpoint : ∀ᵐ η ∂μ, H η ^ 2 ≤ M η := by
    filter_upwards [hunit, hE] with η he hEη
    let ν := condLaw β Q η
    let v := Matrix.toEuclideanLin (A η) (e η)
    let Y := t • cls ν (gradArray fun q => ⟪v, mobBoxDirection (L := L) ρ c B j a q⟫_ℝ)
    have hA : (A η).transpose = -A η := by
      simp [A, Matrix.transpose_sub, Matrix.transpose_vecMulVec, neg_sub]
    have hAn : soNormSq (A η) ≤ 1 := wedge_norm u (V η) hu.le (hV η)
    have hRη := hEη.2 (A η) hA hAn none (by simp)
    have h1 := normalized_residual hn' ρ c β B j a (by omega) hy η (A η) (E η) ht hRη
    change ‖t⁻¹ • pointProjection β Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A η)) η -
      Y‖ ^ 2 ≤ E η at h1
    have hfreeze := projection_freeze β Q u V hVext η
    change pointProjection β Q U η =
      pointProjection β Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A η)) η at hfreeze
    rw [← hfreeze] at h1
    have h2 := conditional_gradient_difference hn' ρ c β B j a hfit
      (div_nonneg hB'.le hβ.le) hy η he.2 u (V η) hu (hV η)
    have hXeq : X η = ∫ q, ‖mobGram (B j / β) y (mobCellSpins a (glue Q q η)) -
        mobProjection (e η)‖ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with q
      have hr : mobRightDir a (L ^ j) (glue Q q η) = e η :=
        rightDir_glue a hfit η q
      dsimp only [g, e] at ⊢
      rw [hr]
    change ‖Y - t • cls ν (gradArray F)‖ ^ 2 ≤ 8 * J η + 9 * _ at h2
    rw [← hXeq] at h2
    have h3 := squared_triangle (t⁻¹ • pointProjection β Q U η) Y
      (t • cls ν (gradArray F))
    change H η ^ 2 ≤ M η
    change H η ^ 2 ≤ _ at h3
    dsimp only [M]
    linarith only [h1, h2, h3]
  have hpq : ENNReal.ofReal (p / 2) ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hMn := sum_error_norm (μ := μ) (by linarith : 1 ≤ p / 2) (mul_nonneg hC hδ)
    (div_nonneg hD (Real.sqrt_nonneg _)) hδ E J X
    ((eLpNorm_le_eLpNorm_of_exponent_le hpq).trans hEn)
    ((eLpNorm_le_eLpNorm_of_exponent_le hpq).trans hJn)
    ((eLpNorm_le_eLpNorm_of_exponent_le hpq).trans hXn)
  have hbudget : 0 ≤ 2 * (C * δ) + 16 * (D / Real.sqrt (B j)) + 18 * δ := by positivity
  have hH := norm_of_square_majorant (by linarith : 0 < p) hbudget H M
    hHm.aestronglyMeasurable hpoint hMn
  exact hH.trans (ENNReal.ofReal_le_ofReal (residual_rate (B j) D C hB hD hC))

end SigmaModel
