module

public import SigmaModel.Proofs.Spin.Contraction.PotentialCore
public import SigmaModel.Proofs.Spin.Contraction.ClippedSample
public import SigmaModel.Proofs.Spin.ChartShift.Chart

/-!
# Fixed-pole tilted derivatives for SpinCentredContraction

L3338–L3343 and L3456. The realized joint potential is smooth in both
fixed-pole chart fields. With the row bounds on the mean and first jet,
the translated formula differentiates the normalized prediction.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

noncomputable section

variable {L r n : ℕ} [NeZero L]

abbrev FixedPoleIn (L r n : ℕ) [NeZero L] := (spinAux L r).Grp 0 → Amb n
abbrev Src (L r n : ℕ) [NeZero L] := (spinAux L r).Grp 0 × Fin n → ℝ
abbrev FixedPoleOut (L r n : ℕ) [NeZero L] := (spinAux L r).Grp 1 × Fin n → ℝ

private theorem fixedPole_output_smooth (D : SpinAuxiliary L r n) (e : Sph n)
    (hσ : 0 < D.σ) (hclip : |spinNoise D.b| * (2 * D.σ ^ 20) < 1) :
    ContDiff ℝ 1 (fun w => Bg.ambientConfig (D.outputAt e w)) := by
  apply contDiff_pi.mpr
  intro y
  by_cases hy : y = 0
  · simp only [Bg.ambientConfig, SpinAuxiliary.outputAt, hy, ite_true]
    exact contDiff_const
  · simp only [Bg.ambientConfig, SpinAuxiliary.outputAt, hy, ite_false]
    have h : (fun w : FixedPoleOut L r n =>
        (spinChartReadAmbient e (spinNoise D.b) D.σ w y : Amb n)) =
        fun w => ambientChartReadout (spinNoise D.b) D.σ ((e : Amb n), w) y :=
      funext fun w => congrFun (ambientChartReadout_agrees e hσ hclip w).symm y
    rw [h]
    exact ((contDiff_apply ℝ (Amb n) y).comp (ambientChartReadout_smooth hσ hclip)).comp
      (contDiff_const.prodMk contDiff_id)

private theorem fixedPole_potential_smooth (D : SpinAuxiliary L r n) (g : StepGrid)
    {A : ℕ → ℝ} (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b) (e : Sph n)
    (hσ : 0 < D.σ) (hclip : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (U : FixedPoleIn L r n → ℝ) (hU : ContDiff ℝ 1 U)
    (hUa : ∀ q, U (Bg.ambientConfig q) = D.action q) :
    ContDiff ℝ 1 (fun p : Src L r n × FixedPoleOut L r n =>
      D.potential g (D.outputAt e p.2) p.1) := by
  let a (p : Src L r n × FixedPoleOut L r n) : ChartCoreData L r n :=
    (Bg.ambientConfig (D.outputAt e p.2), ambientClipped D.σ ((e : Amb n), p.1))
  have he (w : FixedPoleOut L r n) : D.outputAt e w 0 = e := by simp [SpinAuxiliary.outputAt]
  have ha : ContDiff ℝ 1 a :=
    ((fixedPole_output_smooth D e hσ hclip).comp contDiff_snd).prodMk
      ((ambientClipped_smooth hσ).comp (contDiff_const.prodMk contDiff_fst))
  have hmem (p : Src L r n × FixedPoleOut L r n) : a p ∈ potentialCoreCompact D := by
    have H := clipped_core_mem D hσ (D.outputAt e p.2) p.1
    rw [he] at H
    exact H
  have hC : ContDiff ℝ 1 (fun p => potentialCore D g U (a p)) :=
    (contDiffOn_univ.mp ((potentialCore_smooth D g hn hreg hb hU).comp ha.contDiffOn
      fun p _ => potentialCoreCompact_subset_domain D g hn hreg hb hclip (hmem p)))
  have hEq (p : Src L r n × FixedPoleOut L r n) :
      potentialCore D g U (a p) = D.potential g (D.outputAt e p.2) p.1 := by
    have H := corePotential_agrees D g U hUa (D.outputAt e p.2) p.1 hσ hclip
    rw [he] at H
    exact H
  rw [show (fun p : Src L r n × FixedPoleOut L r n => D.potential g (D.outputAt e p.2) p.1) =
    fun p => potentialCore D g U (a p) from funext fun p => (hEq p).symm]
  exact hC

/-- The potential in the chart is (C^1) after subtracting its output-only part. -/
theorem reducedPotential_smooth (D : SpinAuxiliary L r n) (g : StepGrid)
    {A : ℕ → ℝ} (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b) (e : Sph n)
    (hσ : 0 < D.σ) (hclip : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (U : FixedPoleIn L r n → ℝ) (hU : ContDiff ℝ 1 U)
    (hUa : ∀ q, U (Bg.ambientConfig q) = D.action q) :
    ContDiff ℝ 1 (D.reducedPotential g e) := by
  let V : Src L r n × FixedPoleOut L r n → ℝ :=
    fun p => D.potential g (D.outputAt e p.2) p.1
  let M : Src L r n × FixedPoleOut L r n → Src L r n × FixedPoleOut L r n :=
    fun p => (0, p.2)
  have hV : ContDiff ℝ 1 V := fixedPole_potential_smooth D g hn hreg hb e hσ hclip U hU hUa
  have hM : ContDiff ℝ 1 M := contDiff_const.prodMk contDiff_snd
  unfold SpinAuxiliary.reducedPotential
  change ContDiff ℝ 1 (fun p => V p - (V ∘ M) p)
  exact hV.sub (hV.comp hM)

/-- The affine variation uses the joint potential derivative applied to the two row directions. -/
theorem fixedPole_tilted_differential {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Matrix I I ℝ) (P : (O → ℝ) →L[ℝ] (I → ℝ))
    (W : (I → ℝ) × (O → ℝ) → ℝ) (f : (I → ℝ) → E)
    (w h : O → ℝ) (hC : C.PosDef) (hW : ContDiff ℝ 1 W) (hf : ContDiff ℝ 1 f)
    (hfb : ∃ B : ℝ, ∀ z, ‖f z‖ + ‖fderiv ℝ f z‖ ≤ B)
    {R B : ℝ} (hR : ‖w‖ < R)
    (hB : ∀ z v, ‖v‖ ≤ R → |W (z, v)| + ‖fderiv ℝ W (z, v)‖ ≤ B) :
    let μ := spinChartLaw C (P w) (fun z => W (z, w))
    let dW := fun z => fderiv ℝ W (z, w) (P h, h)
    let d := fun z => fderiv ℝ f z (P h)
    IsProbabilityMeasure μ ∧ Integrable dW μ ∧ Integrable f μ ∧ Integrable d μ ∧
      Integrable (fun z => (dW z - ∫ y, dW y ∂μ) • f z) μ ∧
      HasDerivAt (fun t : ℝ => spinChartPredict C (P (w + t • h))
        (fun z => W (z, w + t • h)) f)
        ((∫ z, d z ∂μ) - (∫ z, (dW z - ∫ y, dW y ∂μ) • f z ∂μ)) 0 := by
  let V (p : ℝ × (I → ℝ)) : (I → ℝ) × (O → ℝ) := (p.2, w + p.1 • h)
  let M : ℝ × (I → ℝ) →L[ℝ] (I → ℝ) × (O → ℝ) :=
    ContinuousLinearMap.snd ℝ ℝ (I → ℝ) |>.prod
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (I → ℝ)) h))
  have hV (p : ℝ × (I → ℝ)) : HasFDerivAt V M p := by
    exact (ContinuousLinearMap.snd ℝ ℝ (I → ℝ)).hasFDerivAt.prodMk
      (((ContinuousLinearMap.fst ℝ ℝ (I → ℝ)).smulRight h).hasFDerivAt.const_add w)
  have hVs : ContDiff ℝ 1 V :=
    contDiff_snd.prodMk (contDiff_const.add (contDiff_fst.smul contDiff_const))
  have hWV : ContDiff ℝ 1 (W ∘ V) := hW.comp hVs
  have hD (p : ℝ × (I → ℝ)) :
      fderiv ℝ (W ∘ V) p = (fderiv ℝ W (V p)).comp M :=
    ((hW.differentiable (by simp) (V p)).hasFDerivAt.comp p (hV p)).fderiv
  have hbound : ∃ B' δ : ℝ, 0 < δ ∧ ∀ t z, |t| < δ →
      |(W ∘ V) (t, z)| + ‖fderiv ℝ (W ∘ V) (t, z)‖ ≤ B' := by
    let δ := (R - ‖w‖) / (‖h‖ + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hR) (by positivity)
    refine ⟨B * (1 + ‖M‖), δ, hδ, fun t z ht => ?_⟩
    have hw : ‖w + t • h‖ ≤ R := by
      have hδ' : |t| * (‖h‖ + 1) ≤ R - ‖w‖ :=
        (le_div_iff₀ (by positivity : 0 < ‖h‖ + 1)).1 ht.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      linarith only [hδ', abs_nonneg t]
    have H := hB z (w + t • h) hw
    rw [hD]
    refine add_le_add (le_trans (le_add_of_nonneg_right (norm_nonneg _)) H)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (abs_nonneg _)).trans H) (norm_nonneg _))) |>.trans_eq (by ring)
  have H := SpinChartShift.proof C (P w) (P h) (W ∘ V) f hC hWV hf hfb hbound
  have he (z : I → ℝ) : (W ∘ V) (0, z) = W (z, w) := by simp [V]
  have hd (z : I → ℝ) : fderiv ℝ (W ∘ V) (0, z) (1, P h) =
      fderiv ℝ W (z, w) (P h, h) := by simp [hD, V, M]
  simpa only [he, hd, Function.comp_apply, V, map_add, map_smul] using H

end

end SigmaModel.SpinContraction
