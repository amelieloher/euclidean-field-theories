module

public import SigmaModel.Proofs.Spin.ActionExpansion.Reduced
public import SigmaModel.Proofs.Spin.ActionExpansion.ChartTerms
public import SigmaModel.Proofs.Spin.ActionExpansion.ObservationExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.Quadratic
public import SigmaModel.Proofs.Spin.ActionExpansion.KineticExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.OutputReduction
public import SigmaModel.Proofs.Spin.ActionExpansion.ActionParts
public import SigmaModel.Proofs.Spin.ActionExpansion.Scales

/-!
# Common chart action identity for SpinActionExpansion

L3297–L3300, L3324 and L3472–L3477 express the reduced potential
as the difference of the expanded action at the input and at zero.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {L r n : ℕ} [NeZero L]

private theorem inputHeight {G : Type} [Fintype G] (e : Sph n) (g σ : ℝ)
    (z : G × Fin n → ℝ) (x : G) (hσ : 0 < σ)
    (hz : ‖spinChartProject e z x‖ ≤ σ ^ 20)
    (hg : ‖g • spinChartProject e z x‖ ≤ 1 / 2) :
    3 / 4 ≤ inner ℝ (e : Amb n) (spinChartReadAmbient e g σ z x : Amb n) := by
  rw [spinChartReadAmbient, chartPoint_eq_graph e hσ _ hz (hg.trans (by norm_num))]
  simp only [Bg.spinGraphChart, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (g • spinChartProject e z x).property
  rw [ht, add_zero]
  exact (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg (g • spinChartProject e z x)])).2
    (by nlinarith [norm_nonneg (g • spinChartProject e z x)])

private theorem outputGraph (D : SpinAuxiliary L r n) (e : Sph n)
    (w : (spinAux L r).Grp 1 × Fin n → ℝ) (Y : (spinAux L r).Grp 1)
    (hσ : 0 < D.σ) (hclip : ‖spinChartProject e w Y‖ ≤ D.σ ^ 20)
    (hsmall : ‖spinNoise D.b • spinChartProject e w Y‖ ≤ 1) :
    (D.outputAt e w Y : Amb n) =
      ambientGraph e (spinNoise D.b • (if Y = 0 then 0 else tangentFieldCLM e w Y)) := by
  by_cases hY : Y = 0
  · simp [SpinAuxiliary.outputAt, hY, ambientGraph, chartHeight]
  · simp only [SpinAuxiliary.outputAt, hY, ite_false]
    exact graphRead_eq_ambient e _ _ _ _ hσ hclip hsmall

private theorem blockGram_cost_read (X : TorusChain) (grid : StepGrid)
    (e : Sph n) (z' : X.Grp 0 × Fin n → ℝ)
    (w : X.Grp 1 × Fin n → ℝ) (g σ : ℝ) (hσ : 0 < σ)
    (V : Config (X.Grp 1) n)
    (hV : ∀ Y, (V Y : Amb n) =
      ambientGraph e (g • (open Classical in if Y = 0 then 0 else tangentFieldCLM e w Y)))
    (hz' : ∀ x, ‖spinChartProject e z' x‖ ≤ σ ^ 20)
    (hg' : ∀ x, ‖g • spinChartProject e z' x‖ ≤ 1 / 2)
    (Y : X.Grp 1) :
    1 - inner ℝ (V Y : Amb n)
      (‖blockMean X grid (spinChartReadAmbient e g σ z') Y‖⁻¹ •
        blockMean X grid (spinChartReadAmbient e g σ z') Y) =
      gramObservation (templateWeight grid) (.inr ()) (g ^ 2 •
        blockGram grid (X.per 0) (X.per 1) Y e (Sum.elim z' w)) := by
  classical
  let a (k : BlockLeg grid) : Bg.SpinTangent e :=
    Sum.elim (fun j => spinChartProject e z' ((X.per 0).siteOf grid (X.per 1) Y j.1))
      (fun _ => if Y = 0 then 0 else spinChartProject e w Y) k
  let u := fun k => g • a k
  have hG : tangentGram u = g ^ 2 •
      blockGram grid (X.per 0) (X.per 1) Y e (Sum.elim z' w) := by
    ext ⟨i,j⟩
    have hA (k : BlockLeg grid) : (a k : Amb n) =
        blockTangentCLM grid e Y
          (Sum.elim z' w ∘ blockSelect grid (X.per 0) (X.per 1) Y) k := by
      cases k with
      | inl k => simp [a, blockTangentCLM, tangentMaskCLM_apply, blockSelect, spinChartProject]
      | inr k =>
        by_cases hY : Y = 0 <;>
          simp [a, hY, blockTangentCLM, tangentMaskCLM_apply, blockSelect, spinChartProject]
    simp only [tangentGram, localGram, u, Submodule.coe_smul_of_tower, real_inner_smul_left,
      real_inner_smul_right, blockGram, hA, Pi.smul_apply, smul_eq_mul, pow_two]
    ring
  rw [← hG, gramObservation_eq_graph_mean u]
  have hf (k : grid.block) : Bg.spinGraphChart e (u (.inl k)) =
      (spinChartReadAmbient e g σ z'
        ((X.per 0).siteOf grid (X.per 1) Y k.1) : Amb n) :=
    (chartPoint_eq_graph e hσ _ (hz' _) ((hg' _).trans (by norm_num))).symm
  have hv : Bg.spinGraphChart e (u (.inr ())) = (V Y : Amb n) := by
    rw [hV Y]
    by_cases hY : Y = 0 <;>
      simp [u, a, hY, Bg.spinGraphChart, ambientGraph, chartHeight, tangentFieldCLM_apply]
  simp only [hv, Fintype.sum_sum_type, templateWeight, Sum.elim_inl, Sum.elim_inr,
    zero_smul, Finset.sum_const_zero, add_zero, hf]
  have hm : (∑ k : grid.block, grid.weight k.1 •
      (spinChartReadAmbient e g σ z'
        ((X.per 0).siteOf grid (X.per 1) Y k.1) : Amb n)) =
      blockMean X grid (spinChartReadAmbient e g σ z') Y :=
    by
      rw [blockMean, StepGrid.mean]
      exact Finset.sum_coe_sort grid.block (fun k => grid.weight k •
        (spinChartReadAmbient e g σ z' ((X.per 0).siteOf grid (X.per 1) Y k) : Amb n))
  rw [hm]


/-- Observation cost with its common normalizing term removed, on the
unclipped common-pole chart. -/
private theorem obs_cost_generic (X : TorusChain) (grid : StepGrid)
    {A : ℕ → ℝ} (hgrid : grid.IsRegular A) (hn : 0 < n) (e : Sph n)
    (z : X.Grp 0 × Fin n → ℝ) (w : X.Grp 1 × Fin n → ℝ)
    (b g σ : ℝ) (hσ : 0 < σ)
    (hz : ∀ x, ‖spinChartProject e z x‖ ≤ σ ^ 20)
    (hgz : ∀ x, ‖g • spinChartProject e z x‖ ≤ 1 / 2)
    (V : Config (X.Grp 1) n)
    (hV : ∀ Y, (V Y : Amb n) =
      ambientGraph e (g • (open Classical in if Y = 0 then 0 else tangentFieldCLM e w Y))) :
    let q := spinChartReadAmbient e g σ z
    let Z := Sum.elim z w
    (-Real.log (X.locTransition (fun _ => grid) (fun _ => b) 0 q V)) -
      (-Real.log (X.locTransition (fun _ => grid) (fun _ => b) 0 (fun _ => e) V)) =
      b * ((∑ Y, gramObservation (templateWeight grid) (.inr ())
        (g ^ 2 • blockGram grid (X.per 0) (X.per 1) Y e Z)) -
        (∑ Y, gramObservation (templateWeight grid) (.inr ())
          (g ^ 2 • blockGram grid (X.per 0) (X.per 1) Y e (zeroInput Z)))) := by
  classical
  intro q Z
  have hsel : ∀ Y, selector ‖blockMean X grid q Y‖ = 1 ∧ blockMean X grid q Y ≠ 0 := by
    intro Y
    rw [blockMean]
    exact selector_eq_one_of_chart hgrid e _ (fun x _ => inputHeight e _ _ z _ hσ (hz _) (hgz _))
  have hsel₀ : ∀ Y, selector ‖blockMean X grid (fun _ => e) Y‖ = 1 ∧
      blockMean X grid (fun _ => e) Y ≠ 0 := by
    intro Y
    rw [blockMean]
    apply selector_eq_one_of_chart hgrid e
    intro x _
    norm_num
  rw [observation_cost_difference hn X grid b e q (fun _ => e) V hsel hsel₀]
  have hOne := fun z' hz' hg' Y => blockGram_cost_read X grid e z' w g σ hσ V hV hz' hg' Y
  have hRead (Y : X.Grp 1) :
      1 - inner ℝ (V Y : Amb n) (‖blockMean X grid q Y‖⁻¹ • blockMean X grid q Y) =
      gramObservation (templateWeight grid) (.inr ()) (g^2 •
        blockGram grid (X.per 0) (X.per 1) Y e Z) := hOne z hz hgz Y
  simp_rw [hRead]
  have hz0 (x : X.Grp 0) : spinChartProject e (0 : X.Grp 0 × Fin n → ℝ) x = 0 := by
    apply Subtype.ext
    have h0 : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 := rfl
    simp [spinChartProject, Bg.spinProj, h0]
  have hzero := hOne 0 (fun x => by rw [hz0, norm_zero]; positivity)
    (fun x => by simp [hz0])
  simp only [spinChartRead_zero] at hzero
  simp_rw [hzero, zeroInput_apply]
  rfl

theorem obs_cost_on_chart (D : SpinAuxiliary L r n) (grid : StepGrid)
    {A : ℕ → ℝ} (hgrid : grid.IsRegular A) (hn : 0 < n) (e : Sph n)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ) (w : (spinAux L r).Grp 1 × Fin n → ℝ)
    (hσ : 0 < D.σ)
    (hz : ∀ x, ‖spinChartProject e z x‖ ≤ D.σ ^ 20)
    (hw : ∀ Y, ‖spinChartProject e w Y‖ ≤ D.σ ^ 20)
    (hgz : ∀ x, ‖spinNoise D.b • spinChartProject e z x‖ ≤ 1 / 2)
    (hgw : ∀ Y, ‖spinNoise D.b • spinChartProject e w Y‖ ≤ 1 / 2) :
    let X := spinAux L r
    let q := spinChartReadAmbient e (spinNoise D.b) D.σ z
    let V := D.outputAt e w
    let Z := Sum.elim z w
    (-Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 q V)) -
      (-Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 (fun _ => e) V)) =
      D.b * ((∑ Y, gramObservation (templateWeight grid) (.inr ())
        (spinNoise D.b ^ 2 • blockGram grid (X.per 0) (X.per 1) Y e Z)) -
        (∑ Y, gramObservation (templateWeight grid) (.inr ())
          (spinNoise D.b ^ 2 • blockGram grid (X.per 0) (X.per 1) Y e (zeroInput Z)))) := by
  intro X q V Z
  apply obs_cost_generic X grid hgrid hn e z w D.b (spinNoise D.b) D.σ hσ hz hgz V
  intro Y
  have he := outputGraph D e w Y hσ (hw Y) ((hgw Y).trans (by norm_num))
  by_cases hY : Y = 0 <;> simpa only [V, hY, ite_true, ite_false] using he


end

end SigmaModel.SpinActionExpansion


