module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialCost
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialQuadratic
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets
import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Exact cancellation in the auxiliary potential
`SpinAuxPotentialBound.Stmt`, L3297–L3301 and L3322–L3328.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinAuxPotential

open LiftFlat

noncomputable section

open Classical in
def outputClip {Y : Type} [Fintype Y] [Zero Y] {n : ℕ}
    (e : Sph n) (σ : ℝ) (w : Y × Fin n → ℝ) (y : Y) : Amb n :=
  if y = 0 then 0 else clipCoord e (σ ^ 20) y w

private theorem output_graph {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ) (y : (spinAux L r).Grp 1)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : 2 * spinNoise D.b * D.σ ^ 20 ≤ 1) :
    let t := 2 * spinNoise D.b * D.σ ^ 20
    let v := outputClip e D.σ w y
    (D.outputAt e w y : Amb n) =
      Real.sqrt (1 - t ^ 2 * ‖v‖ ^ 2) • (e : Amb n) + t • v := by
  classical
  intro t v
  by_cases h : y = 0
  · simp [SpinAuxiliary.outputAt, v, outputClip, h]
  · simp only [SpinAuxiliary.outputAt, h, ite_false, v, outputClip]
    exact chart_read_eq e hg hσ hsmall y w

theorem output_clip_properties {Y : Type} [Fintype Y] [Zero Y] {n : ℕ}
    (e : Sph n) (σ : ℝ) (w : Y × Fin n → ℝ) (y : Y) :
    ‖outputClip e σ w y‖ ≤ 1 ∧ inner ℝ (e : Amb n) (outputClip e σ w y) = 0 := by
  classical
  by_cases h : y = 0
  · simp [outputClip, h]
  · simp only [outputClip, h, ite_false]
    exact ⟨clipCoord_norm e _ y w, clipCoord_tangent e _ y w⟩

private theorem output_coords {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ) (y : (spinAux L r).Grp 1)
    (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : 2 * spinNoise D.b * D.σ ^ 20 ≤ 1) :
    D.coords (D.outputAt e w) y = (2 * D.σ ^ 20) • outputClip e D.σ w y := by
  have he : SpinAuxiliary.pole (D.outputAt e w) = e := by
    simp [SpinAuxiliary.pole, SpinAuxiliary.outputAt]
  have H := output_graph D e w y hg.le hσ hsmall
  dsimp only at H
  rw [SpinAuxiliary.coords, he, H, chart_proj_of_graph e (output_clip_properties e D.σ w y).2,
    smul_smul]
  congr 1
  field_simp [hg.ne']

theorem anchored_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : E × F → ℝ) (c : F → ℝ) (B : ℝ)
    (h : ∀ p, LiftFlatScore.JetAt 4 (fun x => W x - c x.2) p B) (p : E × F) :
    LiftFlatScore.JetAt 4 (fun x => W x - W (0, x.2)) p (2 * B) := by
  let L : E × F →L[ℝ] E × F := (0 : E × F →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E F)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change max ‖(0 : E)‖ ‖x.2‖ ≤ 1 * ‖x‖
    rw [norm_zero, max_eq_right (norm_nonneg _), one_mul]
    exact norm_snd_le x
  have hp := (h (0 + L p)).affine L 0
  simp only [zero_add, max_eq_left hL, one_pow, mul_one] at hp
  have hj := (h p).sub hp
  have he : (fun x => W x - W (0, x.2)) =
      (fun x => (W x - c x.2) - (W (L x) - c (L x).2)) := by
    funext x
    change W x - W (0, x.2) = W x - c x.2 - (W (0, x.2) - c x.2)
    ring
  rw [he, two_mul]
  exact hj

private theorem area_coordinate {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (g : ℝ) {σ : ℝ} (hσ : 0 < σ) (z : X × Fin n → ℝ) (x : X) :
    g ^ 2 * ‖spinChartClip σ (spinChartProject e z x)‖ ^ 2 =
      (2 * g * σ ^ 20) ^ 2 * ‖clipCoord e (σ ^ 20) x z‖ ^ 2 := by
  change g ^ 2 * ‖(spinChartClip σ (spinChartProject e z x) : Amb n)‖ ^ 2 = _
  rw [← clip_unscale e hσ, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ 2 * σ ^ 20 by positivity), mul_pow]
  ring

theorem potential_identity {L r n : ℕ} [NeZero L] {A : ℕ → ℝ} (hn : 0 < n)
    (D : SpinAuxiliary L r n) (grid : StepGrid) (hgrid : grid.IsRegular A) (e : Sph n)
    (K : (spinAux L r).Grp 0 → (spinAux L r).Grp 0 → ℝ)
    (hQ : D.ops.avg = foldKernel ((spinAux L r).per 1).lift ((spinAux L r).per 0).proj grid.avg)
    (hH : D.ops.gram ((spinAux L r).per 0).step D.c₀ =
      fun x y => K x y + kerMul (kerT D.ops.avg) D.ops.avg x y)
    (hb : 0 < D.b) (hσ : 0 < D.σ) (hsmall : 2 * spinNoise D.b * D.σ ^ 20 ≤ 1 / 64)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ) (w : (spinAux L r).Grp 1 × Fin n → ℝ) :
    let X := spinAux L r
    let g := spinNoise D.b
    let S := 2 * D.σ ^ 20
    let τ := 2 * g * D.σ ^ 20
    let q := spinChartReadAmbient e g D.σ z
    let u := fun x => clipCoord e (D.σ ^ 20) x z
    let v := fun y => outputClip e D.σ w y
    D.potential grid (D.outputAt e w) z =
      (D.action q - S ^ 2 / 2 * (∑ x, ∑ y, K x y * inner ℝ (u x) (u y))) +
      (D.b * τ ^ 4) * (∑ y, transitionBlockError X grid e (τ ^ 2) u v y) +
      (∑ x, Real.log (1 - τ ^ 2 * ‖u x‖ ^ 2)) / 2 +
      ((∑ _ : X.Grp 1, (-Real.log (LocDerivative.noiseScale D.b e) - D.b)) +
        S ^ 2 / 2 * (∑ y, ‖v y‖ ^ 2)) := by
  intro X g S τ q u v
  let V := D.outputAt e w
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have ht : τ ^ 2 ≤ 1 / 4096 :=
    (pow_le_pow_left₀ hτ₀ (show τ ≤ (1 : ℝ) / 64 from hsmall) 2).trans_eq (by norm_num)
  have hs : τ = g * S := by dsimp [τ, S]; ring
  have ht₁ : τ ≤ 1 := hsmall.trans (by norm_num)
  have h₂ : D.b * τ ^ 2 = S ^ 2 := by rw [hs]; exact (chart_powers (S := S) hb).1
  have he : SpinAuxiliary.pole V = e := by simp [V, SpinAuxiliary.pole, SpinAuxiliary.outputAt]
  have hqu (x : X.Grp 0) : (q x : Amb n) =
      graphHeight (τ ^ 2) (u x) • (e : Amb n) + τ • u x :=
    chart_read_eq e hg.le hσ ht₁ x z
  have hVv (y : X.Grp 1) : (V y : Amb n) =
      graphHeight (τ ^ 2) (v y) • (e : Amb n) + τ • v y :=
    output_graph D e w y hg.le hσ ht₁
  have hcost := transition_cost hn hgrid X e q V u v hb hτ₀ ht
    (fun x => clipCoord_norm e _ x z) (fun y => (output_clip_properties e D.σ w y).1)
    (fun x => clipCoord_tangent e _ x z) (fun y => (output_clip_properties e D.σ w y).2)
    hqu hVv
  simp only [h₂] at hcost
  have hZ (i : X.Grp 0 × Fin n) :
      (spinChartClip D.σ (spinChartProject e z i.1) : Amb n) i.2 =
        (S • u i.1 : Amb n) i.2 :=
    congrArg (fun a : Amb n => a i.2) (clip_unscale e hσ i.1 z).symm
  have hW (y : X.Grp 1) : D.coords V y = S • v y := output_coords D e w y hg hσ ht₁
  have hC := complete_square_scaled K D.ops.avg S u v
  change D.potential grid V z = _
  unfold SpinAuxiliary.potential
  rw [he, hH]
  unfold spinChartPotentialAmbient
  change D.action q + (-Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 q V)) +
      (∑ x, Real.log (1 - g ^ 2 * ‖spinChartClip D.σ (spinChartProject e z x)‖ ^ 2)) / 2 -
      spinChartQuadratic (spinCovCoords n
        (fun x y => K x y + kerMul (kerT D.ops.avg) D.ops.avg x y))
        (fun i : X.Grp 0 × Fin n => ∑ Y, D.ops.avg Y i.1 * D.coords V Y i.2)
        (fun i => (spinChartClip D.σ (spinChartProject e z i.1) : Amb n) i.2) = _
  simp_rw [hZ, hW, area_coordinate e g hσ]
  rw [hcost]
  have hQ' : foldKernel (X.per 1).lift (X.per 0).proj grid.avg = D.ops.avg := hQ.symm
  rw [hQ']
  linear_combination hC


/-- Each coordinate of the joint clipped input and output has a uniform jet bound. -/
theorem joint_clip_jet (n : ℕ) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {X Y : Type} [Fintype X] [Fintype Y] [Zero Y]
      (e : Sph n) (σ : ℝ), 1 ≤ σ →
      ∀ p : (X × Fin n → ℝ) × (Y × Fin n → ℝ),
        (∀ x : X, LiftFlatScore.JetAt 4 (fun y : (X × Fin n → ℝ) × (Y × Fin n → ℝ) =>
          clipCoord e (σ ^ 20) x y.1) p A) ∧
        (∀ y : Y, LiftFlatScore.JetAt 4 (fun x : (X × Fin n → ℝ) × (Y × Fin n → ℝ) =>
          outputClip e σ x.2 y) p A) := by
  classical
  obtain ⟨A, hA, h⟩ := clipCoord_jet n 4
  refine ⟨A, hA, ?_⟩
  intro X Y _ _ _ e σ hσ p
  let U := X × Fin n → ℝ
  let V := Y × Fin n → ℝ
  have hF : ‖ContinuousLinearMap.fst ℝ U V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using norm_fst_le x
  have hS : ‖ContinuousLinearMap.snd ℝ U V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.2‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using norm_snd_le x
  refine ⟨fun x => ?_, ?_⟩
  · exact h (ContinuousLinearMap.fst ℝ U V) hF e _ x p (one_le_pow₀ hσ)
  · intro y
    by_cases hy : y = 0
    · simpa only [outputClip, hy, ite_true] using
        (LiftFlatScore.JetAt.const 4 (0 : Amb n) p).mono
          (by simpa using zero_le_one.trans hA)
    · simp only [outputClip, hy, ite_false]
      exact h (ContinuousLinearMap.snd ℝ U V) hS e _ y p (one_le_pow₀ hσ)

end

end SigmaModel.SpinAuxPotential

