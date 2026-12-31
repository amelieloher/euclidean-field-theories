module

public import YMFlow.M1.Proofs.Byparts.SliceHaar
import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart09
import YMFlow.Lib.Taylor.Taylor07

/-!
# Byparts, helper: the inequality of one link against Haar measure

`|∫ w_V Φ(U[e' := W]) dW| ≤ ∫ w_V G(U[e' := W]) dW` for a link `e'` of `bY` and `U` one on the tree,
given the weight `w_V J = K₂ e^Λ` on the chart ball and the bound of `s ∂Λ + ⟪P, v⟫`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- Step 1: the Haar integral is the chart integral of `Θ`. -/
theorem haar_eq_chart (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hr : 3 * (S.s * Lib.Misc.L7 S) < H.r) (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁) {Cχ : ℝ}
    (hcut : Lib.Graphs.CutData (N := N) χ₀ Cχ (S.s * Lib.Misc.L7 S)) (V : F.Coarse m)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') (v : Lie N) {Λ : Lie N → ℝ} {K₂ : ℝ}
    (hw : ∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)),
      Lib.Graphs.wV S V (Lib.Graphs.UX U e' X) * H.J X = K₂ * Real.exp (Λ X)) :
    ∫ W, Lib.Graphs.wV S V (Function.update U e' W) * PhiI S g B e' v (Function.update U e' W) ∂haarSU N =
      ∫ X, Lib.Graphs.K0 S U e' * (χ₀ (‖X‖ / (S.s * Lib.Misc.L7 S)) *
        ((g (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) *
                       inner ℝ (Pf F m hm1 (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) B e') v -
          S.s * fderiv ℝ (fun X' => g (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X')) X v) *
          (K₂ * Real.exp (Λ X)))) := by
  have hσ : 0 < S.s * Lib.Misc.L7 S := mul_pos (Lib.Graphs.s_pos S) (Lib.Graphs.L7_pos S hL)
  have hρ : 2 * (S.s * Lib.Misc.L7 S) < H.r := by linarith
  have hΨm : Measurable fun W => Lib.Graphs.wV S V (Function.update U e' W) *
      PhiI S g B e' v (Function.update U e' W) :=
    ((Lib.Graphs.measurable_wV S V).comp (measurable_update U)).mul
      ((measurable_PhiI S hc hχ.1.continuous hg B e' v).comp (measurable_update U))
  obtain ⟨Mw, hMw⟩ := Lib.Graphs.wV_le S V
  obtain ⟨MP, hMP⟩ := PhiI_bdd S hχ hL hg B e' v
  haveI := isProbabilityMeasure_haarSU N
  have hΨi : Integrable (fun W => Lib.Graphs.wV S V (Function.update U e' W) *
      PhiI S g B e' v (Function.update U e' W)) (haarSU N) := by
    refine Integrable.of_bound hΨm.aestronglyMeasurable (Mw * MP) (ae_of_all _ fun W => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Lib.Graphs.wV_nonneg S V _)]
    exact mul_le_mul (hMw _) (hMP _) (abs_nonneg _) ((Lib.Graphs.wV_nonneg S V U).trans (hMw U))
  refine Lib.SUChart.integral_chart H hρ hΨi (fun W hW => ?_)
    (fun X hX => chart_PhiI S hc habs hχ hL hbig H hr hrc hcut V hg B U he' v hw X hX)
    (fun X hX => by simp [hcut.2.1 X hX.le])
  have : Lib.Misc.chiHat_Hessian S (Function.update U e' W) = 0 := by
    by_contra h; exact hW (Lib.Graphs.mem_image_of_ne S hc hχ hL hbig H hρ U he' (Or.inl h))
  simp [PhiI, this]

/-- Step 4: the chart lower integral of the majorant is its Haar lower integral. -/
theorem chart_eq_haar (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N) (hr : 3 * (S.s * Lib.Misc.L7 S) < H.r) (V : F.Coarse m)
    {G : F.Fine m → ℝ} (hGc : Continuous G) (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') {Fb Cχ η CL MG : ℝ} (hFb : 0 ≤ Fb)
    (hCχ : 0 ≤ Cχ) (hη : 0 ≤ η) (hCL : 0 ≤ CL) (hGb : ∀ U, ‖lieGrad G U e'‖ ≤ MG) :
    ∫⁻ X, ENNReal.ofReal ((closedBall (0 : Lie N) (2 * (S.s * Lib.Misc.L7 S))).indicator (fun X =>
        Lib.Graphs.wV S V (Function.update U e' (expSU X)) *
          Lib.Graphs.GI S G e' Fb Cχ η CL (Function.update U e' (expSU X)) * H.J X) X) =
      ∫⁻ W, ENNReal.ofReal (Lib.Graphs.wV S V (Function.update U e' W) *
        Lib.Graphs.GI S G e' Fb Cχ η CL (Function.update U e' W)) ∂haarSU N := by
  have hσ : 0 < S.s * Lib.Misc.L7 S := mul_pos (Lib.Graphs.s_pos S) (Lib.Graphs.L7_pos S hL)
  have hρ : 2 * (S.s * Lib.Misc.L7 S) < H.r := by linarith
  obtain ⟨Mw, hMw⟩ := Lib.Graphs.wV_le S V
  have hGI0 := Lib.Graphs.GI_nonneg S hχ (G := G) e' hFb hCχ hη hCL
  have hGI1 := Lib.Graphs.GI_le S hχ e' hFb hCχ hη hCL hGb
  refine (Lib.SUChart.lintegral_chart H hρ (Ψ := fun W => Lib.Graphs.wV S V (Function.update U e' W) *
      Lib.Graphs.GI S G e' Fb Cχ η CL (Function.update U e' W))
    (((Lib.Graphs.measurable_wV S V).comp (measurable_update U)).mul
      ((Lib.Graphs.measurable_GI S hc hχ.1.continuous hGc e' Fb Cχ η CL).comp (measurable_update U)))
    (M := Mw * (Fb * Cχ + Fb * (η + S.s * CL * MG))) (fun W => ?_)
    (fun W => mul_nonneg (Lib.Graphs.wV_nonneg S V _) (hGI0 _)) (fun W hW => ?_) (fun X hX => ?_)
    (fun X hX => ?_)).symm
  · rw [abs_of_nonneg (mul_nonneg (Lib.Graphs.wV_nonneg S V _) (hGI0 _))]
    exact mul_le_mul (hMw _) (hGI1 _) (hGI0 _) ((Lib.Graphs.wV_nonneg S V U).trans (hMw U))
  · have h1 : Lib.Misc.chiHat_Hessian S (Function.update U e' W) = 0 := by
      by_contra h; exact hW (Lib.Graphs.mem_image_of_ne S hc hχ hL hbig H hρ U he' (Or.inl h))
    have h2 : ¬ ‖Lib.Misc.Ahat S (Function.update U e' W) e'‖ ≤ 2 * Lib.Misc.L7 S := fun h =>
      hW (Lib.Graphs.mem_image_of_ne S hc hχ hL hbig H hρ U he' (Or.inr h))
    simp [Lib.Graphs.GI, h1, Set.indicator_of_notMem (show Function.update U e' W ∉
      {U : F.Fine m | Lib.Misc.L7 S < ‖Lib.Misc.Ahat S U e'‖ ∧ ‖Lib.Misc.Ahat S U e'‖ ≤ 2 * Lib.Misc.L7 S} from fun h => h2 h.2)]
  · by_cases hX2 : ‖X‖ ≤ 2 * (S.s * Lib.Misc.L7 S)
    · rw [Set.indicator_of_mem (by simpa using hX2)]
    · rw [Set.indicator_of_notMem (by simpa using hX2)]
      obtain ⟨h1, h2⟩ := Lib.Graphs.chiHat_UX_eq_zero S hc hχ hL hbig H hρ U he' hX (not_le.1 hX2)
      rw [Lib.Graphs.UX] at h1 h2
      simp [Lib.Graphs.GI, h1, Set.indicator_of_notMem (show Function.update U e' (expSU X) ∉
        {U : F.Fine m | Lib.Misc.L7 S < ‖Lib.Misc.Ahat S U e'‖ ∧ ‖Lib.Misc.Ahat S U e'‖ ≤ 2 * Lib.Misc.L7 S} from fun h => h2 h.2)]
  · rw [Set.indicator_of_notMem (by simpa using hX)]

/-- **The inequality of one link** against Haar measure. -/
theorem haar_slice (hN : 0 < N) (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hr : 3 * (S.s * Lib.Misc.L7 S) < H.r) (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁) (hL1 : 1 ≤ Lib.Misc.L7 S) {Cχ : ℝ}
    (hCχ : 0 ≤ Cχ) (hcut : Lib.Graphs.CutData (N := N) χ₀ Cχ (S.s * Lib.Misc.L7 S)) (V : F.Coarse m)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) {Fb : ℝ}
    (hgb : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) → |g A| ≤ Fb)
    {G : F.Fine m → ℝ} (hGc : Continuous G) {MG η CL : ℝ} (hη : 0 ≤ η) (hCL : 0 ≤ CL)
    (e' : FreeT K.b (F.side m)) (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e'.1)
    (hGb : ∀ U, ‖lieGrad G U e'.1‖ ≤ MG) (v : Lie N) (hv : ‖v‖ ≤ 1)
    (U : F.Fine m) (hU : ∀ e, inTreeT K.b e → U e = 1) {Λ : Lie N → ℝ}
    (hw : Lib.Graphs.K0 S U e'.1 ≠ 0 → ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)),
      Lib.Graphs.wV S V (Lib.Graphs.UX U e'.1 X) * H.J X = K₂ * Real.exp (Λ X))
    (hΛ : Lib.Graphs.K0 S U e'.1 ≠ 0 → ∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)), ContDiffAt ℝ 1 Λ X)
    (hΛd : Lib.Graphs.K0 S U e'.1 ≠ 0 → ∀ X : Lie N, ‖X‖ < 2 * (S.s * Lib.Misc.L7 S) →
      |S.s * fderiv ℝ Λ X v +
          inner ℝ (Pf F m hm1 (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X) B e'.1) v| ≤
        η + S.s * CL * ‖lieGrad G (Lib.Graphs.UX U e'.1 X) e'.1‖) :
    ‖∫ W, Lib.Graphs.wV S V (Function.update U e'.1 W) * PhiI S g B e'.1 v (Function.update U e'.1 W)
        ∂haarSU N‖ₑ ≤
      ∫⁻ W, ENNReal.ofReal (Lib.Graphs.wV S V (Function.update U e'.1 W) *
        Lib.Graphs.GI S G e'.1 Fb Cχ η CL (Function.update U e'.1 W)) ∂haarSU N := by
  by_cases hK : Lib.Graphs.K0 S U e'.1 = 0
  · have h0 : ∀ W, PhiI S g B e'.1 v (Function.update U e'.1 W) = 0 := fun W => by
      simp [PhiI, Lib.Graphs.chiHat_update S U W he', hK]
    simp [h0]
  obtain ⟨K₂, hK₂, hw⟩ := hw hK
  have hs := Lib.Graphs.s_pos S
  have hσ : 0 < S.s * Lib.Misc.L7 S := mul_pos hs (Lib.Graphs.L7_pos S hL)
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hgb 0 (fun _ _ => rfl) fun _ => by
    simp; linarith [Lib.Graphs.L7_pos S hL])
  rw [haar_eq_chart S hc habs hχ hL hbig H hr hrc hcut V hg B U he' v hw,
    ← chart_eq_haar S hc hχ hL hbig H hr V hGc U he' hFb hCχ hη hCL hGb]
  refine (Lib.Gaussian.sliceX hσ hs.le (by nlinarith) hCχ hcut.1 hcut.2.1 (fun x w => (hcut.2.2 x w).1)
    (fun x hx => (hcut.2.2 x 0).2 hx) hχ.2.1 (Lib.Graphs.K0_nonneg S hχ U e'.1) (Lib.Graphs.K0_le_one S hχ U e'.1) hK₂
    v hv (fun X _ => ((hg.comp (Lib.Graphs.contDiff_AX S.s (Lib.Misc.Ahat S U) e'.1)).contDiffAt))
    (fun X hX => hgb _ (Lib.Graphs.AX_bounds S hN hc hχ hL U hU e' hK hX).1
      (Lib.Graphs.AX_bounds S hN hc hχ hL U hU e' hK hX).2) (hΛ hK)
    ((((Lib.Taylor.continuous_Pfield B e'.1).comp (Lib.Graphs.contDiff_AX S.s (Lib.Misc.Ahat S U) e'.1).continuous).inner
      continuous_const).continuousOn) (hΛd hK)).trans ?_
  exact lintegral_mono fun X => Lib.Graphs.chart_GI S hc habs hL H hrc hcut V U he' Fb η CL hw X

end YMFlow.M1.Byparts
