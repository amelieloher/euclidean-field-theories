module

public import SigmaModel.Proofs.Step.OrbitDomination.Masked
public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Exp.TransferSmooth.Mean
public import SigmaModel.Proofs.Exp.TransferSmooth.Orbit

/-! A compact chart representative for MovedIntegrandDomination (L1818–L1823).
Only free sites tested by the angle cutoff are represented by tangent coordinates. -/

public section

namespace SigmaModel.OrbitDomination

open Filter GaussianCoordinates
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (x : G) (Q : Finset G)

theorem angleSites_free (y : angleSites X x Q) : y.1 ∈ X.free (X.regionOf x Q) ∅ := by
  classical
  exact (Finset.mem_filter.mp y.property).1

private theorem wide_self (P : Finset G') {Y : G'} (hY : Y ∈ P) :
    Y ∈ wide X.g X.T' X.M 10 P := by
  classical
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr
    ⟨X.T'.lift Y, ?_, X.T'.proj_lift Y⟩⟩
  unfold planeBall
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · rw [sub_self]
    simp [euclNorm]
    positivity

theorem free_mem_angle {y : G} (hy : y ∈ Q)
    (hf : y ∈ X.free (X.regionOf x Q) ∅) : y ∈ angleSites X x Q := by
  classical
  rw [angleSites]
  apply Finset.mem_filter.mpr
  refine ⟨hf, wide_self X _ ?_⟩
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image_of_mem _ hy

open Classical in
@[expose] noncomputable def chartConfig (V : Config G' n) (w : angleSites X x Q → Amb n) :
    Config G n := fun y => if h : y ∈ angleSites X x Q then
      chartSpin (X.parent V y) (w ⟨y, h⟩) else X.parent V y

@[expose] noncomputable def radialMask (w : angleSites X x Q → Amb n) : ℝ :=
  ∏ y : angleSites X x Q, Bg.descendingCutoff (1 / 16) (1 / 9) (‖w y‖ ^ 2)

open Classical in
@[expose] noncomputable def chartIntegrand {P : Type*} [NormedAddCommGroup P]
    (V : P → Config G' n) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (p : P × (angleSites X x Q → Amb n)) : 𝕜 :=
  if ‖p.2‖ < 1 / 2 then
    let s : StepState n G G' := ⟨X.regionOf x Q, ∅, V p.1,
      chartConfig X x Q (V p.1) p.2⟩
    (radialMask X x Q p.2 : 𝕜) *
      (((X.att s (X.placeOf x Q) * X.graphMask s E : ℝ) : 𝕜) * f s.q)
  else 0

private theorem radialMask_zero {w : angleSites X x Q → Amb n}
    (y : angleSites X x Q) (hy : 1 / 3 ≤ ‖w y‖) : radialMask X x Q w = 0 := by
  classical
  unfold radialMask
  apply Finset.prod_eq_zero (Finset.mem_univ y)
  apply IntegrandBounded.cutoff_zero (by norm_num)
  nlinarith [norm_nonneg (w y)]

theorem chartIntegrand_zero {P : Type*} [NormedAddCommGroup P]
    (V : P → Config G' n) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (p : P × (angleSites X x Q → Amb n)) (h : 1 < ‖p.2‖) :
    chartIntegrand X x Q V E f p = 0 := by
  classical
  exact ite_eq_right (by linarith)

private theorem chartConfig_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℕ} (V : P → Config G' n) (hV : ∀ y, ContDiff ℝ r (fun z => (V z y : Amb n)))
    (p : P × (angleSites X x Q → Amb n)) (hp : ‖p.2‖ < 1 / 2) (y : G) :
    ContDiffAt ℝ r (fun a => (chartConfig X x Q (V a.1) a.2 y : Amb n)) p := by
  classical
  have hT : ContDiffAt ℝ r (fun a : P × (angleSites X x Q → Amb n) =>
      (X.parent (V a.1) y : Amb n)) p := (hV _).contDiffAt.comp p contDiffAt_fst
  by_cases hy : y ∈ angleSites X x Q
  · simp only [chartConfig, hy, dite_true]
    apply chart_vary_smooth _ _ _ hT
    · exact (contDiff_apply ℝ (Amb n) (⟨y, hy⟩ : angleSites X x Q)).contDiffAt.comp p
        contDiffAt_snd
    · exact (DensityTransferBound.tang_norm_le _ _).trans_lt
        ((norm_le_pi_norm p.2 ⟨y, hy⟩).trans_lt (hp.trans (by norm_num)))
  · simpa only [chartConfig, hy, dite_false] using hT

private theorem angle_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℕ} (V : P → Config G' n) (hV : ∀ y, ContDiff ℝ r (fun z => (V z y : Amb n)))
    (p : P × (angleSites X x Q → Amb n)) (hp : ‖p.2‖ < 1 / 2) :
    ContDiffAt ℝ r (fun a => X.att ⟨X.regionOf x Q, ∅, V a.1,
      chartConfig X x Q (V a.1) a.2⟩ (X.placeOf x Q)) p := by
  classical
  have he (a : P × (angleSites X x Q → Amb n)) :
      X.att ⟨X.regionOf x Q, ∅, V a.1, chartConfig X x Q (V a.1) a.2⟩
          (X.placeOf x Q) =
        ∏ y ∈ angleSites X x Q,
          X.cutB (X.turnSq (V a.1) (chartConfig X x Q (V a.1) a.2) y) := by
    rfl
  simp only [he]
  apply contDiffAt_prod
  intro y _
  unfold StepOn.cutB StepOn.turnSq
  exact (cutoff_smooth _ _ r).contDiffAt.comp p
    (((chartConfig_smooth X x Q V hV p hp y).sub
      ((hV _).contDiffAt.comp p contDiffAt_fst)).norm_sq ℝ)

theorem chartIntegrand_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℕ} (V : P → Config G' n) (hV : ∀ y, ContDiff ℝ r (fun z => (V z y : Amb n)))
    (E : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ)
    (hf : X.T.IsTermAt r X.u x Q E f N) (hu : 0 < X.u) :
    ContDiff ℝ r (chartIntegrand X x Q V E f) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : ‖p.2‖ < 1 / 2
  · have hrad : ContDiffAt ℝ r (fun a : P × (angleSites X x Q → Amb n) =>
        radialMask X x Q a.2) p := by
      unfold radialMask
      apply contDiffAt_prod
      intro y _
      exact (cutoff_smooth _ _ r).contDiffAt.comp p
        (((contDiff_apply ℝ (Amb n) y).contDiffAt.comp p contDiffAt_snd).norm_sq ℝ)
    have ha := angle_smooth X x Q V hV p hp
    have hg := graph_smooth X hf hu
      (fun a : P × (angleSites X x Q → Amb n) => chartConfig X x Q (V a.1) a.2) p
      (fun y _ => chartConfig_smooth X x Q V hV p hp y)
    have hs := (RCLike.ofRealCLM.contDiff.contDiffAt.comp p hrad).mul
      ((RCLike.ofRealCLM.contDiff.contDiffAt.comp p ha).mul hg)
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.norm.eventually_lt continuousAt_const hp]
      with a ha'
    rw [chartIntegrand, ite_eq_left ha']
    simp only [graphMask_empty, Function.comp_apply, RCLike.ofRealCLM_apply,
      RCLike.ofReal_mul, mul_assoc]
  · have h : ¬ ‖p.2‖ ≤ 1 / 3 := by linarith
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)] at h
    push Not at h
    obtain ⟨y, hy⟩ := h
    apply (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq
    have hc : ContinuousAt (fun a : P × (angleSites X x Q → Amb n) => ‖a.2 y‖) p :=
      ((continuous_apply y).comp continuous_snd).continuousAt.norm
    filter_upwards [continuousAt_const.eventually_lt hc hy] with a ha
    unfold chartIntegrand
    split_ifs
    · rw [radialMask_zero X x Q y ha.le, RCLike.ofReal_zero, zero_mul]
    · rfl

end SigmaModel.OrbitDomination

