module

public import SigmaModel.Proofs.Spin.WeakDivergence.Site
public import SigmaModel.Proofs.Spin.Prediction.Coordinates
public import SigmaModel.Proofs.Loc.Chords.ChartChord
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-! Site derivatives on period readouts and their scalar projections, L3593–L3596. -/

public section

open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

theorem siteDeriv_finite {G E : Type} [Fintype G] [DecidableEq G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : (G → Amb n) → E) (q : Config G n) (y : G) : spinSiteDeriv F q y ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q)‖)
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun _ => ?_
  apply ENNReal.ofReal_le_ofReal
  refine ((fderiv ℝ F (ambientConfig q)).le_opNorm _).trans ?_
  rw [Pi.norm_single]
  exact mul_le_of_le_one_right (norm_nonneg _) hv

theorem site_value_le {G E : Type} [Fintype G] [DecidableEq G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : (G → Amb n) → E) (q : Config G n) (y : G) (v : Amb n)
    (hv : ‖v‖ ≤ 1) (ht : inner ℝ (q y : Amb n) v = 0) :
    ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ (spinSiteDeriv F q y).toReal := by
  have h := ENNReal.toReal_mono (siteDeriv_finite F q y)
    (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le ht le_rfl)) :
      ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ spinSiteDeriv F q y)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h

theorem siteDeriv_le {G E : Type} [Fintype G] [DecidableEq G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : (G → Amb n) → E) (q : Config G n) (y : G) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ v : Amb n, ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
      ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ B) :
    (spinSiteDeriv F q y).toReal ≤ B := by
  rw [← ENNReal.toReal_ofReal hB]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  exact iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ENNReal.ofReal_le_ofReal (h v hv ht)

theorem cOne_diff {G E : Type} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {F : (G → Amb n) → E} (h : SpinCOne F) (q : Config G n) :
    DifferentiableAt ℝ F (ambientConfig q) := by
  obtain ⟨U, hU, hF, hq⟩ := h
  exact (hF.contDiffAt (hU.mem_nhds (hq q))).differentiableAt (by norm_num)

theorem cOne_fderiv_continuous {G E : Type} [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {F : (G → Amb n) → E} (h : SpinCOne F) :
    Continuous (fun q : Config G n => fderiv ℝ F (ambientConfig q)) := by
  obtain ⟨U, hU, hF, hq⟩ := h
  exact (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous
    LocFreeMoment.continuous_ambientConfig hq

/-- Norm of the derivative restricted to the tangent plane, using the projection of the
ambient unit ball. This representation yields continuity even when the plane varies. -/
theorem siteDeriv_eq_iSup {G E : Type} [Fintype G] [DecidableEq G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : (G → Amb n) → E) (q : Config G n) (y : G) :
    spinSiteDeriv F q y =
      ⨆ v : {v : Amb n // ‖v‖ ≤ 1},
        ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) (Pi.single y (spinProj (q y) v))‖ := by
  apply le_antisymm
  · refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
    have he : spinProj (q y : Amb n) v = v := by simp [spinProj, ht]
    exact le_iSup_of_le ⟨v,hv⟩ (by rw [he])
  · refine iSup_le fun v => ?_
    have hn := (LocChordWindow.proj_norm (q y) v).trans v.2
    have ht : inner ℝ (q y : Amb n) (spinProj (q y) v) = 0 := by
      simp [spinProj, inner_sub_right, real_inner_smul_right]
    exact le_iSup_of_le _ (le_iSup_of_le hn (le_iSup_of_le ht le_rfl))

/-- A jointly continuous derivative gives a measurable site seminorm on the joint law. -/
theorem siteDeriv_measurable {G V E : Type} [Fintype G] [DecidableEq G]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : (G → Amb n) → V → E)
    (h : Continuous (fun q : Config G n × V =>
      fderiv ℝ (fun v => F v q.2) (ambientConfig q.1))) (y : G) :
    Measurable (fun q : Config G n × V =>
      (spinSiteDeriv (fun v => F v q.2) q.1 y).toReal) := by
  have he : (fun q : Config G n × V => spinSiteDeriv (fun v => F v q.2) q.1 y) =
      fun q => ⨆ v : {v : Amb n // ‖v‖ ≤ 1}, ENNReal.ofReal
        ‖fderiv ℝ (fun z => F z q.2) (ambientConfig q.1)
          (Pi.single y (spinProj (q.1 y) v))‖ := by
    funext q
    exact siteDeriv_eq_iSup _ _ _
  refine Measurable.ennreal_toReal ?_
  rw [he]
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro v
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  apply Continuous.norm
  apply h.clm_apply
  apply (ContinuousLinearMap.single ℝ (fun _ : G => Amb n) y).continuous.comp
  unfold spinProj
  fun_prop

end SigmaModel.SpinGrouped
