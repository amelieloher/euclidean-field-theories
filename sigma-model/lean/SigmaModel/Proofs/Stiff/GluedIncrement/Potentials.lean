module

public import SigmaModel.Defs.Stiff.Glued
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# `GluedIncrement`, the frames, the site terms and the disk laws (P2:L2772–2783, L2851–2870)

A frame depending on the centre only; continuity and sign of the common site term on the disk;
the site gradient of a convex combination; second moments under a law on the disk.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped NNReal ENNReal

namespace SigmaModel.GluedIncrement

/-- P2:L2772–2774. There are frames which depend on the centre only. -/
theorem exists_spinFrame (d : ℕ) :
    ∃ fr : Amb (d+1) → Amb d → Amb (d+1), IsSpinFrame fr := by
  classical
  have key : ∀ T : Amb (d+1), ‖T‖ = 1 → ∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1),
      ∀ a, inner ℝ T (e a) = 0 := by
    intro T hT
    have hT0 : T ≠ 0 := by
      intro h
      rw [h, norm_zero] at hT
      exact zero_ne_one hT
    have : Fact (Module.finrank ℝ (Amb (d+1)) = d+1) := ⟨finrank_euclideanSpace_fin⟩
    have hrank : Module.finrank ℝ (ℝ ∙ T)ᗮ = d :=
      Submodule.finrank_orthogonal_span_singleton hT0
    let E := ((stdOrthonormalBasis ℝ (ℝ ∙ T)ᗮ).reindex (finCongr hrank)).repr.symm
    refine ⟨(ℝ ∙ T)ᗮ.subtypeₗᵢ.comp E.toLinearIsometry, fun a => ?_⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (E a).2
  refine ⟨fun T => if h : ‖T‖ = 1 then ⇑(Classical.choose (key T h)) else 0,
    fun T hT => ?_⟩
  simp only [dite_eq_left hT]
  exact ⟨⟨Classical.choose (key T hT), rfl⟩, Classical.choose_spec (key T hT)⟩

variable {ι : Type} [Fintype ι] {d : ℕ}

omit [Fintype ι] in
theorem continuous_euclidSite (x : ι) :
    Continuous (fun z : EuclidCoords ι d => euclidSite z x) := by
  unfold euclidSite
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))

theorem isOpen_diskDomain (σ : ℝ) : IsOpen (diskDomain σ : Set (EuclidCoords ι d)) := by
  have h : (diskDomain σ : Set (EuclidCoords ι d)) =
      ⋂ x, {z | ‖euclidSite z x‖ < diskRadius σ} := by
    ext z
    simp [diskDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (continuous_euclidSite x).norm continuous_const

theorem volume_diskDomain_lt_top (σ : ℝ) :
    volume (diskDomain σ : Set (EuclidCoords ι d)) < ∞ := by
  refine lt_of_le_of_lt (measure_mono (fun z hz => ?_))
    (measure_closedBall_lt_top (x := (0 : EuclidCoords ι d)) (r := diskRadius σ))
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (show 0 ≤ diskRadius σ from Real.sqrt_nonneg _)]
  intro c
  exact le_trans (PiLp.norm_apply_le (euclidSite z c.1) c.2) (hz c.1).le

/-- The chord `1 - √(1 - ‖v‖²)` stays below the wall inside the disk. -/
theorem chord_mem {σ : ℝ} (hσ : 0 < σ) (h : σ < 1/100) {v : Amb d} (hv : ‖v‖ < diskRadius σ) :
    0 ≤ 1 - Real.sqrt (1 - ‖v‖ ^ 2) ∧ 1 - Real.sqrt (1 - ‖v‖ ^ 2) < 2 * σ ^ 2 := by
  have h2 : σ ^ 2 < 1/10000 := by nlinarith
  have hpos : 0 < σ ^ 2 := by positivity
  have hrad : diskRadius σ ^ 2 = 1 - (1 - 2 * σ ^ 2) ^ 2 := by
    rw [diskRadius, Real.sq_sqrt (by nlinarith)]
  have hv2 : ‖v‖ ^ 2 < 1 - (1 - 2 * σ ^ 2) ^ 2 := by
    rw [← hrad]
    exact pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, Real.sqrt_le_one]
    nlinarith [sq_nonneg ‖v‖]
  · have h3 : 1 - 2 * σ ^ 2 < Real.sqrt (1 - ‖v‖ ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    linarith

/-- The common site term is continuous and nonnegative inside the disk. -/
theorem diskSite_regular {t : Tests} (ht : t.Valid) (hσ : t.σ < 1/100) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun v : Amb d => diskSite t b v) {v | ‖v‖ < diskRadius t.σ} ∧
      ∀ v : Amb d, ‖v‖ < diskRadius t.σ → 0 ≤ diskSite t b v := by
  obtain ⟨-, hk, hζ, -, -, -, -, -, -, -, hσ0, -, -, hδ, hwall, hmono, -, hzero, -⟩ := ht
  constructor
  · have hs : Continuous (fun v : Amb d => 1 - Real.sqrt (1 - ‖v‖ ^ 2)) := by fun_prop
    have hB : Continuous (fun v : Amb d => t.B (t.kpen * t.δ)
        (Real.sqrt (2 * (1 - Real.sqrt (1 - ‖v‖ ^ 2))))) :=
      (CompactLaws.continuous_penalty t.penProfile _).comp
        (Real.continuous_sqrt.comp (continuous_const.mul hs))
    have hW : ContinuousOn (fun v : Amb d => t.wall (1 - Real.sqrt (1 - ‖v‖ ^ 2)))
        {v | ‖v‖ < diskRadius t.σ} :=
      hwall.continuousOn.comp hs.continuousOn fun v hv => (chord_mem hσ0 hσ hv).2
    exact (continuousOn_const.mul hB.continuousOn).add (hW.div_const b)
  · intro v hv
    obtain ⟨h0, h1⟩ := chord_mem hσ0 hσ hv
    have hpos : 0 < t.σ ^ 2 := by positivity
    have hzmem : (0 : ℝ) ∈ Set.Iio (2 * t.σ ^ 2) := by
      rw [Set.mem_Iio]
      positivity
    have hw : 0 ≤ t.wall (1 - Real.sqrt (1 - ‖v‖ ^ 2)) := by
      have h := hmono hzmem h1 h0
      rwa [hzero 0 (by positivity)] at h
    exact add_nonneg (mul_nonneg hζ.le (Compact.penalty_nonneg t (mul_pos hk hδ)))
      (div_nonneg hw hb.le)

/-- The site gradient of a combination of two potentials. -/
theorem norm_siteGrad_combo {f h : EuclidCoords ι d → ℝ} {z : EuclidCoords ι d} [DecidableEq ι]
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) {w M : ℝ} (hw : 0 ≤ w)
    (hw1 : w ≤ 1) (x : ι) (hfM : ‖euclidSite (euclidGrad f z) x‖ ≤ M)
    (hhM : ‖euclidSite (euclidGrad h z) x‖ ≤ M) :
    ‖euclidSite (euclidGrad (fun z => (1-w) * f z + w * h z) z) x‖ ≤ M := by
  have e : euclidSite (euclidGrad (fun z => (1-w) * f z + w * h z) z) x =
      (1-w) • euclidSite (euclidGrad f z) x + w • euclidSite (euclidGrad h z) x := by
    have hd : fderiv ℝ (fun z => (1-w) * f z + w * h z) z =
        (1-w) • fderiv ℝ f z + w • fderiv ℝ h z :=
      ((hf.hasFDerivAt.const_mul (1-w)).add (hh.hasFDerivAt.const_mul w)).fderiv
    ext a
    simp [euclidSite, euclidGrad, Bg.coordDeriv, hd]
  have h1 : 0 ≤ 1 - w := by linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hw]
  have := mul_le_mul_of_nonneg_left hfM h1
  have := mul_le_mul_of_nonneg_left hhM hw
  linarith

/-- The site gradient of a difference of two potentials. -/
theorem norm_siteGrad_sub_le {f h : EuclidCoords ι d → ℝ} {z : EuclidCoords ι d} [DecidableEq ι]
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) (x : ι) :
    ‖euclidSite (euclidGrad (fun z => f z - h z) z) x‖ ≤
      ‖euclidSite (euclidGrad f z) x‖ + ‖euclidSite (euclidGrad h z) x‖ := by
  have e : euclidSite (euclidGrad (fun z => f z - h z) z) x =
      euclidSite (euclidGrad f z) x - euclidSite (euclidGrad h z) x := by
    have hd : fderiv ℝ (fun z => f z - h z) z = fderiv ℝ f z - fderiv ℝ h z :=
      (hf.hasFDerivAt.sub hh.hasFDerivAt).fderiv
    ext a
    simp [euclidSite, euclidGrad, Bg.coordDeriv, hd]
  rw [e]
  exact norm_sub_le _ _

/-- A second moment of a site gradient under a probability law on the disk is bounded by its
supremum there. -/
theorem euclidLp_siteGrad_le [DecidableEq ι] {σ b M : ℝ} {W f : EuclidCoords ι d → ℝ}
    [IsProbabilityMeasure (diskLaw σ b W)] (hM : 0 ≤ M) (x : ι)
    (hf : ∀ z ∈ diskDomain σ, ‖euclidSite (euclidGrad f z) x‖ ≤ M) :
    euclidLp (diskLaw σ b W) 2 (fun z => euclidSite (euclidGrad f z) x) ≤ M := by
  have hm : Measurable (fun z => euclidSite (euclidGrad f z) x) := by
    unfold euclidSite euclidGrad Bg.coordDeriv
    exact (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun a => measurable_fderiv_apply_const ℝ f _)
  have hac : diskLaw σ b W ≪ volume.restrict (diskDomain σ) :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hae : ∀ᵐ z ∂diskLaw σ b W, ‖euclidSite (euclidGrad f z) x‖ ≤ M := by
    refine hac.ae_le ?_
    filter_upwards [ae_restrict_mem (isOpen_diskDomain σ).measurableSet] with z hz
    exact hf z hz
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable hae).trans ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

end SigmaModel.GluedIncrement
