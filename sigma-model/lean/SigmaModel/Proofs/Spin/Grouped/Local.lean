module

public import SigmaModel.Proofs.Spin.Grouped.History
public import SigmaModel.Proofs.Spin.Grouped.Readout
public import SigmaModel.Proofs.Spin.Grouped.Projection
public import SigmaModel.Proofs.Spin.Grouped.Parent

/-! Scalar fields and derivatives on the full future of a prediction step, L3593–L3596. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

noncomputable section

/-- The local tensor data with the weak identities in the actual conditional law. -/
structure LocalData (G V : Type) [Fintype G] [MeasurableSpace V] (n l : ℕ) where
  F : (G → Amb n) → Tensor n l
  Q : V → Tensor n l
  U : Config G n × V → SpinTensorField G n l
  err : Config G n × V → Tensor n l

variable {G V : Type} [Fintype G] [DecidableEq G] [TopologicalSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {n l : ℕ}

@[expose] def LocalData.defect (D : LocalData G V n l) (q : (G → Amb n) × V) :=
  D.F q.1 - D.Q q.2

/-- The regularity and norm bounds on a local field and on a reference projection. -/
structure LocalBounds (D : LocalData G V n l) (μ : Measure (Config G n × V))
    (π : V → Measure (Config G n)) (p : ℝ≥0) (Z : V → Tensor n l)
    (u d u₀ d₀ : G → ℝ) (e : ℝ) : Prop where
  cOne : SpinCOne D.F
  value : Continuous D.Q
  field : StronglyMeasurable D.U
  weak : ∀ v j, SpinWeakDivergence (π v) (fun q y => D.U (q,v) y j)
    (fun q => D.defect (ambientConfig q,v) j - D.err (q,v) j)
  error : SpinLpLe μ p D.err e
  pointField : ∀ q y j, ‖D.U q y j‖ ≤ u y
  pointDeriv : ∀ q : Config G n, ∀ y v, ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
    ‖fderiv ℝ D.F (ambientConfig q) (Pi.single y v)‖ ≤ d y
  axisField : ∀ y, SpinLpLe μ p (fun q => spinFieldProject (D.U q) (Z q.2) y) (u₀ y)
  axisDeriv : ∀ y, SpinLpLe μ p
    (fun q => (spinSiteDeriv (fun v => inner ℝ (D.F v) (Z q.2)) q.1 y).toReal) (d₀ y)

theorem lp_scale_abs {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} {f : Ω → E} {B : ℝ} (a : ℝ)
    (h : SpinLpLe μ p f B) : SpinLpLe μ p (a • f) (|a| * B) := by
  refine ⟨h.1.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right h.2 _

theorem scalar_site_scale {F : (G → Amb n) → ℝ} (hF : SpinCOne F)
    (q : Config G n) (y : G) (a : ℝ) :
    (spinSiteDeriv (fun v => a * F v) q y).toReal =
      |a| * (spinSiteDeriv F q y).toReal := by
  have he : fderiv ℝ (fun v => a * F v) (ambientConfig q) =
      a • fderiv ℝ F (ambientConfig q) := by
    exact ((cOne_diff hF q).hasFDerivAt.const_smul a).fderiv
  unfold spinSiteDeriv
  simp_rw [he, smul_apply, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.mul_iSup]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- All the scalar energy hypotheses for the projected weighted defect. -/
theorem local_project [CompactSpace V] (D : LocalData G V n l) (μ : Measure (Config G n × V))
    [IsProbabilityMeasure μ] (π : V → Measure (Config G n)) (p : ℝ≥0) (hp : 1 ≤ p)
    (Z E : V → Tensor n l) (hE : Continuous E) (hunit : ∀ v, ‖E v‖ ≤ 1)
    (u d u₀ d₀ : G → ℝ) (e t a : ℝ) (_he : 0 ≤ e) (ht : 0 ≤ t)
    (hn : ∀ y, 0 ≤ u y ∧ 0 ≤ d y ∧ 0 ≤ u₀ y ∧ 0 ≤ d₀ y)
    (hD : LocalBounds D μ π p Z u d u₀ d₀ e)
    (hEZ : SpinLpLe μ p (fun q => E q.2 - Z q.2) t) :
    let F := fun q v => a * inner ℝ (D.defect (q,v)) (E v)
    let U := fun q y => a • spinFieldProject (D.U q) (E q.2) y
    let err := fun q => a * inner ℝ (D.err q) (E q.2)
    (∀ v, SpinCOne (fun q => F q v)) ∧
    Continuous (fun q : Config G n × V => fderiv ℝ (fun v => F v q.2) (ambientConfig q.1)) ∧
    MemLp (fun q : Config G n × V => F (ambientConfig q.1) q.2) (p : ℝ≥0∞) μ ∧
    StronglyMeasurable U ∧
    (∀ v, SpinWeakDivergence (π v) (fun q => U (q,v))
      (fun q => F (ambientConfig q) v - err (q,v))) ∧
    SpinLpLe μ p err (|a| * e) ∧
    ∀ y, SpinLpLe μ p (fun q => U q y)
      (|a| * (u₀ y + Fintype.card (Fin l → Fin n) * u y * t)) ∧
      SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => F v q.2) q.1 y).toReal)
        (|a| * (d₀ y + d y * t)) := by
  intro F U err
  have hpF (v : V) := project_cOne D.F hD.cOne (D.Q v) (E v)
  have hder (q : Config G n × V) :
      fderiv ℝ (fun v => F v q.2) (ambientConfig q.1) =
      a • fderiv ℝ (fun v => inner ℝ (D.F v - D.Q q.2) (E q.2)) (ambientConfig q.1) :=
    ((cOne_diff (hpF q.2) q.1).hasFDerivAt.const_smul a).fderiv
  have hE' : StronglyMeasurable (E ∘ Prod.snd : Config G n × V → Tensor n l) :=
    (hE.comp continuous_snd).stronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨S,hS,hF,hq⟩ := hpF v
    exact ⟨S,hS,contDiffOn_const.mul hF,hq⟩
  · simp_rw [hder]
    exact (project_continuous_derivative D.F hD.cOne D.Q E hE).const_smul a
  · have hc := SpinPredictionBounds.continuous_config hD.cOne
    have hF' : Continuous (fun q : Config G n × V => F (ambientConfig q.1) q.2) :=
      continuous_const.mul (((hc.comp continuous_fst).sub (hD.value.comp continuous_snd)).inner
        (hE.comp continuous_snd))
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF'.continuousOn
    exact MemLp.of_bound hF'.aestronglyMeasurable C (ae_of_all _ fun q => hC q (Set.mem_univ q))
  · have hme := project_field_measurable D.U (E ∘ Prod.snd) hD.field hE'
    exact hme.const_smul a
  · intro v
    have h := (project_weak (fun q => D.defect (ambientConfig q,v))
      (fun q => D.err (q,v)) (fun q => D.U (q,v)) (E v) (hD.weak v)).smul a
    convert h using 1
    ext q
    simp only [F,err,mul_sub]
  · refine lp_mono ?_ (SpinPredictionBounds.lp_scale (abs_nonneg a) (lp_norm hD.error)) ?_
    · exact (hD.error.1.inner hE').const_mul _
    · intro q
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hunit _))) (abs_nonneg _)
  · intro y
    refine ⟨lp_scale_abs a (projected_field_lp hp D.U (E ∘ Prod.snd) (Z ∘ Prod.snd)
      hD.field hE' y _ _ _ (hn y).1 ht (hn y).2.2.1 (fun q j => hD.pointField q y j)
      (hD.axisField y) hEZ), ?_⟩
    have hd := projected_derivative_lp hp D.F hD.cOne D.Q E Z hE y _ _ _
      (hn y).2.1 ht (hn y).2.2.2 (fun q => hD.pointDeriv q y) (hD.axisDeriv y) hEZ
    have heq : (fun q : Config G n × V =>
        (spinSiteDeriv (fun v => F v q.2) q.1 y).toReal) =
      |a| • (fun q => (spinSiteDeriv (fun v => inner ℝ (D.F v - D.Q q.2) (E q.2))
        q.1 y).toReal) := by
      funext q
      exact scalar_site_scale (hpF q.2) q.1 y a
    rw [heq]
    exact SpinPredictionBounds.lp_scale (abs_nonneg _) hd

end

end SigmaModel.SpinGrouped
