module

public import SigmaModel.Proofs.FieldLimit.Coupling.GramControl
public import SigmaModel.Proofs.FieldLimit.Coupling.SmoothMesh
import all SigmaModel.Proofs.FieldLimit.Coupling.GradientNorm
import all SigmaModel.Proofs.FieldLimit.Coupling.SmoothMesh
import all SigmaModel.Proofs.FieldLimit.Coupling.ConditionalBracket
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability and integrability of the stopped smooth bracket, L8205–L8234. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SigmaModel.FieldCouplingProof

variable {R n d : ℕ} [NeZero R]

theorem measurable_scaled_path {Ω : Type} [MeasurableSpace Ω]
    (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : ∀ t, Measurable (q t)) (hcont : ∀ o, Continuous (fun t => q t o)) (θ : ℝ) :
    Measurable (fun z : ℝ × Ω => q ((θ * z.1).toNNReal) z.2) := by
  have hm : Measurable (Function.uncurry q) :=
    measurable_uncurry_of_continuous_of_measurable hcont hq
  exact hm.comp ((continuous_real_toNNReal.measurable.comp
    (measurable_const.mul measurable_fst)).prodMk measurable_snd)

/-- A jointly smooth ambient test has continuous tangent derivatives on the
time-configuration product. -/
theorem continuous_timed_gradient (G : ℝ × (Site R R → Amb n) → Amb d)
    (hG : ContDiff ℝ 1 G) (i : Fin d) (a : Site R R × Fin n) :
    Continuous (fun p : ℝ × Config (Site R R) n =>
      fieldGradient (fun w => G (p.1, w) i) p.2 (fun _ => a)) := by
  let H : ℝ × (Site R R → Amb n) → ℝ := fun p => G p i
  have hH : ContDiff ℝ 1 H :=
    (EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hG
  have hq : Continuous (ambient : Config (Site R R) n → (Site R R → Amb n)) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hframe : Continuous (fun q : Config (Site R R) n => FormCalc.frame q a) := by
    unfold FormCalc.frame FormCalc.ambFrame tang
    apply continuous_pi
    intro x
    by_cases hx : x = a.1
    · subst x
      simp only [Pi.single_eq_same]
      have hp : Continuous (fun q : Config (Site R R) n => ambient q a.1) :=
        (continuous_apply a.1).comp hq
      have hip : Continuous (fun q : Config (Site R R) n =>
          inner ℝ (ambient q a.1) (basisVec a.2)) :=
        hp.inner continuous_const
      exact continuous_const.sub (hip.smul hp)
    · simp [Pi.single, hx]
      exact continuous_const
  have hder (t : ℝ) (v : Site R R → Amb n) :
      fderiv ℝ (fun w => H (t, w)) v =
        (fderiv ℝ H (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ (Site R R → Amb n)) := by
    have hh : HasFDerivAt (fun w : Site R R → Amb n => (t, w))
        (ContinuousLinearMap.inr ℝ ℝ (Site R R → Amb n)) v :=
      (hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)
    exact ((hH.differentiable (by norm_num) _).hasFDerivAt.comp v hh).fderiv
  change Continuous (fun p : ℝ × Config (Site R R) n =>
    fderiv ℝ (fun w => H (p.1, w)) (ambient p.2) (FormCalc.frame p.2 a))
  simp_rw [hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hc := (hH.continuous_fderiv (by norm_num)).comp
    (continuous_fst.prodMk (hq.comp continuous_snd))
  have hf : Continuous (fun p : ℝ × Config (Site R R) n =>
      ((0 : ℝ), FormCalc.frame p.2 a)) := continuous_const.prodMk (hframe.comp continuous_snd)
  exact hc.clm_apply hf

/-- The unstopped bracket integrand is continuous on the time and spin
variables. -/
theorem continuous_timed_gram (θ : ℝ) (G : ℝ × (Site R R → Amb n) → Amb d)
    (hG : ContDiff ℝ 1 G) (i j : Fin d) :
    Continuous (fun p : ℝ × Config (Site R R) n =>
      2 * θ * ∑ x : Site R R, ∑ a : Fin n,
        fieldGradient (fun w => G (p.1, w) i) p.2 (fun _ => (x, a)) *
        fieldGradient (fun w => G (p.1, w) j) p.2 (fun _ => (x, a))) := by
  apply continuous_const.mul
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ =>
    (continuous_timed_gradient G hG i (x, a)).mul (continuous_timed_gradient G hG j (x, a))

/-- The continuous matrix on the time and configuration space before stopping. -/
noncomputable def timedGram (θ : ℝ) (G : ℝ × (Site R R → Amb n) → Amb d)
    (p : ℝ × Config (Site R R) n) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => 2 * θ * ∑ x : Site R R, ∑ a : Fin n,
    fieldGradient (fun w => G (p.1, w) i) p.2 (fun _ => (x, a)) *
    fieldGradient (fun w => G (p.1, w) j) p.2 (fun _ => (x, a))

theorem measurable_stoppedBracket {Ω : Type} [MeasurableSpace Ω]
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : ∀ t, Measurable (q t))
    (hcont : ∀ o, Continuous (fun t => q t o)) (θ : ℝ) (τ : Fin d → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb d) (hG : ContDiff ℝ 1 G) :
    Measurable (fun z : ℝ × Ω => stoppedBracket θ τ G q z.1 z.2) := by
  let X := fun z : ℝ × Ω => (z.1, q ((θ * z.1).toNNReal) z.2)
  have hX : Measurable X := measurable_fst.prodMk (measurable_scaled_path q hq hcont θ)
  apply Matrix.measurable_iff.mpr
  intro i j
  change Measurable (fun z : ℝ × Ω =>
    if z.1 ≤ min (τ i) (τ j) then timedGram θ G (X z) i j else 0)
  have hc : Continuous (fun p => timedGram θ G p i j) := continuous_timed_gram θ G hG i j
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (hc.measurable.comp hX) measurable_const

private theorem stoppedBracket_le_gram {Ω : Type} (q : ℝ≥0 → Ω → Config (Site R R) n)
    (θ : ℝ) (τ : Fin d → ℝ) (G : ℝ × (Site R R → Amb n) → Amb d) (t : ℝ) (o : Ω) :
    Bg.completionHS (stoppedBracket θ τ G q t o) ≤
      Bg.completionHS (timedGram θ G (t, q ((θ * t).toNNReal) o)) := by
  unfold Bg.completionHS
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (if t ≤ min (τ i) (τ j) then timedGram θ G (t, q ((θ * t).toNNReal) o) i j
    else 0) ^ 2 ≤ _
  split
  · rfl
  · simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

/-- A uniform finite bound on the smooth stopped bracket over a compact window. -/
theorem stoppedBracket_bound {Ω : Type} (q : ℝ≥0 → Ω → Config (Site R R) n)
    (θ T : ℝ) (τ : Fin d → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb d) (hG : ContDiff ℝ 1 G) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ o, ‖completionPack (stoppedBracket θ τ G q t o)‖ ≤ C := by
  have hpack : Continuous (completionPack ∘ timedGram θ G) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun ij => continuous_timed_gram θ G hG ij.1 ij.2
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ :
    IsCompact (Icc 0 T ×ˢ (univ : Set (Config (Site R R) n)))).exists_bound_of_continuousOn
      hpack.continuousOn
  refine ⟨C, fun t ht o => ?_⟩
  rw [norm_completionPack]
  have h := hC (t, q ((θ * t).toNNReal) o) ⟨ht, mem_univ _⟩
  simp only [Function.comp_apply, norm_completionPack] at h
  exact (stoppedBracket_le_gram q θ τ G t o).trans h

/-- The stopped bracket is integrable on the product of a finite time
window and the path law. -/
theorem stoppedBracket_integrable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : ∀ t, Measurable (q t)) (hcont : ∀ o, Continuous (fun t => q t o))
    (θ T : ℝ) (τ : Fin d → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb d) (hG : ContDiff ℝ 1 G) :
    Integrable (fun z : ℝ × Ω => completionPack (stoppedBracket θ τ G q z.1 z.2))
      ((volume.restrict (Icc 0 T)).prod P) := by
  obtain ⟨C, hC⟩ := stoppedBracket_bound q θ T τ G hG
  have hm := measurable_stoppedBracket q hq hcont θ τ G hG
  have : IsFiniteMeasure (volume.restrict (Icc 0 T) : Measure ℝ) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  apply (integrable_const C).mono' (completionPack_measurable.comp hm).aestronglyMeasurable
  have htime : ∀ᵐ z ∂((volume.restrict (Icc 0 T)).prod P : Measure (ℝ × Ω)),
      z.1 ∈ Icc 0 T := by
    have h := ae_restrict_mem (μ := (volume : Measure ℝ).prod P)
      (s := Icc 0 T ×ˢ univ) (measurableSet_Icc.prod MeasurableSet.univ)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h.mono fun z hz => hz.1
  filter_upwards [htime] with z hz
  exact hC z.1 hz z.2

end SigmaModel.FieldCouplingProof
