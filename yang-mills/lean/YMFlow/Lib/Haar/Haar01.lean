module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Misc.Misc02

/-!
# YMFlow.Lib.Haar.Haar01

Library subject `Haar`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.CondLaw.Basic`
- `YMFlow.M1.Proofs.F2_5.Basic`
- `YMFlow.M1.Proofs.Hinv.Group`
- `YMFlow.M1.Proofs.Joint.Noise`
- `YMFlow.M1.Proofs.Marginal.Cond`
- `YMFlow.M1.Proofs.Pointwise.Density`
- `YMFlow.M1.Proofs.Symbols.Change`
- `YMFlow.M2.Proofs.LaplaceAsymp.Tree.Haar`
- `YMFlow.M1.Proofs.Pointwise.Law`
- `YMFlow.M1.Proofs.Symbols.Wave`
- `YMFlow.M1.Proofs.Stability.Conj`
- `YMFlow.M1.Proofs.Taylor.Haar`
- `YMFlow.M1.Proofs.SU.Haar`
- `YMFlow.M2.Proofs.BypartsP.GaugeH`
- `YMFlow.M1.Proofs.Km.Closed`
- `YMFlow.M1.Proofs.Symbols.ConjKernel`
- `YMFlow.M1.Proofs.Symbols.ConjBound`
- `YMFlow.M1.Proofs.SiteRP.Rho`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

instance instProbHaarSU : IsProbabilityMeasure (haarSU N) := isProbabilityMeasure_haarSU N

instance instProbHaarField : IsProbabilityMeasure (haarField (N := N) L) :=
  isProbabilityMeasure_haarField N L

theorem haarField_map_lr {ι : Type} [Fintype ι]
    (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (a b : ι → SU N) :
    (Measure.pi fun _ : ι => haarSU N).map (fun U e => a e * U e * b e) =
      Measure.pi fun _ : ι => haarSU N := by
  haveI := isProbabilityMeasure_haarSU N
  have h : ∀ e, MeasurePreserving (fun v : SU N => a e * v * b e) (haarSU N) (haarSU N) :=
    fun e => by
      refine ⟨by fun_prop, ?_⟩
      have : (fun v : SU N => a e * v * b e) = (fun v => v * b e) ∘ (fun v => a e * v) := rfl
      rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), hl, hr]
  exact (measurePreserving_pi (fun _ => haarSU N) (fun _ => haarSU N) h).map_eq

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Measure
variable (N : ℕ)

instance haarSU_isHaar : (haarSU N).IsHaarMeasure := by
  unfold haarSU; infer_instance

theorem eq_haar_of_leftInv (ν : Measure (SU N)) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (h : ν Set.univ = 1) : ν = haarSU N := by
  haveI := isProbabilityMeasure_haarSU N
  have := haarMeasure_unique ν (⊤ : TopologicalSpace.PositiveCompacts (SU N))
  rw [this]
  have h1 : ν ((⊤ : TopologicalSpace.PositiveCompacts (SU N)) : Set (SU N)) = 1 := h
  rw [h1, one_smul]; rfl

theorem map_mul_right_haar (g : SU N) : (haarSU N).map (· * g) = haarSU N := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsMulLeftInvariant ((haarSU N).map (· * g)) := inferInstance
  apply eq_haar_of_leftInv
  rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
  simp

theorem inv_haar : (haarSU N).map (·⁻¹) = haarSU N := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsMulRightInvariant (haarSU N) := ⟨map_mul_right_haar N⟩
  have : (haarSU N).inv = haarSU N := by
    apply eq_haar_of_leftInv
    rw [Measure.inv_def, Measure.map_apply measurable_inv MeasurableSet.univ]
    simp
  rwa [Measure.inv_def] at this

theorem invStmt : _root_.YMFlow.Facts.Haar.InvStmt N :=
  ⟨fun g => map_mul_left_eq_self _ g, map_mul_right_haar N, inv_haar N⟩

theorem posStmt : _root_.YMFlow.Facts.Haar.PosStmt N := by
  intro I _
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsOpenPosMeasure (haarSU N) := inferInstance
  haveI : IsOpenPosMeasure (Measure.pi fun _ : I => haarSU N) := inferInstance
  refine ⟨inferInstance, fun ρ₁ ρ₂ h₁ h₂ n₁ n₂ h => ?_⟩
  have hm₁ : Measurable fun U => ENNReal.ofReal (ρ₁ U) := ENNReal.measurable_ofReal.comp h₁.measurable
  have hm₂ : Measurable fun U => ENNReal.ofReal (ρ₂ U) := ENNReal.measurable_ofReal.comp h₂.measurable
  have hae := (withDensity_eq_iff_of_sigmaFinite hm₁.aemeasurable hm₂.aemeasurable).mp h
  have hae' : ρ₁ =ᵐ[Measure.pi fun _ : I => haarSU N] ρ₂ := by
    filter_upwards [hae] with U hU
    have := congrArg ENNReal.toReal hU
    rwa [ENNReal.toReal_ofReal (n₁ U), ENNReal.toReal_ofReal (n₂ U)] at this
  exact Measure.eq_of_ae_eq hae' h₁ h₂

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem rho_conj (a v : SU N) : YMFlow.rho (a * v * a⁻¹) = YMFlow.rho v := by
  unfold YMFlow.rho
  have h1 : ((a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) * (a : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    have := congrArg (fun x : SU N => (x : Matrix (Fin N) (Fin N) ℂ)) (inv_mul_cancel a)
    exact this
  have : ((a * v * a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ).trace =
      (v : Matrix (Fin N) (Fin N) ℂ).trace := by
    have e : ((a * v * a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) =
        (a : Matrix (Fin N) (Fin N) ℂ) * (v : Matrix (Fin N) (Fin N) ℂ) *
          ((a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [this]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

theorem noiseDensity (N : ℕ) : _root_.YMFlow.Joint.NoiseDensity N := by
  intro γ
  haveI := isProbabilityMeasure_haarSU N
  set f : SU N → ℝ := fun V => Real.exp (-γ * YMFlow.rho V) with hf
  have hb : ∀ V, Real.exp (-(|γ| * 2)) ≤ f V ∧ f V ≤ Real.exp (|γ| * 2) := by
    intro V
    have hb : |(-γ) * YMFlow.rho V| ≤ |γ| * 2 := by
      obtain ⟨h0, h2⟩ := rho_mem_Icc V
      rw [abs_mul, abs_neg, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).1]),
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).2])⟩
  have hfc : Continuous f := (Real.continuous_exp.comp (continuous_const.mul (continuous_rho N)))
  have hfi : Integrable f (haarSU N) :=
    Integrable.of_bound hfc.aestronglyMeasurable (Real.exp (|γ| * 2))
      (ae_of_all _ fun V => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (hb V).2)
  have hpos : 0 < ∫ V, f V ∂haarSU N := by
    have h1 : ∫ _V, Real.exp (-(|γ| * 2)) ∂haarSU N ≤ ∫ V, f V ∂haarSU N :=
      integral_mono (integrable_const _) hfi fun V => (hb V).1
    have h2 : ∫ _V : SU N, Real.exp (-(|γ| * 2)) ∂haarSU N = Real.exp (-(|γ| * 2)) := by simp
    rw [h2] at h1
    exact lt_of_lt_of_le (Real.exp_pos _) h1
  refine ⟨hpos, ?_⟩
  have hl : ∫⁻ V, ENNReal.ofReal (f V) ∂haarSU N = ENNReal.ofReal (∫ V, f V ∂haarSU N) :=
    (ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun V => (Real.exp_pos _).le)).symm
  have hm : Measurable fun V => ENNReal.ofReal (f V) := ENNReal.measurable_ofReal.comp hfc.measurable
  unfold noiseLaw
  simp only
  rw [hl]
  have e : (fun V => ENNReal.ofReal ((∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N)⁻¹ *
      Real.exp (-γ * YMFlow.rho V))) =
      (ENNReal.ofReal (∫ V, f V ∂haarSU N))⁻¹ • fun V => ENNReal.ofReal (f V) := by
    funext V
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos]
    rfl
  rw [e, withDensity_smul _ hm]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Filter Topology
open YMFlow YMFlow.Marginal YMFlow.InfVol
variable {N : ℕ}

instance instProbHaarY (Y : Finset (Link ℤ)) : IsProbabilityMeasure (haarY N Y) := by
  haveI := isProbabilityMeasure_haarSU N
  unfold haarY; infer_instance

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- `∫⁻ ofReal f = ofReal ∫ f` for a bounded nonnegative measurable `f` on a probability space. -/
theorem lintegral_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ x, f x ≤ B) : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  symm
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall h0)
  exact Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hB x)

/-- The product of the measures with density `w` is the product measure with density `∏ w`. -/
theorem pi_withDensity_haar {ι : Type} [Fintype ι] [DecidableEq ι] {w : SU N → ℝ}
    (hw : Measurable w) (hw0 : ∀ V, 0 ≤ w V) {B : ℝ} (hB : ∀ V, w V ≤ B) :
    Measure.pi (fun _ : ι => (haarSU N).withDensity fun V => ENNReal.ofReal (w V)) =
      (Measure.pi fun _ : ι => haarSU N).withDensity fun x => ∏ i, ENNReal.ofReal (w (x i)) := by
  haveI := isProbabilityMeasure_haarSU N
  have key : ∀ t : Set (SU N), MeasurableSet t →
      ((haarSU N).withDensity fun V => ENNReal.ofReal (w V)) t =
        ENNReal.ofReal (∫ V, t.indicator w V ∂haarSU N) := by
    intro t ht
    rw [withDensity_apply _ ht, ← lintegral_indicator ht]
    have : ∀ V, t.indicator (fun V => ENNReal.ofReal (w V)) V =
        ENNReal.ofReal (t.indicator w V) := fun V => by
      by_cases h : V ∈ t <;> simp [h]
    simp_rw [this]
    exact lintegral_ofReal_eq (hw.indicator ht) (fun V => Set.indicator_nonneg (fun V _ => hw0 V) V)
      (B := max B 0) (fun V => by
        by_cases h : V ∈ t
        · simpa [h] using (hB V).trans (le_max_left _ _)
        · simp [h])
  have hfin : IsFiniteMeasure ((haarSU N).withDensity fun V => ENNReal.ofReal (w V)) := by
    refine ⟨?_⟩
    rw [key _ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e1 : ∀ x : ι → SU N, (Set.pi Set.univ s).indicator
      (fun x : ι → SU N => ∏ i, ENNReal.ofReal (w (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator w (x i)) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Set.indicator_nonneg (fun V _ => hw0 V) _)]
    by_cases h : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem h]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : x i ∈ s i := h i (Set.mem_univ i)
      simp [this]
    · rw [Set.indicator_of_notMem h]
      have : ∃ i, x i ∉ s i := by
        by_contra hc
        push Not at hc
        exact h fun i _ => hc i
      obtain ⟨i, hi⟩ := this
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  simp_rw [e1]
  have hmeas : Measurable fun x : ι → SU N => ∏ i, (s i).indicator w (x i) :=
    Finset.measurable_prod _ fun i _ => (hw.indicator (hs i)).comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure (Measure.pi fun _ : ι => haarSU N) := inferInstance
  rw [lintegral_ofReal_eq hmeas (fun x => Finset.prod_nonneg fun i _ =>
    Set.indicator_nonneg (fun V _ => hw0 V) _) (B := (max B 0) ^ Fintype.card ι) (fun x => ?_)]
  · rw [integral_fintype_prod_eq_prod (f := fun i V => (s i).indicator w V),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun V =>
        Set.indicator_nonneg (fun V _ => hw0 V) _)]
    exact Finset.prod_congr rfl fun i _ => (key (s i) (hs i)).symm
  · calc ∏ i, (s i).indicator w (x i) ≤ ∏ _i : ι, max B 0 :=
          Finset.prod_le_prod (fun i _ => Set.indicator_nonneg (fun V _ => hw0 V) _)
            (fun i _ => by
              by_cases h : x i ∈ s i
              · simpa [h] using (hB (x i)).trans (le_max_left _ _)
              · simp [h])
      _ = (max B 0) ^ Fintype.card ι := by simp

/-- Right invariance of the product Haar measure under the right multiplication of a field. -/
theorem lintegral_rightMul (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) {L : ℕ+}
    (Q : Field (Torus L) (SU N)) {g : Field (Torus L) (SU N) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ζ, g (fun e => ζ e * Q e) ∂haarField L = ∫⁻ V, g V ∂haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  have hmp : MeasurePreserving (fun (ζ : Field (Torus L) (SU N)) e => ζ e * Q e)
      (haarField L) (haarField L) :=
    measurePreserving_pi (fun _ => haarSU N) (fun _ => haarSU N)
      (f := fun e V => V * Q e) (fun e => ⟨(continuous_mul_const (Q e)).measurable, hR (Q e)⟩)
  exact hmp.lintegral_comp hg

/-- The integrand `∏_e w(V_e Q_e⁻¹)` of the density in `ℝ≥0∞`. -/
def blkA {Lc Lf : ℕ+} (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (w : SU N → ℝ) (V : Field (Torus Lc) (SU N)) (x : Field (Torus Lf) (SU N) × Ω Lc) : ℝ≥0∞ :=
  ∏ e, ENNReal.ofReal (w (V e * (Q x.1 x.2 e)⁻¹))

theorem measurable_blkA {Lc Lf : ℕ+}
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) {w : SU N → ℝ}
    (hwm : Measurable w) :
    Measurable fun p : Field (Torus Lc) (SU N) × (Field (Torus Lf) (SU N) × Ω Lc) =>
      blkA Q w p.1 p.2 := by
  refine Finset.measurable_prod _ fun e _ => ENNReal.measurable_ofReal.comp (hwm.comp ?_)
  have h1 : Measurable fun p : Field (Torus Lc) (SU N) × (Field (Torus Lf) (SU N) × Ω Lc) =>
      p.1 e := (measurable_pi_apply e).comp measurable_fst
  have h2 : Measurable fun p : Field (Torus Lc) (SU N) × (Field (Torus Lf) (SU N) × Ω Lc) =>
      Q p.2.1 p.2.2 e := (measurable_pi_apply e).comp (hQ.comp measurable_snd)
  exact h1.mul h2.inv

theorem measurable_blkA' {Lc Lf : ℕ+}
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) {w : SU N → ℝ}
    (hwm : Measurable w) :
    Measurable fun p : (Field (Torus Lf) (SU N) × Ω Lc) × Field (Torus Lc) (SU N) =>
      blkA Q w p.2 p.1 := by
  refine Finset.measurable_prod _ fun e _ => ENNReal.measurable_ofReal.comp (hwm.comp ?_)
  have h1 : Measurable fun p : (Field (Torus Lf) (SU N) × Ω Lc) × Field (Torus Lc) (SU N) =>
      p.2 e := (measurable_pi_apply e).comp measurable_snd
  have h2 : Measurable fun p : (Field (Torus Lf) (SU N) × Ω Lc) × Field (Torus Lc) (SU N) =>
      Q p.1.1 p.1.2 e := (measurable_pi_apply e).comp (hQ.comp measurable_fst)
  exact h1.mul h2.inv

theorem measurable_blkA_right {Lc Lf : ℕ+}
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) {w : SU N → ℝ}
    (hwm : Measurable w) (V : Field (Torus Lc) (SU N)) :
    Measurable fun x : Field (Torus Lf) (SU N) × Ω Lc => blkA Q w V x := by
  refine Finset.measurable_prod _ fun e _ => ENNReal.measurable_ofReal.comp (hwm.comp ?_)
  exact measurable_const.mul ((measurable_pi_apply e).comp hQ).inv

theorem measurable_blkA_left {Lc Lf : ℕ+}
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N)) {w : SU N → ℝ}
    (hwm : Measurable w) (x : Field (Torus Lf) (SU N) × Ω Lc) :
    Measurable fun V : Field (Torus Lc) (SU N) => blkA Q w V x := by
  refine Finset.measurable_prod _ fun e _ => ENNReal.measurable_ofReal.comp (hwm.comp ?_)
  exact (measurable_pi_apply e).mul_const _

/-- The density of the block average with respect to Haar measure (note:1197): the law of
`ζ_e Q_e(U, ω)` has the density `E ∏_e c⁻¹ exp(-γ ρ(V_e Q_e⁻¹))`. -/
theorem blockLaw_density (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (hND : Joint.NoiseDensity N) {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) (γ : ℝ)
    (μ : Measure (Field (Torus Lf) (SU N))) [IsProbabilityMeasure μ] :
    blockLaw h Q hQ γ μ = (haarField Lc).withDensity fun V =>
      ∫⁻ x : Field (Torus Lf) (SU N) × Ω Lc, ∏ e, ENNReal.ofReal
        ((∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N)⁻¹ * Real.exp (-γ * YMFlow.rho (V e * (Q x.1 x.2 e)⁻¹)))
        ∂(μ.prod (omegaLaw Lc)) := by
  haveI := isProbabilityMeasure_haarSU N
  haveI := isProbabilityMeasure_haarField N Lc
  obtain ⟨hc, hnd⟩ := hND γ
  set c := ∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N with hcdef
  set w : SU N → ℝ := fun V => c⁻¹ * Real.exp (-γ * YMFlow.rho V) with hw
  have hrho : Measurable (YMFlow.rho : SU N → ℝ) := (continuous_rho N).measurable
  have hwm : Measurable w := by
    simp only [hw]
    fun_prop
  have hw0 : ∀ V, 0 ≤ w V := fun V => mul_nonneg (inv_nonneg.2 hc.le) (Real.exp_pos _).le
  have hnf : noiseField N Lc γ =
      (haarField Lc).withDensity fun ζ => ∏ e, ENNReal.ofReal (w (ζ e)) := by
    unfold noiseField
    rw [hnd]
    refine pi_withDensity_haar hwm hw0 (B := c⁻¹ * Real.exp (|γ| * 2)) fun V => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 hc.le)
    obtain ⟨h0, h2⟩ := rho_mem_Icc V
    calc -γ * YMFlow.rho V ≤ |γ| * YMFlow.rho V := by
          nlinarith [neg_le_abs γ, h0]
      _ ≤ |γ| * 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hAm := measurable_blkA Q hQ hwm
  set P : Measure (Field (Torus Lf) (SU N) × Ω Lc) := μ.prod (omegaLaw Lc) with hP
  haveI : IsProbabilityMeasure P := by rw [hP]; infer_instance
  set D : Field (Torus Lc) (SU N) → ℝ≥0∞ := fun V => ∫⁻ x, blkA Q w V x ∂P with hD
  have hDm : Measurable D := Measurable.lintegral_prod_right' (f := fun p : Field (Torus Lc) (SU N) × (Field (Torus Lf) (SU N) × Ω Lc) => blkA Q w p.1 p.2) hAm
  have hTm : Measurable fun p : Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω Lc) =>
      fun e => p.2.1 e * Q p.1 p.2.2 e := by
    refine measurable_pi_lambda _ fun e => ?_
    exact ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_pi_apply e).comp (hQ.comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd))))
  show blockLaw h Q hQ γ μ = (haarField Lc).withDensity D
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hDm hf]
  unfold blockLaw
  rw [lintegral_map hf hTm]
  have hG : Measurable fun p : Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω Lc) =>
      f (fun e => p.2.1 e * Q p.1 p.2.2 e) := hf.comp hTm
  have hdensm : Measurable fun ζ : Field (Torus Lc) (SU N) => ∏ e, ENNReal.ofReal (w (ζ e)) :=
    Finset.measurable_prod _ fun e _ => ENNReal.measurable_ofReal.comp
      (hwm.comp (measurable_pi_apply e))
  have hkey : ∀ x : Field (Torus Lf) (SU N) × Ω Lc,
      ∫⁻ ζ, f (fun e => ζ e * Q x.1 x.2 e) ∂noiseField N Lc γ =
        ∫⁻ V, f V * blkA Q w V x ∂haarField Lc := by
    intro x
    have hmx : Measurable fun V : Field (Torus Lc) (SU N) => blkA Q w V x :=
      measurable_blkA_left Q hwm x
    have hfm : Measurable fun ζ : Field (Torus Lc) (SU N) =>
        f (fun e => ζ e * Q x.1 x.2 e) :=
      hf.comp (measurable_pi_lambda _ fun e => (measurable_pi_apply e).mul_const _)
    rw [hnf, lintegral_withDensity_eq_lintegral_mul _ hdensm hfm]
    have e1 : ∀ ζ : Field (Torus Lc) (SU N),
        (∏ e, ENNReal.ofReal (w (ζ e))) * f (fun e => ζ e * Q x.1 x.2 e) =
          (fun V : Field (Torus Lc) (SU N) => f V * blkA Q w V x) (fun e => ζ e * Q x.1 x.2 e) := by
      intro ζ
      simp only [blkA, mul_inv_cancel_right]
      rw [mul_comm]
    simp_rw [Pi.mul_apply, e1]
    exact lintegral_rightMul hR (Q x.1 x.2) (hf.mul hmx)
  have hmeasQ : Measurable fun x : Field (Torus Lf) (SU N) × Ω Lc =>
      ∫⁻ V, f V * blkA Q w V x ∂haarField Lc := by
    have : Measurable fun p : (Field (Torus Lf) (SU N) × Ω Lc) × Field (Torus Lc) (SU N) =>
        f p.2 * blkA Q w p.2 p.1 := (hf.comp measurable_snd).mul (measurable_blkA' Q hQ hwm)
    exact this.lintegral_prod_right'
  calc ∫⁻ p, f (fun e => p.2.1 e * Q p.1 p.2.2 e)
        ∂(μ.prod ((noiseField N Lc γ).prod (omegaLaw Lc)))
      = ∫⁻ U, ∫⁻ q, f (fun e => q.1 e * Q U q.2 e) ∂((noiseField N Lc γ).prod (omegaLaw Lc)) ∂μ :=
        lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ U, ∫⁻ ω', ∫⁻ ζ, f (fun e => ζ e * Q U ω' e) ∂noiseField N Lc γ ∂omegaLaw Lc ∂μ := by
        refine lintegral_congr fun U => ?_
        have hq : Measurable fun q : Field (Torus Lc) (SU N) × Ω Lc =>
            f (fun e => q.1 e * Q U q.2 e) := by
          refine hf.comp (measurable_pi_lambda _ fun e => ?_)
          exact ((measurable_pi_apply e).comp measurable_fst).mul
            ((measurable_pi_apply e).comp ((hQ.comp (measurable_const.prodMk measurable_snd))))
        rw [lintegral_prod _ hq.aemeasurable]
        exact lintegral_lintegral_swap hq.aemeasurable
    _ = ∫⁻ U, ∫⁻ ω', ∫⁻ V, f V * blkA Q w V (U, ω') ∂haarField Lc ∂omegaLaw Lc ∂μ := by
        exact lintegral_congr fun U => lintegral_congr fun ω' => hkey (U, ω')
    _ = ∫⁻ x, ∫⁻ V, f V * blkA Q w V x ∂haarField Lc ∂P := by
        rw [hP, lintegral_prod _ hmeasQ.aemeasurable]
    _ = ∫⁻ V, ∫⁻ x, f V * blkA Q w V x ∂P ∂haarField Lc := by
        refine lintegral_lintegral_swap ?_
        exact ((hf.comp measurable_snd).mul (measurable_blkA' Q hQ hwm)).aemeasurable
    _ = ∫⁻ V, (D * f) V ∂haarField Lc := by
        refine lintegral_congr fun V => ?_
        rw [lintegral_const_mul _ (measurable_blkA_right Q hQ hwm V)]
        exact mul_comm _ _

/-- `V ↦ ∫ exp(-γ ∑_e ρ(V_e W_e(x))) dP(x)`. -/
def Gabs {ι : Type} [Fintype ι] {α : Type*} [MeasurableSpace α] (P : Measure α) (γ : ℝ)
    (W : α → ι → SU N) (V : ι → SU N) : ℝ :=
  ∫ x, Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W x e))) ∂P

theorem sum_rho_mem_Icc {ι : Type} [Fintype ι] (V : ι → SU N) :
    0 ≤ ∑ e, YMFlow.rho (V e) ∧ ∑ e, YMFlow.rho (V e) ≤ 2 * Fintype.card ι := by
  refine ⟨Finset.sum_nonneg fun e _ => (rho_mem_Icc _).1, ?_⟩
  calc ∑ e, YMFlow.rho (V e) ≤ ∑ _e : ι, (2 : ℝ) := Finset.sum_le_sum fun e _ => (rho_mem_Icc _).2
    _ = 2 * Fintype.card ι := by simp [mul_comm]

theorem continuous_Gabs {ι : Type} [Fintype ι] {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] (γ : ℝ) (W : α → ι → SU N) (hW : Measurable W) :
    Continuous (Gabs P γ W) := by
  unfold Gabs
  have hm : ∀ V : ι → SU N, Measurable fun x => Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W x e))) := by
    intro V
    have : Measurable fun x => ∑ e, YMFlow.rho (V e * W x e) :=
      Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp
        (measurable_const.mul ((measurable_pi_apply e).comp hW))
    fun_prop
  refine continuous_of_dominated (bound := fun _ => Real.exp (|γ| * (2 * Fintype.card ι)))
    (fun V => (hm V).aestronglyMeasurable) (fun V => Filter.Eventually.of_forall fun x => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨h0, h2⟩ := sum_rho_mem_Icc fun e => V e * W x e
    nlinarith [neg_abs_le γ, le_abs_self γ, abs_nonneg γ]
  · refine Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
      (continuous_finsetSum _ fun e _ => (continuous_rho N).comp ?_)))
    exact (continuous_apply e).mul continuous_const

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow MeasureTheory

/-- The affine map `k ↦ (k + 2πz)/ℓ`. -/
noncomputable def fm (ℓ : ℝ) (z : Pt ℤ) (x : Dir → ℝ) : Dir → ℝ := fun α => (x α + 2 * Real.pi * z α) / ℓ

/-- The sub-box `((2πz - π)/ℓ, (2πz + π)/ℓ]`. -/
noncomputable def subBox (ℓ : ℝ) (z : Pt ℤ) : Set (Dir → ℝ) :=
  Set.pi Set.univ fun α => Set.Ioc ((2 * Real.pi * z α - Real.pi) / ℓ) ((2 * Real.pi * z α + Real.pi) / ℓ)

theorem measurableSet_subBox (ℓ : ℝ) (z : Pt ℤ) : MeasurableSet (subBox ℓ z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem fm_injective (ℓ : ℝ) (hℓ : 0 < ℓ) (z : Pt ℤ) : Function.Injective (fm ℓ z) := by
  intro x y h
  funext α
  have := congrFun h α
  simp only [fm] at this
  field_simp at this
  linarith

/-- The affine map `fm` as `ℓ⁻¹ • (x + c)`. -/
theorem fm_eq (ℓ : ℝ) (z : Pt ℤ) :
    fm ℓ z = fun x => ℓ⁻¹ • (x + fun α => 2 * Real.pi * z α) := by
  funext x α
  simp only [fm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_fm (ℓ : ℝ) (z : Pt ℤ) (x : Dir → ℝ) :
    HasFDerivAt (fm ℓ z) (ℓ⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)) x := by
  rw [fm_eq]
  exact ((hasFDerivAt_id x).add_const _).const_smul ℓ⁻¹

theorem det_fm (ℓ : ℝ) : (ℓ⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)).det = (ℓ ^ 4)⁻¹ := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul]
  simp [inv_pow]

theorem mem_centredCube_iff {ℓ : ℕ} (z : Pt ℤ) :
    z ∈ centredCube ℓ ↔ ∀ α, -(((ℓ : ℤ) - 1) / 2) ≤ z α ∧ z α ≤ ((ℓ : ℤ) - 1) / 2 := by
  unfold centredCube
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

theorem subBox_disjoint (ℓ : ℝ) (hℓ : 0 < ℓ) {z z' : Pt ℤ} (h : z ≠ z') :
    Disjoint (subBox ℓ z) (subBox ℓ z') := by
  rw [Set.disjoint_left]
  intro k hk hk'
  apply h
  funext α
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hk α (Set.mem_univ _)
  obtain ⟨h3, h4⟩ := hk' α (Set.mem_univ _)
  rw [div_lt_iff₀ hℓ] at h1 h3
  rw [le_div_iff₀ hℓ] at h2 h4
  have a1 : (z α : ℝ) < z' α + 1 := by nlinarith
  have a2 : (z' α : ℝ) < z α + 1 := by nlinarith
  have b1 : z α < z' α + 1 := by exact_mod_cast a1
  have b2 : z' α < z α + 1 := by exact_mod_cast a2
  omega

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar.Tree

open MeasureTheory Measure
variable {N : ℕ}

theorem map_mul_left_haar (g : SU N) : (haarSU N).map (g * ·) = haarSU N :=
  map_mul_left_eq_self _ g

end YMFlow.Lib.Haar.Tree

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The density of the block law, as a real function: `(c⁻¹)^L * G(V)`. -/
theorem density_real {ι : Type} [Fintype ι] {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (γ c : ℝ) (hc : 0 < c) (W : α → ι → SU N) (hW : Measurable W)
    (V : ι → SU N) :
    ∫⁻ x, ∏ e, ENNReal.ofReal (c⁻¹ * Real.exp (-γ * YMFlow.rho (V e * W x e))) ∂P =
      ENNReal.ofReal ((c⁻¹) ^ Fintype.card ι * Gabs P γ W V) := by
  have hf : ∀ x, ∏ e, ENNReal.ofReal (c⁻¹ * Real.exp (-γ * YMFlow.rho (V e * W x e))) =
      ENNReal.ofReal ((c⁻¹) ^ Fintype.card ι *
        Real.exp (-(γ * ∑ e, YMFlow.rho (V e * W x e)))) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg fun e _ =>
      mul_nonneg (inv_nonneg.2 hc.le) (Real.exp_pos _).le]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hf]
  have hm : Measurable fun x => ∑ e, YMFlow.rho (V e * W x e) :=
    Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp
      (measurable_const.mul ((measurable_pi_apply e).comp hW))
  rw [lintegral_ofReal_eq (B := (c⁻¹) ^ Fintype.card ι * Real.exp (|γ| * (2 * Fintype.card ι)))]
  · rw [integral_const_mul]
    rfl
  · fun_prop
  · intro x
    exact mul_nonneg (pow_nonneg (inv_nonneg.2 hc.le) _) (Real.exp_pos _).le
  · intro x
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (inv_nonneg.2 hc.le) _)
    obtain ⟨h0, h2⟩ := sum_rho_mem_Icc fun e => V e * W x e
    nlinarith [neg_abs_le γ, le_abs_self γ, abs_nonneg γ]

/-- The energy of a block law (note:1197): `exp(-H V) = (c⁻¹)^L * G(V)`. -/
theorem energy_eq_Pointwise (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (hND : Joint.NoiseDensity N) (hPos : Facts.Haar.PosStmt N)
    {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) (γ : ℝ)
    (μ : Measure (Field (Torus Lf) (SU N))) [IsProbabilityMeasure μ]
    (H : Field (Torus Lc) (SU N) → ℝ) (hE : IsEnergy (blockLaw h Q hQ γ μ) H) (V : Field (Torus Lc) (SU N)) :
    Real.exp (-H V) = ((∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N)⁻¹) ^ Fintype.card (Link (Torus Lc)) *
      Gabs (μ.prod (omegaLaw Lc)) γ (fun x e => (Q x.1 x.2 e)⁻¹) V := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsProbabilityMeasure (μ.prod (omegaLaw Lc)) := inferInstance
  obtain ⟨hc, -⟩ := hND γ
  have hW : Measurable fun x : Field (Torus Lf) (SU N) × Ω Lc => fun e => (Q x.1 x.2 e)⁻¹ :=
    measurable_pi_lambda _ fun e => ((measurable_pi_apply e).comp hQ).inv
  have hd := blockLaw_density hR hND h Q hQ γ μ
  have hden : ∀ V, ∫⁻ x : Field (Torus Lf) (SU N) × Ω Lc, ∏ e, ENNReal.ofReal
        ((∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N)⁻¹ * Real.exp (-γ * YMFlow.rho (V e * (Q x.1 x.2 e)⁻¹)))
        ∂(μ.prod (omegaLaw Lc)) =
      ENNReal.ofReal (((∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N)⁻¹) ^ Fintype.card (Link (Torus Lc)) *
        Gabs (μ.prod (omegaLaw Lc)) γ (fun x e => (Q x.1 x.2 e)⁻¹) V) :=
    fun V => density_real _ γ _ hc _ hW V
  simp_rw [hden] at hd
  have hcont := continuous_Gabs (μ.prod (omegaLaw Lc)) γ _ hW
  have hG0 : ∀ V, 0 ≤ Gabs (μ.prod (omegaLaw Lc)) γ (fun x e => (Q x.1 x.2 e)⁻¹) V :=
    fun V => integral_nonneg fun x => (Real.exp_pos _).le
  have := (hPos (Link (Torus Lc))).2 (fun V => Real.exp (-H V))
    (fun V => ((∫ W, Real.exp (-γ * YMFlow.rho W) ∂haarSU N)⁻¹) ^ Fintype.card (Link (Torus Lc)) *
      Gabs (μ.prod (omegaLaw Lc)) γ (fun x e => (Q x.1 x.2 e)⁻¹) V)
    (Real.continuous_exp.comp hE.1.neg) (continuous_const.mul hcont)
    (fun V => (Real.exp_pos _).le)
    (fun V => mul_nonneg (pow_nonneg (inv_nonneg.2 hc.le) _) (hG0 V))
    (by
      have h1 := hE.2
      rw [hd] at h1
      exact h1.symm)
  exact congrFun this V

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow Matrix

theorem ewave_eq_prod (k : Dir → ℝ) (x : Pt ℤ) :
    ewave k x = ∏ a, Complex.exp (Complex.I * ((x a : ℤ) : ℂ) * (k a : ℂ)) := by
  unfold ewave kdot
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem hvec_period (u k : Dir → ℝ) (h : ∀ a, ∃ n : ℤ, u a = k a + 2 * Real.pi * n) :
    hvec u = hvec k := by
  funext a
  obtain ⟨n, hn⟩ := h a
  unfold hvec
  rw [hn]
  have : Complex.I * ((k a + 2 * Real.pi * n : ℝ) : ℂ) =
      Complex.I * (k a : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- `log(J(x)/J(0))`. -/
def hf (H : HaarChart N) (x : Lie N) : ℝ := Real.log (H.J x / H.J 0)

theorem J0_pos (H : HaarChart N) : 0 < H.J 0 := H.J_pos 0 (by simpa using H.r_pos)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The matrix of a Lie algebra element, as a linear map. -/
def matL (N : ℕ) : Lie N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := Lie.mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_mat : Continuous (fun X : Lie N => X.mat) :=
  (matL N).continuous_of_finiteDimensional

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Measure YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem haarField_map_gauge {L : ℕ+} (g : Gauge (Torus L) N) :
    (haarField (N := N) L).map (gaugeAct g) = haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  have h : ∀ e : Link (Torus L), MeasurePreserving (fun v : SU N => g e.1 * v * (g e.tgt)⁻¹)
      (haarSU N) (haarSU N) := fun e => by
    refine ⟨by fun_prop, ?_⟩
    have : (fun v : SU N => g e.1 * v * (g e.tgt)⁻¹) = (fun v => v * (g e.tgt)⁻¹) ∘ (fun v => g e.1 * v) :=
      rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), YMFlow.Lib.Haar.Tree.map_mul_left_haar, YMFlow.Lib.Haar.map_mul_right_haar]
  exact (measurePreserving_pi (fun _ => haarSU N) (fun _ => haarSU N) h).map_eq

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Measure YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K)

theorem measurable_noiseExp (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m) :
    Measurable fun ω : Ω (F.side (m + 1)) =>
      Real.exp (-(F.βs m * ∑ e, YMFlow.rho (V e * (K.Q (F.side_succ hm1) U ω e)⁻¹))) := by
  have hQ : Measurable fun ω : Ω (F.side (m + 1)) => K.Q (F.side_succ hm1) U ω :=
    (K.Q_meas (F.side_succ hm1)).comp (measurable_const.prodMk measurable_id)
  refine Real.measurable_exp.comp (Measurable.neg (measurable_const.mul ?_))
  refine Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp ?_
  exact (measurable_const.mul ((measurable_pi_apply e).comp hQ).inv)

theorem measurable_energy_level : ∀ (m : ℕ) (hm : F.Def m), Measurable (F.energyAt m hm)
  | 0, _ => by
      show Measurable (wilsonEnergy _ (F.βs 0))
      unfold wilsonEnergy
      exact (measurable_const.mul (continuous_wilsonAction N _).measurable).add measurable_const
  | m + 1, hm => (F.energy m hm).1.measurable

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem conjSymbol_congr (b r j : ℕ) (Y Y' : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ)
    (h : ∀ z ∈ centredCube (b ^ j), Y (fineMom b j k z) = Y' (fineMom b j k z)) :
    conjSymbol b r j Y k = conjSymbol b r j Y' k := by
  unfold conjSymbol
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [h z hz]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow Matrix MeasureTheory

theorem ewave_add_int (k : Dir → ℝ) (n : Pt ℤ) (x : Pt ℤ) :
    ewave (k + fun α => 2 * Real.pi * (n α : ℝ)) x = ewave k x := by
  rw [ewave_eq_prod, ewave_eq_prod]
  refine Finset.prod_congr rfl fun α _ => ?_
  have : Complex.I * ((x α : ℤ) : ℂ) * (((k + fun α => 2 * Real.pi * (n α : ℝ)) α : ℝ) : ℂ) =
      Complex.I * ((x α : ℤ) : ℂ) * (k α : ℂ) + (((x α * n α : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem smul_fm (ℓ : ℝ) (hℓ : ℓ ≠ 0) (z : Pt ℤ) (k : Dir → ℝ) :
    ℓ • fm ℓ z k = k + fun α => 2 * Real.pi * (z α : ℝ) := by
  funext α
  simp only [fm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp

theorem fineMom_eq (b j : ℕ) (z : Pt ℤ) (k : Dir → ℝ) : fineMom b j k z = fm ((b ^ j : ℕ) : ℝ) z k :=
  rfl

theorem fineMom_mem_kbox {ℓ : ℕ} (hℓ : Odd ℓ) {z : Pt ℤ} (hz : z ∈ centredCube ℓ)
    {k : Dir → ℝ} (hk : k ∈ kbox) : fm (ℓ : ℝ) z k ∈ kbox := by
  obtain ⟨m, rfl⟩ := hℓ
  have hℓpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  rw [mem_centredCube_iff] at hz
  have hm : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
  have hπ := Real.pi_pos
  have key : ∀ α, -Real.pi ≤ (k α + 2 * Real.pi * z α) / ((2 * m + 1 : ℕ) : ℝ) ∧
      (k α + 2 * Real.pi * z α) / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.pi := by
    intro α
    have hz1 := hz α
    rw [hm] at hz1
    have hz2 : -(m : ℝ) ≤ (z α : ℝ) := by exact_mod_cast hz1.1
    have hz3 : (z α : ℝ) ≤ m := by exact_mod_cast hz1.2
    have hk1 := hk.1 α
    have hk2 := hk.2 α
    simp only at hk1 hk2
    push_cast at hℓpos ⊢
    constructor
    · rw [le_div_iff₀ hℓpos]; nlinarith
    · rw [div_le_iff₀ hℓpos]; nlinarith
  exact ⟨fun α => (key α).1, fun α => (key α).2⟩

theorem summable_int_sq : Summable (fun n : ℤ => ((1 + |(n : ℝ)|)⁻¹) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine this.congr fun n => ?_
    push_cast
    rw [one_div, inv_pow, add_comm]
  constructor
  · refine h.congr fun n => ?_
    simp
  · refine h.congr fun n => ?_
    simp

/-- The constant of the bound. -/
noncomputable def sumConst : ℝ := ∑' n : ℤ, ((1 + |(n : ℝ)|)⁻¹) ^ 2

theorem sum_cube_le (m r : ℕ) (hr : 1 ≤ r) :
    ∑ n ∈ Finset.Icc (-(m : ℤ)) m, ((1 + |(n : ℝ)|)⁻¹) ^ (2 * r) ≤ sumConst := by
  refine le_trans ?_ (summable_int_sq.sum_le_tsum (Finset.Icc (-(m : ℤ)) m) fun n _ => by positivity)
  refine Finset.sum_le_sum fun n _ => ?_
  have h0 : (1 + |(n : ℝ)|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg (n : ℝ)])
  have h1 : 0 ≤ (1 + |(n : ℝ)|)⁻¹ := by positivity
  exact pow_le_pow_of_le_one h1 h0 (by omega)

theorem sum_alias_le {ℓ : ℕ} (hℓ : Odd ℓ) (r : ℕ) (hr : 1 ≤ r) :
    ∑ z ∈ centredCube ℓ, ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) ≤ sumConst ^ 4 := by
  obtain ⟨m, rfl⟩ := hℓ
  have hm : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
  unfold centredCube
  rw [← Finset.prod_univ_sum (fun _ : Dir => Finset.Icc (-((((2 * m + 1 : ℕ) : ℤ) - 1) / 2))
    ((((2 * m + 1 : ℕ) : ℤ) - 1) / 2)) (fun _ (n : ℤ) => ((1 + |(n : ℝ)|)⁻¹) ^ (2 * r))]
  rw [hm]
  calc _ ≤ ∏ α : Dir, sumConst := Finset.prod_le_prod (fun α _ => Finset.sum_nonneg fun n _ => by positivity)
        fun α _ => sum_cube_le m r hr
    _ = _ := by simp

theorem sumConst_nonneg : 0 ≤ sumConst := tsum_nonneg fun n => by positivity

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow
variable {N : ℕ}

theorem rho_conj_inv (g V : SU N) : YMFlow.rho (g * V⁻¹ * g⁻¹) = YMFlow.rho V := by
  rw [rho_conj, YMFlow.Lib.Misc.rho_inv]

end YMFlow.Lib.Haar
