module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.HistoryCoupling.Moments
public import SigmaModel.Proofs.Grad.HistoryCoupling.Undo
public import Mathlib.Probability.Kernel.WithDensity
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Stiff.WallLimit.Geometry

/-!
# The joint law of the coupling and the history (towards `GradHistoryCoupling`, P2:L3553–3560)

The history kernel `z ↦ π_(q,V)`, the regular configuration with its unit norms, and the second
moments of the change of velocity under the undo map and of the moving spins.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal NNReal

namespace SigmaModel.GradHistoryCoupling

variable {g : Grid} {d : ℕ}

/-! ### The regular coordinates -/

private theorem norm_cutCoord_le (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ < 1) (z : Amb d) : ‖cutCoord χ τ z‖ ≤ 1 := by
  have h0 : 0 ≤ χ.f (‖z‖ / τ) := by
    have h := χ.anti (le_max_left (‖z‖ / τ) (1/16))
    rwa [χ.zero _ (le_max_right _ _)] at h
  have h1 : χ.f (‖z‖ / τ) ≤ 1 := by
    have h := χ.anti (min_le_left (‖z‖ / τ) (1/32))
    rwa [χ.one _ (min_le_right _ _)] at h
  unfold cutCoord
  rw [norm_smul, Real.norm_of_nonneg h0]
  by_cases h : ‖z‖ / τ < 1/16
  · have h2 : ‖z‖ ≤ 1 := by
      rw [div_lt_iff₀ hτ] at h
      linarith
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
  · rw [χ.zero _ (not_lt.1 h), zero_mul]
    exact zero_le_one

/-- The regular configuration has unit spins. -/
theorem norm_q_eq (D : ConditionalData g d) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E)
    (z : EuclidCoords g.X d) (x : g.X) : ‖D.q V E z x‖ = 1 := by
  obtain ⟨hT, ⟨e, he⟩, ho⟩ := hE x
  have ho' : ∀ a, inner ℝ (D.pred V x) (e a) = 0 := fun a => by
    rw [← he]; exact ho a
  change ‖spinAt (D.pred V x) (E x) _‖ = 1
  rw [he]
  exact ConditionalWallLimit.norm_spinAt e hT ho' (norm_cutCoord_le _ hτ hτ1 _)

theorem continuous_q (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) (x : g.X) : Continuous fun z => D.q V E z x := by
  obtain ⟨_, ⟨e, he⟩, _⟩ := hE x
  have hs : Continuous fun z : EuclidCoords g.X d => euclidSite z x := by
    unfold euclidSite
    exact (PiLp.continuous_toLp _ _).comp (continuous_pi fun a => continuous_apply _)
  have hc : Continuous fun z : EuclidCoords g.X d =>
      cutCoord D.trunc D.tests.τ (euclidSite z x) := by
    unfold cutCoord
    exact (D.trunc.smooth.continuous.comp (hs.norm.div_const _)).smul hs
  change Continuous fun z => spinAt (D.pred V x) (E x) _
  rw [he]
  unfold spinAt
  exact (((continuous_const.sub (hc.norm.pow 2)).sqrt).smul continuous_const).add
    (e.continuous.comp hc)

/-- The compact residual law lives on the chart. -/
theorem ae_chart (D : ConditionalData g d) (V : Config g.Y (d+1)) :
    ∀ᵐ q ∂compactResidual D V, q ∈ chart D.tests.τ := by
  have hm : MeasurableSet (chart D.tests.τ : Set (Config g.X (d+1))) := by
    unfold chart chord
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun e => measurableSet_lt ?_ measurable_const
    exact ((measurable_subtype_coe.comp (measurable_pi_apply _)).sub
      (measurable_subtype_coe.comp (measurable_pi_apply _))).norm
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hm)

/-! ### The history kernel -/

variable [LinearOrder g.TestLabel] (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The history law of the compact spin is a kernel, and the joint law of the statement is its
composition with the coupling. -/
theorem exists_historyKernel (hd : 2 ≤ d) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath)
    (hR : 3 ≤ g.coarse) (hprops : RuleProperties h C P c₀ cPath) (hsmooth : RuleSmooth h C P)
    (V : Config g.Y (d+1)) :
    ∃ κ : Kernel (EuclidCoords g.X d × SpinVelocity g d) h.Collection,
      IsSFiniteKernel κ ∧ (∀ z, κ z = h.π ∅ (z.2.1, V)) ∧
      (∀ ν : Measure (EuclidCoords g.X d × SpinVelocity g d), SFinite ν →
        ν.bind (fun z => (h.π ∅ (z.2.1, V)).map (fun Γ => (z, Γ))) = ν.compProd κ) ∧
      (Measurable fun p : State g.X g.Y (d+1) × h.Collection => (Collection.undo p.2 p.1).1) ∧
      ∀ r ∈ h.chart, IsProbabilityMeasure (h.π ∅ r) ∧ ∀ᵐ Γ ∂h.π ∅ r, h.active ∅ r Γ := by
  obtain ⟨hfin, _, hwm, hum, _, hlaw⟩ := HistoryNormalisation.proof (d+1) (by omega) C P c₀ cPath
    hC hc₀ hcP g.coarse hR g.X g.Y g.TestLabel h hprops hsmooth ∅ MeasurableSet.empty
  have : IsFiniteMeasure (h.weights ∅).reference := hfin
  set rmap : EuclidCoords g.X d × SpinVelocity g d → State g.X g.Y (d+1) :=
    fun z => (z.2.1, V) with hrmap
  have hrm : Measurable rmap := (measurable_fst.comp measurable_snd).prodMk measurable_const
  set f : EuclidCoords g.X d × SpinVelocity g d → h.Collection → ℝ≥0∞ :=
    fun z γ => ENNReal.ofReal (h.weight ∅ (rmap z) γ / h.Z ∅ (rmap z)) with hf
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
        h.weight ∅ (rmap p.1) p.2 :=
      hwm.comp ((hrm.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun r : State g.X g.Y (d+1) => h.Z ∅ r :=
      (hwm.stronglyMeasurable.integral_prod_right' (ν := (h.weights ∅).reference)).measurable
    exact (h1.div (h2.comp (hrm.comp measurable_fst))).ennreal_ofReal
  set κ := Kernel.withDensity (Kernel.const (EuclidCoords g.X d × SpinVelocity g d)
    (h.weights ∅).reference) f with hκdef
  have hsf : IsSFiniteKernel κ :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hκ : ∀ z, κ z = h.π ∅ (z.2.1, V) := fun z => by
    rw [hκdef, Kernel.withDensity_apply _ hfm, Kernel.const_apply]
    rfl
  refine ⟨κ, hsf, hκ, fun ν _ => ?_, hum,
    fun r hr => ⟨(hlaw r hr).2.2.1, (hlaw r hr).2.2.2⟩⟩
  have hm : Measurable fun z => (κ z).map (Prod.mk z) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  simp only [← hκ]
  refine Measure.ext fun s hs => ?_
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  exact lintegral_congr fun z => Measure.map_apply measurable_prodMk_left hs

/-! ### The change of velocity and the moving spins -/

/-- The change of the velocity under the undo map. P2:L3540–3546, L3558–3559. -/
theorem velocity_change (D : ConditionalData g d) (hprops : RuleProperties h C P c₀ cPath)
    (hC : 0 ≤ C) (hblock : h.block = g.index) (hobs : h.obsBlock = id)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (hw : Tangent V w)
    (ν : Measure (EuclidCoords g.X d × SpinVelocity g d)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclidCoords g.X d × SpinVelocity g d) h.Collection) [IsSFiniteKernel κ]
    (hκ : ∀ z, κ z = h.π ∅ (z.2.1, V))
    (hchart : ∀ᵐ z ∂ν, (z.2.1, V) ∈ h.chart) (htan : ∀ᵐ z ∂ν, Tangent z.2.1 z.2.2)
    {B₁ c₁ b a B : ℝ} (hb : b = h.b) (hB₁ : 0 < B₁)
    (hbl : ∀ r ∈ h.chart, ∀ u : g.X ⊕ g.Y → Amb (d+1), Tangent (joinState r) u →
      ∀ o : g.Y, Integrable (fun Γ => ∑ x : g.X, if h.block x = o then
          ‖gradUndoVelocity h r Γ u x - u (.inl x)‖^2 else 0) (h.π ∅ r) ∧
        (∫ Γ, ∑ x : g.X, (if h.block x = o then
          ‖gradUndoVelocity h r Γ u x - u (.inl x)‖^2 else 0) ∂h.π ∅ r) ≤
            B₁ * Real.exp (-c₁ * h.b) *
              ∑ z : g.X ⊕ g.Y, if h.blockOf z = o then ‖u z‖^2 else 0)
    (hvc : ∀ x, MemLp (fun z => z.2.2 x) 2 ν)
    (hvcb : ∀ x, euclidLp ν 2 (fun z => z.2.2 x) ≤ 2 * B * D.H a w x)
    (hYm : Measurable fun p : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
      gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w)) (x : g.X) :
    let Y := fun p : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
      gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w) x - p.1.2.2 x
    MemLp Y 2 (ν.compProd κ) ∧ euclidLp (ν.compProd κ) 2 Y ≤
      Real.sqrt (B₁ * (4 * B^2 * C + 1)) * Real.exp (-c₁ * b / 2) * D.H a w x := by
  intro Y
  set o := g.index x with ho
  set Hb : g.Y → ℝ := fun o => ∑ Y, Real.exp (-a * siteDist o Y) * ‖w Y‖ with hHb
  have hHx : ∀ x', D.H a w x' = Hb (g.index x') := fun _ => rfl
  have hHb0 : ∀ o, 0 ≤ Hb o := fun _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hcard : ((Finset.univ.filter fun x' => g.index x' = g.index x).card : ℝ) ≤ C := by
    refine le_trans (Nat.cast_le.2 ?_) (hprops.blockSize o)
    refine Finset.card_le_card_of_injOn Sum.inl (fun x' hx' => ?_) Sum.inl_injective.injOn
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    change h.block x' = o
    rw [hblock]
    exact (Finset.mem_filter.1 hx').2
  have hwo : ‖w (g.index x)‖ ≤ Hb (g.index x) := by
    have h1 : Real.exp (-a * siteDist o o) * ‖w o‖ ≤ Hb o :=
      Finset.single_le_sum (f := fun Y => Real.exp (-a * siteDist o Y) * ‖w Y‖)
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Finset.mem_univ o)
    have e : siteDist o o = 0 := by simp [siteDist]
    rwa [e, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at h1
  have hm : Measurable Y :=
    ((measurable_pi_apply x).comp hYm).sub ((measurable_pi_apply x).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hk : 0 ≤ B₁ * Real.exp (-c₁ * b) := by positivity
  have hres := memLp_compProd_block ν κ g.index
    (fun p x' => gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w) x')
    (fun z x' => z.2.2 x') w Hb (C := C) (M := 2 * B) (k := B₁ * Real.exp (-c₁ * b))
    hC hk x (hHb0 _) hcard hm.aestronglyMeasurable hm.norm hvc
    (fun x' hx' => by rw [← hx']; exact hvcb x') hwo ?_
  · refine ⟨hres.1, hres.2.trans (le_of_eq ?_)⟩
    have e1 : Real.sqrt (B₁ * Real.exp (-c₁ * b) * (C * (2 * B)^2 + 1)) =
        Real.sqrt (B₁ * (4 * B^2 * C + 1)) * Real.exp (-c₁ * b / 2) := by
      rw [Real.exp_half, ← Real.sqrt_mul' _ (Real.exp_pos _).le]
      congr 1
      ring
    rw [e1, hHx]
  filter_upwards [hchart, htan] with z hz ht
  have htz : Tangent (joinState (z.2.1, V)) (Sum.elim z.2.2 w) := by
    rintro (x' | y')
    · exact ht x'
    · exact hw y'
  have h1 := hbl (z.2.1, V) hz (Sum.elim z.2.2 w) htz (g.index x)
  have e : (∑ z' : g.X ⊕ g.Y, if h.blockOf z' = g.index x then
      ‖Sum.elim z.2.2 w z'‖^2 else 0) =
      ∑ x' ∈ Finset.univ.filter (fun x' => g.index x' = g.index x), ‖z.2.2 x'‖^2 +
        ‖w (g.index x)‖^2 := by
    rw [Fintype.sum_sum_type, Finset.sum_filter]
    simp only [StepData.blockOf, Sum.elim_inl, Sum.elim_inr, hblock, hobs, id_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hbx : ∀ x', h.block x' = g.index x' := fun x' => congrFun hblock x'
  rw [e, ← hb] at h1
  simp only [hbx] at h1
  rw [hκ]
  exact h1

omit [LinearOrder g.TestLabel] in
/-- The regular configuration as a configuration of unit spins, through which every normalised
extension factors. -/
theorem exists_regularConfig (D : ConditionalData g d) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E) :
    ∃ qs : EuclidCoords g.X d → Config g.X (d+1), Continuous qs ∧
      (∀ z x, (qs z x : Amb (d+1)) = D.q V E z x) ∧
      ∀ (F : Config g.X (d+1) → ℝ) z, normalizedExtension F (D.q V E z) = F (qs z) := by
  have hq1 : ∀ z x, ‖D.q V E z x‖ = 1 := norm_q_eq D hτ hτ1 V E hE
  refine ⟨fun z x => ⟨D.q V E z x, mem_sphere_zero_iff_norm.2 (hq1 z x)⟩,
    continuous_pi fun x => Continuous.subtype_mk (continuous_q D V E hE x) _,
    fun _ _ => rfl, fun F z => ?_⟩
  classical
  have h0 : ∀ x, D.q V E z x ≠ 0 := fun x => by
    rw [← norm_ne_zero_iff, hq1]; exact one_ne_zero
  rw [normalizedExtension, dite_eq_left h0]
  refine congrArg F (funext fun x => Subtype.ext ?_)
  change ‖D.q V E z x‖⁻¹ • D.q V E z x = D.q V E z x
  rw [hq1, inv_one, one_smul]

/-- Adding the history keeps the coupling as the first marginal. -/
theorem measurePreserving_history (V : Config g.Y (d+1))
    (ν : Measure (EuclidCoords g.X d × SpinVelocity g d)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclidCoords g.X d × SpinVelocity g d) h.Collection) [IsSFiniteKernel κ]
    (hκ : ∀ z, κ z = h.π ∅ (z.2.1, V)) (hchart : ∀ᵐ z ∂ν, (z.2.1, V) ∈ h.chart)
    (hlaw : ∀ r ∈ h.chart, IsProbabilityMeasure (h.π ∅ r)) :
    MeasurePreserving Prod.fst (ν.compProd κ) ν ∧ IsProbabilityMeasure (ν.compProd κ) := by
  have hmp : MeasurePreserving Prod.fst (ν.compProd κ) ν := by
    refine measurePreserving_fst_compProd ν κ ?_
    filter_upwards [hchart] with z hz
    have := hlaw _ hz
    rw [hκ, measure_univ]
  refine ⟨hmp, ⟨?_⟩⟩
  have h1 := hmp.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at h1
  exact h1.trans measure_univ

/-- The velocity `J_Γ u` is measurable on the coupling and the history. -/
theorem measurable_historyVelocity (hsmooth : RuleSmooth h C P)
    (hum : Measurable fun p : State g.X g.Y (d+1) × h.Collection =>
      (Collection.undo p.2 p.1).1)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) :
    Measurable fun p : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
      gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w) := by
  have hbase : Measurable fun z : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
      Bg.ambientConfig (joinState (z.1.2.1, V)) := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with x | y
    · exact measurable_subtype_coe.comp ((measurable_pi_apply x).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    · change Measurable fun _ : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
        (V y : Amb (d+1))
      exact measurable_const
  have hvel : Measurable fun z : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
      (Sum.elim z.1.2.2 w : g.X ⊕ g.Y → Amb (d+1)) := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with x | y
    · exact (measurable_pi_apply x).comp (measurable_snd.comp (measurable_snd.comp
        measurable_fst))
    · exact measurable_const
  exact measurable_undoVelocity hsmooth hum (fun z => (z.1.2.1, V)) Prod.snd _ hbase
    measurable_snd hvel

/-- The spins which move. P2:L3560. -/
theorem spin_change (hprops : RuleProperties h C P c₀ cPath)
    (V : Config g.Y (d+1)) (ν : Measure (EuclidCoords g.X d × SpinVelocity g d))
    [IsProbabilityMeasure ν]
    (κ : Kernel (EuclidCoords g.X d × SpinVelocity g d) h.Collection) [IsSFiniteKernel κ]
    (hκ : ∀ z, κ z = h.π ∅ (z.2.1, V)) (hchart : ∀ᵐ z ∂ν, (z.2.1, V) ∈ h.chart)
    (hum : Measurable fun p : State g.X g.Y (d+1) × h.Collection =>
      (Collection.undo p.2 p.1).1)
    (hlaw : ∀ r ∈ h.chart, IsProbabilityMeasure (h.π ∅ r) ∧ ∀ᵐ Γ ∂h.π ∅ r, h.active ∅ r Γ)
    {B₂ c₂ b : ℝ} (hb : b = h.b) (hB₂ : 0 < B₂)
    (hmom : ∀ r ∈ h.chart, ∀ o : g.Y, h.moment ∅ r o 1 ≤ B₂ * Real.exp (-c₂ * h.b))
    (x : g.X) :
    let F := fun p : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
      ((Collection.undo p.2 (p.1.2.1, V)).1 x : Amb (d+1)) - p.1.2.1 x
    MemLp F 2 (ν.compProd κ) ∧ euclidLp (ν.compProd κ) 2 F ≤
      2 * Real.sqrt B₂ * Real.exp (-c₂ * b / 2) := by
  intro F
  have hm : Measurable F := by
    have h1 : Measurable fun p : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
        (Collection.undo p.2 (p.1.2.1, V)).1 :=
      hum.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_const).prodMk measurable_snd)
    exact (measurable_subtype_coe.comp ((measurable_pi_apply x).comp h1)).sub
      (measurable_subtype_coe.comp ((measurable_pi_apply x).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have h0 : 0 ≤ B₂ * Real.exp (-c₂ * b) := by positivity
  have e : 2 * Real.sqrt (B₂ * Real.exp (-c₂ * b)) =
      2 * Real.sqrt B₂ * Real.exp (-c₂ * b / 2) := by
    rw [Real.exp_half, Real.sqrt_mul hB₂.le, mul_assoc]
  rw [← e]
  refine memLp_compProd_event ν κ hm.aestronglyMeasurable hm.norm
    (fun z => {Γ | (Collection.undo Γ (z.2.1, V)).1 x ≠ z.2.1 x}) h0 ?_
  filter_upwards [hchart] with z hz
  have hl := hlaw _ hz
  have : IsProbabilityMeasure (h.π ∅ (z.2.1, V)) := hl.1
  have hMm : MeasurableSet {Γ : h.Collection | (Collection.undo Γ (z.2.1, V)).1 x ≠ z.2.1 x} := by
    have h1 : Measurable fun Γ : h.Collection => (Collection.undo Γ (z.2.1, V)).1 x :=
      (measurable_pi_apply x).comp (hum.comp (measurable_const.prodMk measurable_id))
    exact (measurableSet_eq_fun h1 measurable_const).compl
  refine ⟨hMm, ?_, fun Γ _ => ?_, fun Γ hΓ => ?_⟩
  · rw [hκ]
    refine (measure_moved_le hprops (z.2.1, V) hl.2 x).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hb]
    exact hmom _ hz _
  · change ‖((Collection.undo Γ (z.2.1, V)).1 x : Amb (d+1)) - z.2.1 x‖ ≤ 2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    norm_num
  · have h1 : (Collection.undo Γ (z.2.1, V)).1 x = z.2.1 x := not_not.1 hΓ
    change ((Collection.undo Γ (z.2.1, V)).1 x : Amb (d+1)) - z.2.1 x = 0
    rw [h1, sub_self]

end SigmaModel.GradHistoryCoupling
