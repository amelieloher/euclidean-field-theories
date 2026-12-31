module

public import SigmaModel.Proofs.Cal.BondStep.Moments
public import SigmaModel.Proofs.Grad.HistoryCoupling.Joint
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# Undoing history in the CalBondStep moment bound, P2:L4854–4858.
The first moment of the number of moves gives all finite moments of the bounded spin change.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalBondStep

open Compact Stiff Grad Hist

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
  {h : StepData g.X g.Y g.Y g.TestLabel (d+1)} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
  {D : ConditionalData g d} {V : Config g.Y (d+1)}

private theorem retained_fine
    (hκ : Measurable (fun q : Config g.X (d+1) => (h.weights ∅).joint (q,V)))
    (hπ : ∀ᵐ q ∂compactResidual D V, IsProbabilityMeasure (h.π ∅ (q,V))) :
    ((compactResidual D V).bind (fun q => (h.weights ∅).joint (q,V))).map (fun z => z.1.1) =
      compactResidual D V := by
  ext B hB
  rw [Measure.map_apply measurable_fst.fst hB, Measure.bind_apply (measurable_fst.fst hB)
    hκ.aemeasurable, ← lintegral_indicator_one hB]
  apply lintegral_congr_ae
  filter_upwards [hπ] with q hq
  exact HistoryObservationKernel.joint_preimage_fst _ (q,V) hq (measurable_fst hB)

private theorem move_mean
    (hp : RuleProperties h C P c₀ cPath)
    (hκ : Measurable (fun q : Config g.X (d+1) => (h.weights ∅).joint (q,V)))
    (hπ : ∀ᵐ q ∂compactResidual D V,
      IsProbabilityMeasure (h.π ∅ (q,V)) ∧ ∀ᵐ γ ∂h.π ∅ (q,V), h.active ∅ (q,V) γ)
    (hundo : Measurable (Function.uncurry (h.weights ∅).undo))
    (x : g.X) {A : ℝ} (hA : 0 ≤ A)
    (hmom : ∀ᵐ q ∂compactResidual D V, h.moment ∅ (q,V) (h.block x) 1 ≤ A)
    [IsProbabilityMeasure (compactResidual D V)] :
    let J := (compactResidual D V).bind (fun q => (h.weights ∅).joint (q,V))
    let ε := fun z : State g.X g.Y (d+1) × h.Collection =>
      ‖(((h.weights ∅).undo z.1 z.2) x : Amb (d+1)) - z.1.1 x‖
    euclidLp J 1 ε ≤ 2*A := by
  intro J ε
  have hx : Measurable (fun q : Config g.X (d+1) => (q x : Amb (d+1))) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  have hε : Measurable ε := ((hx.comp hundo).sub (hx.comp measurable_fst.fst)).norm
  rw [euclidLp, ENNReal.coe_one, eLpNorm_one_eq_lintegral_enorm hε.aestronglyMeasurable]
  change (∫⁻ z, ‖ε z‖ₑ ∂(compactResidual D V).bind
    (fun q => (h.weights ∅).joint (q,V))).toReal ≤ _
  rw [Measure.lintegral_bind hκ.aemeasurable hε.enorm.aemeasurable]
  have hB : (∫⁻ q, (∫⁻ z, ‖ε z‖ₑ ∂(h.weights ∅).joint (q,V)) ∂compactResidual D V) ≤
      ENNReal.ofReal (2*A) := by
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal (2*A) ∂compactResidual D V := by
        refine lintegral_mono_ae ?_
        filter_upwards [hπ, hmom] with q ⟨hprob,hactive⟩ hq
        let S := {γ : h.Collection | (Collection.undo γ (q,V)).1 x ≠ q x}
        have hS : MeasurableSet S := by
          have H := (measurable_pi_apply x).comp (hundo.comp
            (measurable_prodMk_left (x := (q,V))))
          exact (measurableSet_eq_fun H measurable_const).compl
        rw [HistoryWeights.joint, lintegral_map hε.enorm measurable_prodMk_left]
        have hh (γ : h.Collection) : ‖ε ((q,V),γ)‖ₑ ≤
            S.indicator (fun _ => ENNReal.ofReal 2) γ := by
          by_cases hγ : γ ∈ S
          · rw [Set.indicator_of_mem hγ, Real.enorm_of_nonneg (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans_eq (by norm_num))
          · rw [Set.indicator_of_notMem hγ]
            have eq : (Collection.undo γ (q,V)).1 x = q x := not_ne_iff.mp hγ
            simp [ε, StepData.weights, eq]
        refine (lintegral_mono hh).trans ?_
        change (∫⁻ γ, S.indicator (fun _ => ENNReal.ofReal 2) γ ∂h.π ∅ (q,V)) ≤ _
        rw [lintegral_indicator_const hS, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hm := (GradHistoryCoupling.measure_moved_le hp (q,V) hactive x).trans
          (ENNReal.ofReal_le_ofReal hq)
        simpa only [mul_comm] using (mul_le_mul' le_rfl hm :
          ENNReal.ofReal 2 * (h.π ∅ (q,V)) S ≤ ENNReal.ofReal 2 * ENNReal.ofReal A)
      _ = _ := by simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem history_excess (hn : 2 ≤ d) (hg : g.Legal)
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P)
    (hchart : ∀ q ∈ chart D.tests.τ, (q,V) ∈ h.chart)
    (hZ : D.Z = h.Z ∅) (hb : 1 ≤ D.b)
    [IsProbabilityMeasure (compactResidual D V)]
    {B c N : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hmom : ∀ q ∈ chart D.tests.τ, ∀ x,
      h.moment ∅ (q,V) (h.block x) 1 ≤ B * Real.exp (-c*D.b))
    {p : ℝ≥0} (hp' : 1 ≤ p) (x : g.X) (a : ℝ) :
    let f := fun q : Config g.X (d+1) => max (‖(q x : Amb (d+1)) - D.pred V x‖ - a) 0
    let J := (g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V).map
      (fun z => (h.weights ∅).undo z.1 z.2)
    IsProbabilityMeasure J →
    MemLp f (p : ℝ≥0∞) (compactResidual D V) →
    euclidLp (compactResidual D V) p f ≤ N / Real.sqrt D.b →
    MemLp f (p : ℝ≥0∞) J ∧ euclidLp J p f ≤
      (N + 2*(2*B)^(1/(p : ℝ))*(p : ℝ)/c) / Real.sqrt D.b := by
  intro f J hJ hmem hbound
  obtain ⟨hfin, -, hw, hundo, -, hπ⟩ := HistoryNormalisation.proof (d+1) (by omega)
    C P c₀ cPath hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 g.coarse hg.1
    g.X g.Y g.TestLabel h hp hs ∅ MeasurableSet.empty
  have : IsFiniteMeasure (h.weights ∅).reference := hfin
  have hκ : Measurable (fun q : Config g.X (d+1) => (h.weights ∅).joint (q,V)) :=
    (HistoryObservationKernel.measurable_joint _ hw).comp measurable_prodMk_right
  have hchart' := GradHistoryCoupling.ae_chart D V
  have hπ' : ∀ᵐ q ∂compactResidual D V, IsProbabilityMeasure (h.π ∅ (q,V)) ∧
      ∀ᵐ γ ∂h.π ∅ (q,V), h.active ∅ (q,V) γ :=
    hchart'.mono fun q hq => (hπ (q,V) (hchart q hq)).2.2
  let μ := (compactResidual D V).bind (fun q => (h.weights ∅).joint (q,V))
  have he : J = μ.map (Function.uncurry (h.weights ∅).undo) := by
    dsimp only [J, μ, compactResidual, Grid.reverseJoint]
    rw [hZ]
    rfl
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hundo.aemeasurable).mp (he ▸ hJ)
  have hq := retained_fine hκ (hπ'.mono fun _ h => h.1)
  let a₁ := fun z : State g.X g.Y (d+1) × h.Collection => f z.1.1
  let ε := fun z : State g.X g.Y (d+1) × h.Collection =>
    ‖(((h.weights ∅).undo z.1 z.2) x : Amb (d+1)) - z.1.1 x‖
  have hx : Measurable (fun q : Config g.X (d+1) => (q x : Amb (d+1))) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  have hf : Measurable f :=
    ((hx.sub measurable_const).norm.sub measurable_const).max measurable_const
  have hε : Measurable ε := ((hx.comp hundo).sub (hx.comp measurable_fst.fst)).norm
  have hmε := move_mean hp hκ hπ' hundo x (by positivity : 0 ≤ B * Real.exp (-c*D.b))
    (hchart'.mono fun q hq => hmom q hq x)
  have hmε' : euclidLp μ 1 ε ≤ (2*B) * Real.exp (-c*D.b) :=
    hmε.trans_eq (by ring)
  obtain ⟨hεm, hεb⟩ := bounded_exp_moment hp' hε (fun _ => norm_nonneg _)
    (fun _ => (norm_sub_le _ _).trans_eq (by norm_num)) (by positivity) hc hb hmε'
  have hmp : MeasurePreserving (fun z => z.1.1) μ (compactResidual D V) :=
    ⟨measurable_fst.fst,hq⟩
  have ha₁ : MemLp a₁ (p : ℝ≥0∞) μ := hmem.comp_measurePreserving hmp
  have heval : euclidLp μ p a₁ = euclidLp (compactResidual D V) p f :=
    (lp_map measurable_fst.fst hf).symm.trans (congrArg (fun Q => euclidLp Q p f) hq)
  have hle (z : State g.X g.Y (d+1) × h.Collection) :
      ‖f ((h.weights ∅).undo z.1 z.2)‖ ≤ ‖a₁ z + ε z‖ := by
    rw [Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (by dsimp [a₁, f, ε]; positivity)]
    apply max_le _ (by dsimp [a₁, f, ε]; positivity)
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (((h.weights ∅).undo z.1 z.2) x : Amb (d+1)) (z.1.1 x : Amb (d+1)) (D.pred V x)
    have hh := le_max_left (‖(z.1.1 x : Amb (d+1)) - D.pred V x‖ - a) 0
    dsimp [a₁, f, ε]
    linarith
  have hmono := lp_mono_bound (hf.comp hundo).aestronglyMeasurable (ha₁.add hεm)
    (ae_of_all _ hle)
  rw [he]
  refine ⟨(memLp_map_measure_iff hf.aestronglyMeasurable hundo.aemeasurable).mpr hmono.1, ?_⟩
  rw [lp_map hundo hf]
  refine hmono.2.trans ((lp_add_bound hp' ha₁ hεm).trans ?_)
  rw [heval, add_div]
  exact add_le_add hbound hεb

end SigmaModel.CalBondStep
