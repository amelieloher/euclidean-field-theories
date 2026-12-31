module

public import SigmaModel.Statements.Del.ReverseBias
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict
public import SigmaModel.Proofs.Compact.PassExtension.Ambient
public import SigmaModel.Proofs.Compact.PassExtension.Calculus
public import SigmaModel.Proofs.Hist.JetInsertion.Measurable

/-!
# Smooth conditional mass of the source density

P2:L3825–3835. The source cutoff is a product of smooth radial cutoffs
times the indicator for the histories avoiding the window. The expectation
of that indicator is the ratio of the restricted and unrestricted partition functions.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped ENNReal Classical

namespace SigmaModel.DelReverseResidualBias

private theorem weight_restrict {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (p : StepData X Y (Site R R) J n) (E : Set p.Word)
    (r : State X Y n) (γ : p.Collection) :
    p.weight E r γ = p.weight ∅ r γ * (if ∀ w ∈ memberList γ, w ∉ E then 1 else 0) := by
  classical
  have h : p.active E r γ ↔ p.active ∅ r γ ∧ ∀ w ∈ memberList γ, w ∉ E := by
    unfold StepData.active
    constructor
    · rintro ⟨hc, hv, hw⟩
      exact ⟨⟨hc, hv, fun w hw' => ⟨Set.notMem_empty w, (hw w hw').2⟩⟩, fun w hw' => (hw w hw').1⟩
    · rintro ⟨⟨hc, hv, hw⟩, he⟩
      exact ⟨hc, hv, fun w hw' => ⟨he w hw', (hw w hw').2⟩⟩
  unfold StepData.weight
  by_cases ha : p.active ∅ r γ <;>
    by_cases he : ∀ w ∈ memberList γ, w ∉ E <;> simp [h, ha, he]

/-- Integrating a constant over the histories with no excluded word amounts to
dividing the restricted partition function by the full partition function. -/
theorem average_avoiding {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (p : StepData X Y (Site R R) J n) (E : Set p.Word) (r : State X Y n)
    (hw : Measurable (p.weight ∅ r)) (hw₀ : ∀ γ, 0 ≤ p.weight ∅ r γ)
    (hZ : 0 ≤ p.Z ∅ r) (C : ℝ) :
    (∫ γ, (if ∀ w ∈ memberList γ, w ∉ E then C else 0) ∂p.π ∅ r) =
      C * (p.Z E r / p.Z ∅ r) := by
  classical
  change (∫ γ, _ ∂(p.weights ∅).reference.withDensity
    (fun γ => ENNReal.ofReal (p.weight ∅ r γ / p.Z ∅ r))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hw.div_const _).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hZeq : p.Z E r = ∫ γ, p.weight E r γ ∂(p.weights ∅).reference := rfl
  rw [hZeq, ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun γ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (hw₀ γ) hZ), weight_restrict p E r γ]
  split_ifs <;> simp [mul_comm]

variable {g : Grid} [LinearOrder g.TestLabel]

private noncomputable def spinCut (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) (v : ℝ) (q : Config g.X 3) : ℝ :=
  ∏ x ∈ Finset.univ.filter (fun x => g.index x ∈ F), χ.f (dist (q x) (S x) / v)

omit [LinearOrder g.TestLabel] in
private theorem smooth_spinCut (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (spinCut F S χ v)) (ambientChart Set.univ) := by
  let R : ℝ → ℝ := fun s => χ.f (s / v)
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := χ.smooth.comp (contDiff_id.div_const _)
  have hflat : ∀ s, 0 ≤ s → s < v/2 → R s = 1 := by
    intro s _ hs
    exact χ.one _ ((div_le_iff₀ hv).mpr (by linarith))
  have hrad := CompactPass.smooth_norm_flat (E := Amb 3) hR (by positivity : 0 < v/2) hflat
  refine (contDiffOn_prod fun x _ => ?_ :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : g.X → Amb 3 =>
        ∏ x ∈ Finset.univ.filter (fun x => g.index x ∈ F), R ‖hat (u x) - (S x : Amb 3)‖)
      (ambientChart Set.univ)).congr ?_
  · intro w hw
    have hhat : ContDiffAt ℝ (⊤ : ℕ∞) (hat (n := 3)) (w x) := CompactPass.hat_at (hw.1 x)
    have hx₀ : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : g.X → Amb 3 => u x) w :=
      (contDiff_apply ℝ (Amb 3) x).contDiffAt
    have hx : ContDiffAt ℝ (⊤ : ℕ∞) ((hat (n := 3)) ∘ (fun u : g.X → Amb 3 => u x)) w :=
      hhat.comp w hx₀
    exact (hrad.contDiffAt.comp w (hx.sub contDiffAt_const)).contDiffWithinAt
  · intro w hw
    unfold normalizedExtension
    rw [dite_eq_left hw.1]
    rfl

omit [LinearOrder g.TestLabel] in
private theorem excluded_measurable (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (F : Finset g.Y) : MeasurableSet {w : p.Word | ¬ Disjoint w.sites F} :=
  HistoryJetInsertion.measurableSet_word_shape (fun s =>
    ¬ Disjoint (s.1.biUnion fun j => (p.rules j).patch) F)

/-- The averaged source density has a smooth normalized extension throughout the fine chart. -/
theorem smooth_source_mean (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ}) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension
        (fun q => ∫ γ, DelSourceDensity D p V F S χ v (q, γ) ∂p.π ∅ (q,V)))
      (ambientChart (chart D.tests.τ)) := by
  let E : Set p.Word := {w | ¬ Disjoint w.sites F}
  have hE : MeasurableSet E := excluded_measurable p F
  obtain ⟨hC, -, hc, hp'⟩ := hp.positive
  have hnorm := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath hC hc hp' g.coarse hR
    g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  have hsm := (HistoryPartitionSmooth.proof 3 le_rfl C P c₀ cPath hC hc hp' g.coarse hR
    g.X g.Y g.TestLabel p hp hs).1
  have hchartV (q : Config g.X 3) (hq : q ∈ chart D.tests.τ) : (q,V) ∈ p.chart := by
    rw [hchart]
    exact hq
  have hsZ (A : Set p.Word) (hA : MeasurableSet A) :
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => p.Z A (q,V)))
        (ambientChart (chart D.tests.τ)) :=
    GradProjectionVariance.contDiffOn_restrict (H := p.Z A ∘ splitState) V (hsm A hA).1
      (fun q hq => hchartV q hq)
  set Z := ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V
  have hcZ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w => normalizedExtension (spinCut F S χ v) w / Z)
        (ambientChart (chart D.tests.τ)) :=
    ((smooth_spinCut F S χ hv).div_const _).mono (fun w hw => ⟨hw.1, trivial⟩)
  refine (hcZ.mul ((hsZ E hE).div (hsZ ∅ MeasurableSet.empty) ?_)).congr ?_
  · rintro w ⟨hw, hwq⟩
    unfold normalizedExtension
    rw [dite_eq_left hw]
    exact (zero_lt_one.trans_le (hnorm.2.2.2.2.2 _ (hchartV _ hwq)).2.1).ne'
  · rintro w ⟨hw, hwq⟩
    simp only [Pi.div_apply, normalizedExtension, dite_eq_left hw]
    let q : Config g.X 3 := fun x => unitSpin (w x) (hw x)
    have hr : (q,V) ∈ p.chart := hchartV q hwq
    have eq : (fun γ => DelSourceDensity D p V F S χ v (q,γ)) =
        fun γ => if ∀ a ∈ memberList γ, a ∉ E then spinCut F S χ v q / Z else 0 := by
      funext γ
      unfold DelSourceDensity
      change DelJointCut p F S χ v (q,γ) / Z = _
      unfold DelJointCut
      simp only [E, Set.mem_ofPred_eq, not_not, spinCut]
      by_cases h : ∀ a ∈ memberList γ, Disjoint a.sites F
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, zero_div]
    change (∫ γ, DelSourceDensity D p V F S χ v (q,γ) ∂p.π ∅ (q,V)) = _
    rw [eq]
    convert average_avoiding p E (q,V)
      (hnorm.2.2.1.comp (measurable_const.prodMk measurable_id)) (hnorm.2.2.2.2.1 _ hr)
      (zero_le_one.trans (hnorm.2.2.2.2.2 _ hr).2.1) (spinCut F S χ v q / Z) using 1
    refine integral_congr_ae (.of_forall fun γ => ?_)
    by_cases h : ∀ a ∈ memberList γ, a ∉ E
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm

/-- The cutoff at the empty history is a smooth function on the nonzero chart. -/
theorem smooth_empty_cut (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun q => DelJointCut p F S χ v (q,Hist.empty)))
      (ambientChart Set.univ) := by
  convert smooth_spinCut F S χ hv using 2
  funext q
  unfold DelJointCut
  have hm : members (Hist.empty : p.Collection) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ => by simp [Hist.empty]
  have hl : memberList (Hist.empty : p.Collection) = [] := by
    rw [memberList, hm]
    simp
  simp only [hl, List.not_mem_nil, false_implies, implies_true, ite_true]
  rfl

end SigmaModel.DelReverseResidualBias
