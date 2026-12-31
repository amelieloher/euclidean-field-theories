module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Grad.ProjectedRegularity.Weighted
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# The mean of a test over the histories of one step (P2:L3499–3503, L1789–1798)

For `GapFinalSmooth` (P2:L6180). At every state the mean over the history law is the quotient of
the weighted integral by the normalizer, since the weights are nonnegative everywhere. Hence the
mean of a bounded measurable test is measurable and has the same bound at every state, and it is
smooth on the chart of the step when the test is smooth.
-/

public section

open MeasureTheory

namespace SigmaModel.GapFinalSmooth

open Compact Hist Grad

section Weight

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ} (d : StepData X Y B J n)

omit [DecidableEq X] [DecidableEq Y] in
/-- The history weight is nonnegative at every state, in or outside the chart. -/
theorem weight_nonneg (E : Set d.Word) (r : State X Y n) (γ : d.Collection) :
    0 ≤ d.weight E r γ := by
  classical
  unfold StepData.weight
  split_ifs with h
  · refine mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun a ha => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (h.2.2 g hg).2.le
  · exact le_rfl

end Weight

section Mean

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] {R n : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The normalizer is nonnegative at every state. -/
private theorem Z_nonneg (r : State X Y n) : 0 ≤ d.Z ∅ r :=
  integral_nonneg fun γ => weight_nonneg d ∅ r γ

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The history law has mass at most one at every state. -/
private theorem law_univ_le (r : State X Y n) : d.π ∅ r Set.univ ≤ 1 := by
  change ((d.weights ∅).reference.withDensity fun γ =>
    ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r)) Set.univ ≤ 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  by_cases hi : Integrable (d.weight ∅ r) (d.weights ∅).reference
  · rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (.of_forall fun γ => div_nonneg (weight_nonneg d ∅ r γ) (Z_nonneg d r)),
      integral_div]
    exact ENNReal.ofReal_le_one.mpr (div_self_le_one _)
  · have h0 : d.Z ∅ r = 0 := integral_undef hi
    simp [h0]

/-- The mean over the histories is bounded by the bound of the test, at every state. -/
theorem norm_historyMean_le {f : Config X n → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ q, ‖f q‖ ≤ M)
    (r : State X Y n) : ‖historyMean d f r‖ ≤ M := by
  have : IsFiniteMeasure (d.π ∅ r) := ⟨(law_univ_le d r).trans_lt ENNReal.one_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (C := M) (.of_forall fun γ => hf _)).trans
    (mul_le_of_le_one_right hM ?_)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using law_univ_le d r)

variable {C c₀ cPath : ℝ} {P : ℕ}

/-- The mean as a quotient, at every state. -/
private theorem historyMean_eq (hw : Measurable (Function.uncurry (d.weights ∅).weight))
    (f : Config X n → ℂ) (r : State X Y n) :
    historyMean d f r = (d.Z ∅ r)⁻¹ •
      ∫ γ, d.weight ∅ r γ • f (Collection.undo γ r).1 ∂(d.weights ∅).reference := by
  have hm : Measurable fun γ => ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r) :=
    ((hw.comp (measurable_const.prodMk measurable_id)).div_const _).ennreal_ofReal
  change ∫ γ, f (Collection.undo γ r).1 ∂((d.weights ∅).reference.withDensity fun γ =>
    ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  change (ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r)).toReal • f (Collection.undo γ r).1 =
    (d.Z ∅ r)⁻¹ • d.weight ∅ r γ • f (Collection.undo γ r).1
  rw [ENNReal.toReal_ofReal (div_nonneg (weight_nonneg d ∅ r γ) (Z_nonneg d r)), smul_smul,
    div_eq_inv_mul]

/-- The mean of a measurable test over the histories is a measurable function of the state. -/
theorem measurable_historyMean (hn : 3 ≤ n) (hR : 3 ≤ R) (rp : RuleProperties d C P c₀ cPath)
    (rs : RuleSmooth d C P) {f : Config X n → ℂ} (hf : Measurable f) :
    Measurable (historyMean d f) := by
  obtain ⟨hfin, -, hw, hu, -, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath rp.positive.1
    rp.positive.2.2.1 rp.positive.2.2.2 R hR X Y J d rp rs ∅ MeasurableSet.empty
  have := hfin
  have hZ : Measurable fun r => d.Z ∅ r :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (d.weights ∅).reference)).measurable
  have hF : StronglyMeasurable (Function.uncurry fun (r : State X Y n) (γ : d.Collection) =>
      d.weight ∅ r γ • f (Collection.undo γ r).1) :=
    (hw.smul (hf.comp hu)).stronglyMeasurable
  rw [funext (historyMean_eq d hw f)]
  exact hZ.inv.smul (hF.integral_prod_right' (ν := (d.weights ∅).reference)).measurable

/-- The mean over the histories of a test which is smooth near the fine fields of the chart is
smooth on the chart of the step. -/
theorem smooth_historyMean (hn : 3 ≤ n) (hR : 3 ≤ R) (rp : RuleProperties d C P c₀ cPath)
    (rs : RuleSmooth d C P) {f : Config X n → ℂ} (hfm : Measurable f) {M : ℝ}
    (hM : ∀ q, ‖f q‖ ≤ M) {W : Set (Config X n)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart W))
    (hchart : ∀ r ∈ d.chart, r.1 ∈ W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean d f ∘ splitState))
      (ambientChart (splitState ⁻¹' d.chart)) := by
  obtain ⟨-, -, hw, hu, -, hr⟩ := HistoryNormalisation.proof n hn C P c₀ cPath rp.positive.1
    rp.positive.2.2.1 rp.positive.2.2.2 R hR X Y J d rp rs ∅ MeasurableSet.empty
  -- the weighted integrals of real linear components of the test
  have hA (ℓ : ℂ →L[ℝ] ℝ) : SmoothOn (fun r => ∫ γ, d.weight ∅ r γ *
      ℓ (f (Collection.undo γ r).1) ∂(d.weights ∅).reference) d.chart := by
    refine GradProjectedRegularity.smoothOn_average d hn hR rp rs (f := fun q => ℓ (f q)) hW ?_
      hchart
    refine (ℓ.contDiff.comp_contDiffOn hf).congr fun v hv => ?_
    obtain ⟨h0, -⟩ := hv
    simp [normalizedExtension, h0]
  have hZ : SmoothOn (fun r => d.Z ∅ r) d.chart := by
    have h := GradProjectedRegularity.smoothOn_average d hn hR rp rs
      (f := fun _ : Config X n => (1 : ℝ)) hW (by
        refine (contDiff_const (c := (1 : ℝ))).contDiffOn.congr fun v hv => ?_
        obtain ⟨h0, -⟩ := hv
        simp [normalizedExtension, h0]) hchart
    simp only [mul_one] at h
    exact h
  have hZ0 : ∀ v ∈ ambientChart (splitState ⁻¹' d.chart),
      normalizedExtension ((fun r => d.Z ∅ r) ∘ splitState) v ≠ 0 := by
    rintro v ⟨h0, hv⟩
    rw [normalizedExtension, dite_eq_left h0]
    exact (zero_lt_one.trans_le (hr _ hv).2.1).ne'
  have hc {u : (X ⊕ Y → Amb n) → ℝ} {s : Set (X ⊕ Y → Amb n)} (h : ContDiffOn ℝ (⊤ : ℕ∞) u s) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (u v : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h
  refine ((hc (ContDiffOn.inv hZ hZ0)).mul
    ((hc (hA Complex.reCLM)).add
      ((contDiffOn_const (c := Complex.I)).mul (hc (hA Complex.imCLM))))).congr ?_
  rintro v ⟨h0, hv⟩
  simp only [Pi.inv_apply, normalizedExtension, dite_eq_left h0, Function.comp_apply]
  set r := splitState fun x => unitSpin (v x) (h0 x)
  have hm : Measurable fun γ => f (Collection.undo γ r).1 :=
    (hfm.comp hu).comp (measurable_prodMk_left (x := r))
  have hi : Integrable (fun γ => d.weight ∅ r γ • f (Collection.undo γ r).1)
      (d.weights ∅).reference :=
    (hr r hv).1.smul_bdd M hm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hM _)
  have hre := Complex.reCLM.integral_comp_comm hi
  have him := Complex.imCLM.integral_comp_comm hi
  simp only [map_smul, smul_eq_mul] at hre him
  rw [historyMean_eq d hw, Complex.real_smul, hre, him, mul_comm Complex.I]
  exact congrArg _ (Complex.re_add_im _).symm

end Mean

section Spin

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [LinearOrder J] {R n : ℕ}
  [NeZero R] (d : StepData X Empty (Site R R) J n) {C c₀ cPath : ℝ} {P : ℕ}

/-- The same without an observation: the mean, as a function of the spins, is smooth on the
open set which is the chart of the step. -/
theorem smooth_historyMean_spin (hn : 3 ≤ n) (hR : 3 ≤ R) (rp : RuleProperties d C P c₀ cPath)
    (rs : RuleSmooth d C P) {f : Config X n → ℂ} (hfm : Measurable f) {M : ℝ}
    (hM : ∀ q, ‖f q‖ ≤ M) {W : Set (Config X n)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart W))
    (hchart : d.chart = {r | r.1 ∈ W}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q => historyMean d f (q, noObservation))
      (ambientChart W) := by
  have h := smooth_historyMean d hn hR rp rs hfm hM hW hf (fun r hr => by rwa [hchart] at hr)
  let E : (X → Amb n) → (X ⊕ Empty → Amb n) := fun v => Sum.elim v fun e => e.elim
  have hE : ContDiff ℝ (⊤ : ℕ∞) E := by
    refine contDiff_pi.mpr fun z => ?_
    cases z with
    | inl x => exact contDiff_apply ℝ (Amb n) x
    | inr e => exact e.elim
  have hne (v : X → Amb n) (h0 : ∀ x, v x ≠ 0) : ∀ z, E v z ≠ 0 := by
    intro z
    cases z with
    | inl x => exact h0 x
    | inr e => exact e.elim
  have hsplit (v : X → Amb n) (h0 : ∀ x, v x ≠ 0) :
      splitState (fun z => unitSpin (E v z) (hne v h0 z)) =
        (fun x => unitSpin (v x) (h0 x), noObservation) := by
    refine Prod.ext rfl ?_
    funext e
    exact e.elim
  have hmaps : Set.MapsTo E (ambientChart W) (ambientChart (splitState ⁻¹' d.chart)) := by
    rintro v ⟨h0, hv⟩
    refine ⟨hne v h0, ?_⟩
    rw [Set.mem_preimage, hsplit v h0, hchart]
    exact hv
  refine (h.comp hE.contDiffOn hmaps).congr ?_
  rintro v ⟨h0, -⟩
  unfold normalizedExtension
  rw [Function.comp_apply, dite_eq_left h0, dite_eq_left (hne v h0), Function.comp_apply,
    hsplit v h0]

end Spin

end SigmaModel.GapFinalSmooth
