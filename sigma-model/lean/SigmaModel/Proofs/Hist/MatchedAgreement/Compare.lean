module

public import SigmaModel.Proofs.Hist.MatchedAgreement.Transport
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.InverseSupport.Main

/-!
# The two restricted laws on the retained space (P2:L2176–2180)

Both laws, restricted to the quarter neighbourhood and the common size limit, are written on
the retained collections. The two history weights are within a factor `e^ε` of each other, where
`ε` is the energy error at half the margin, and the difference of the laws is linear in `ε`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedAgreement

variable {X Y J X' Y' J' : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  {R R' n : ℕ} [NeZero R] [NeZero R']
  {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
  {m : Compact.Match A A' l}
  {p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem weight_of_active {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (h : d.active E r γ) :
    d.weight E r γ = Real.exp (d.exponent r γ) *
      ((memberList γ).map fun g => d.localWeight g r).prod := by
  unfold StepData.weight
  exact ite_eq_left h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem weight_of_inactive {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (h : ¬d.active E r γ) : d.weight E r γ = 0 := by
  unfold StepData.weight
  exact ite_eq_right h

/-- The two history weights of matched retained collections are comparable. -/
theorem weight_compare {C α : ℝ} {P sStar : ℕ} {c₀ cPath : ℝ} (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcP : 0 < cPath) (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hprop : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (hprop' : RuleProperties d' C P c₀ cPath) (hsm' : RuleSmooth d' C P)
    (henergy : MatchedEnergy d d' p C P α sStar) (hbb : d'.b = d.b) (hs : sStar ≤ l / 2)
    {N : Finset (Site R R)} {N' : Finset (Site R' R')}
    (hN : N ⊆ Compact.neighbourhood A (l / 4)) (hN' : N' ⊆ Compact.neighbourhood A' (l / 4))
    (e : RetainedMatch d d' p N N')
    {E : Set d.Word} {E' : Set d'.Word} (hexcl : e.exclusions d d' p E E')
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (hag : p.agree r r') (x : retainedCollections d N (min d.cap d'.cap)) {ε : ℝ}
    (hε : C * d.b ^ (P + 1) * A.card * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (-α * ((l / 2 : ℕ) : ℝ)) ≤ ε) :
    d'.weight (E' ∪ outside d' N' (min d.cap d'.cap)) r' (e.collections x).val ≤
        Real.exp ε * d.weight (E ∪ outside d N (min d.cap d'.cap)) r x.val ∧
      d.weight (E ∪ outside d N (min d.cap d'.cap)) r x.val ≤
        Real.exp ε *
          d'.weight (E' ∪ outside d' N' (min d.cap d'.cap)) r' (e.collections x).val := by
  have hact := retained_active e hexcl x hr hr' hag
  by_cases ha : d.active (E ∪ outside d N (min d.cap d'.cap)) r x.val
  swap
  · rw [weight_of_inactive ha, weight_of_inactive fun h => ha (hact.mpr h), mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have ha' := hact.mp ha
  have hu : Collection.undo x.val r ∈ d.chart :=
    ((HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hprop hsm).1
      r hr x.val ha.2.1 fun g hg => subset_closure (ha.2.2 g hg).2).1
  have hu' : Collection.undo (e.collections x).val r' ∈ d'.chart :=
    ((HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R' hR' X' Y' J' d' hprop'
      hsm').1 r' hr' _ ha'.2.1 fun g hg => subset_closure (ha'.2.2 g hg).2).1
  have hdiff := abs_le.mp
    ((retained_energy hprop hprop' henergy hbb hs hN hN' e x hr hr' hag hu hu').trans hε)
  have hpos : 0 ≤ ((memberList x.val).map fun g => d.localWeight g r).prod := by
    refine List.prod_nonneg fun y hy => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact (ha.2.2 g hg).2.le
  rw [weight_of_active ha, weight_of_active ha', ← retained_prod e x hag, ← mul_assoc,
    ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hdiff.1])) hpos,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hdiff.2])) hpos⟩

/-- A test bounded by one has a mean of norm at most one. -/
theorem norm_mean_le_one {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {G : S → ℂ} (hG : ∀ x, ‖G x‖ ≤ 1) : ‖∫ x, G x ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hG)

/-- The difference of the two restricted laws. -/
theorem compare_restricted {C α : ℝ} {P sStar : ℕ} {c₀ cPath : ℝ} (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcP : 0 < cPath) (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hprop : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (hprop' : RuleProperties d' C P c₀ cPath) (hsm' : RuleSmooth d' C P)
    (henergy : MatchedEnergy d d' p C P α sStar) (hbb : d'.b = d.b) (hs : sStar ≤ l / 2)
    {N : Finset (Site R R)} {N' : Finset (Site R' R')}
    (hN : N ⊆ Compact.neighbourhood A (l / 4)) (hN' : N' ⊆ Compact.neighbourhood A' (l / 4))
    (e : RetainedMatch d d' p N N')
    {E : Set d.Word} {E' : Set d'.Word} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hexcl : e.exclusions d d' p E E')
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (hag : p.agree r r') {F : d.Collection → ℂ} {F' : d'.Collection → ℂ} (hF : Measurable F)
    (hF1 : ∀ γ, ‖F γ‖ ≤ 1) (hF1' : ∀ γ, ‖F' γ‖ ≤ 1)
    (htest : ∀ γ, F γ.val = F' (e.collections γ).val) :
    ‖(∫ γ, F γ ∂d.π (E ∪ outside d N (min d.cap d'.cap)) r) -
        ∫ γ, F' γ ∂d'.π (E' ∪ outside d' N' (min d.cap d'.cap)) r'‖ ≤
      2 * Real.exp 2 * (C * d.b ^ (P + 1) * A.card * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (-α * ((l / 2 : ℕ) : ℝ))) := by
  have hEo : MeasurableSet (E ∪ outside d N (min d.cap d'.cap)) :=
    hE.union (measurableSet_outside d N _)
  have hEo' : MeasurableSet (E' ∪ outside d' N' (min d.cap d'.cap)) :=
    hE'.union (measurableSet_outside d' N' _)
  obtain ⟨-, -, hwm, -, hw0, hN1⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hprop hsm _ hEo
  obtain ⟨-, -, hwm', -, hw0', hN2⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R' hR' X' Y' J' d' hprop' hsm' _
      hEo'
  obtain ⟨-, hZ, hprob, -⟩ := hN1 r hr
  obtain ⟨-, hZ', hprob', -⟩ := hN2 r' hr'
  have L1 := law_on_set d _ r (hwm.comp measurable_prodMk_left) (hw0 r hr)
    (zero_le_one.trans hZ) (measurableSet_retained d N (min d.cap d'.cap))
    (ae_mem_retained d (fun j => have := (hprop.normalized j).1; inferInstance) E r N _) F
  have L2 := law_on_set d' _ r' (hwm'.comp measurable_prodMk_left) (hw0' r' hr')
    (zero_le_one.trans hZ') (measurableSet_retained d' N' (min d.cap d'.cap))
    (ae_mem_retained d' (fun j => have := (hprop'.normalized j).1; inferInstance) E' r' N' _)
    F'
  have move : ∀ g : retainedCollections d' N' (min d.cap d'.cap) → ℂ,
      (∫ x, g (e.collections x) ∂retainedReference d N (min d.cap d'.cap)) =
        ∫ y, g y ∂retainedReference d' N' (min d.cap d'.cap) :=
    fun g => e.reference.integral_comp e.collections.measurableEmbedding g
  have moveR : ∀ g : retainedCollections d' N' (min d.cap d'.cap) → ℝ,
      (∫ x, g (e.collections x) ∂retainedReference d N (min d.cap d'.cap)) =
        ∫ y, g y ∂retainedReference d' N' (min d.cap d'.cap) :=
    fun g => e.reference.integral_comp e.collections.measurableEmbedding g
  have Zw : (∫ x, d.weight (E ∪ outside d N (min d.cap d'.cap)) r x.val
        ∂retainedReference d N (min d.cap d'.cap)) =
      d.Z (E ∪ outside d N (min d.cap d'.cap)) r := L1.2
  have Zw' : (∫ x, d'.weight (E' ∪ outside d' N' (min d.cap d'.cap)) r' (e.collections x).val
        ∂retainedReference d N (min d.cap d'.cap)) =
      d'.Z (E' ∪ outside d' N' (min d.cap d'.cap)) r' :=
    (moveR fun y => d'.weight (E' ∪ outside d' N' (min d.cap d'.cap)) r' y.val).trans L2.2
  have I1 : (∫ γ, F γ ∂d.π (E ∪ outside d N (min d.cap d'.cap)) r) =
      ∫ x, ((d.weight (E ∪ outside d N (min d.cap d'.cap)) r x.val /
        d.Z (E ∪ outside d N (min d.cap d'.cap)) r : ℝ) : ℂ) * F x.val
          ∂retainedReference d N (min d.cap d'.cap) := L1.1
  have I2 : (∫ γ, F' γ ∂d'.π (E' ∪ outside d' N' (min d.cap d'.cap)) r') =
      ∫ x, ((d'.weight (E' ∪ outside d' N' (min d.cap d'.cap)) r' (e.collections x).val /
        d'.Z (E' ∪ outside d' N' (min d.cap d'.cap)) r' : ℝ) : ℂ) * F x.val
          ∂retainedReference d N (min d.cap d'.cap) := by
    refine L2.1.trans ((move fun y =>
      ((d'.weight (E' ∪ outside d' N' (min d.cap d'.cap)) r' y.val /
        d'.Z (E' ∪ outside d' N' (min d.cap d'.cap)) r' : ℝ) : ℂ) * F' y.val).symm.trans ?_)
    exact integral_congr_ae (ae_of_all _ fun x => congrArg _ (htest x).symm)
  have hε : 0 ≤ C * d.b ^ (P + 1) * A.card * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (-α * ((l / 2 : ℕ) : ℝ)) := by
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hb0 : 0 ≤ d.b := zero_le_one.trans hprop.positive.2.1
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hb0 _))
      (Nat.cast_nonneg _)) (sq_nonneg _)) (Real.exp_pos _).le
  have hww := fun x => weight_compare hn hC hc₀ hcP hR hR' hprop hsm hprop' hsm' henergy hbb
    hs hN hN' e hexcl hr hr' hag x le_rfl
  refine linear_of_exp hε ?_ ?_
  · have hZpos := Zw ▸ zero_lt_one.trans_le hZ
    have hZpos' := Zw' ▸ zero_lt_one.trans_le hZ'
    have h := norm_normalized_sub_le
      (Integrable.of_integral_ne_zero hZpos.ne') (Integrable.of_integral_ne_zero hZpos'.ne')
      (fun x => hw0 r hr x.val) (fun x => hw0' r' hr' _) (fun x => (hww x).1)
      (fun x => (hww x).2) hZpos hZpos'
      (hF.comp measurable_subtype_coe).aestronglyMeasurable fun x => hF1 _
    rw [Zw, Zw'] at h
    rw [I1, I2]
    exact h
  · exact (norm_sub_le _ _).trans ((add_le_add (norm_mean_le_one _ hF1)
      (norm_mean_le_one _ hF1')).trans (by norm_num))

end SigmaModel.HistoryMatchedAgreement
