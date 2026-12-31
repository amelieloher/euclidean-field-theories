module

public import SigmaModel.Proofs.Del.ReverseDensity.Geometry
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# The hypotheses of u.del.reverseDensity on one grid, and its conclusions for one pair
(P2:L3778–3808): the matched rotations, the restricted transport, the mass of the
restriction and the accuracy on `W`.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.HistoryLocalAgreement
open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDensity

variable {g : Grid} [LinearOrder g.TestLabel]

/-- The facts on one grid used for every pair of coarse fields. -/
structure Setting (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (S : Config g.Y 3 → Config g.X 3) (C : ℝ) (Q : ℕ) (c₀ cPath θ : ℝ) (alloc : Allocation g)
    (j : ℕ) (Ct ct atail : ℝ) : Prop where
  legal : g.Legal
  L10 : 10 ≤ g.L
  valid : D.tests.Valid
  rules : RuleProperties p C Q c₀ cPath
  step : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc
  b : D.b = p.b
  Z : p.Z ∅ = D.Z
  guards : CutoffGuards (R := g.coarse) (n := 3) D.tests
  loc_centres : g.LocalCentres D.tests.τ j D.centres
  centres_close : ∀ V ∈ chart (4 * D.tests.τ), ∀ x,
    ‖(D.centres V x : Amb 3) - S V x‖ ≤ Real.sqrt (D.tests.kpen * D.tests.δ) / 8 ∧
      Real.sqrt (D.tests.kpen * D.tests.δ) / 8 < D.tests.σ / 2
  tail : DelResidualControl D S Ct ct atail
  facts : DelPairedReverse.StepFacts D p
  finite : IsFiniteMeasure (p.weights ∅).reference
  weight : Measurable (Function.uncurry (p.weights ∅).weight)
  Z_pos : ∀ r ∈ p.chart, 0 < p.Z ∅ r
  prob : ∀ r ∈ p.chart, IsProbabilityMeasure (p.π ∅ r)
  support : ∀ r ∈ p.output, ∀ γ, p.active ∅ r γ → Collection.undo γ r ∈ p.chart
  factor : ∀ U ∈ chart D.tests.τ,
    0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z U
  incoming : ContinuousOn D.incoming.U (chart D.tests.τ)
  Zm : Measurable D.Z

namespace Setting

variable {D : ConditionalData g 2} {p : StepData g.X g.Y g.Y g.TestLabel 3}
  {S : Config g.Y 3 → Config g.X 3} {C : ℝ} {Q : ℕ} {c₀ cPath θ : ℝ} {alloc : Allocation g}
  {j : ℕ} {Ct ct atail : ℝ} (H : Setting D p S C Q c₀ cPath θ alloc j Ct ct atail)
include H

theorem mem_chart {V : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T) :
    V ∈ chart D.tests.τ :=
  DelPairedReverse.chart_of_Ecut H.valid H.guards.2.1 hV

theorem mono_chart_mul {U : Config g.Y 3} (hU : U ∈ chart D.tests.τ) {k : ℝ} (hk : 1 ≤ k) :
    U ∈ chart (k * D.tests.τ) := by
  have hτ : 0 < D.tests.τ := H.valid.2.2.2.2.1
  exact fun f => (hU f).trans_le (le_mul_of_one_le_left hτ.le hk)

theorem continuousOn_minima (x : g.X) :
    ContinuousOn (fun V => S V x) (chart (8 * D.tests.τ)) :=
  H.tail.1 x

/-- The minima move little away from the change of the coarse field. -/
theorem minima_decay (hCt : 0 ≤ Ct) (hat : 0 ≤ atail) {A : Finset g.Y} (hA : A.Nonempty)
    {V V' : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T)
    (hV' : Ecut D.tests.rate V' < 8 * D.tests.T) (hag : agreesOff A V V') (w : ℕ) (x : g.X)
    (hx : g.index x ∉ Compact.neighbourhood A w) :
    dist (S V x) (S V' x) ≤ Ct * Real.exp (-atail * w) := by
  have h := H.tail.2.1 V V' hV hV' A hA hag x
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCt)
  have h1 := far_setDistance A hA w _ hx
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left h1 hat

theorem matchRot_eq {P : Finset g.Y} {V V' : Config g.Y 3} (hV : V ∈ chart D.tests.τ)
    (hV' : V' ∈ chart D.tests.τ) (x : g.X) (hx : g.index x ∈ P) :
    matchRot D.tests.τ S P V V' x = shortRot (S V x) (S V' x) := by
  unfold matchRot
  rw [ite_eq_left hx, safeSpins_eq (H.mono_chart_mul hV (by norm_num : (1:ℝ) ≤ 8)),
    safeSpins_eq (H.mono_chart_mul hV' (by norm_num : (1:ℝ) ≤ 8))]

omit H [LinearOrder g.TestLabel] in
theorem matchRot_fix {τ : ℝ} (P : Finset g.Y) (V V' : Config g.Y 3) (x : g.X)
    (hx : g.index x ∉ P) (s : Sph 3) : rotSpin (matchRot τ S P V V' x) s = s := by
  have h : matchRot τ S P V V' x = LinearIsometryEquiv.refl ℝ (Amb 3) := ite_eq_right hx
  rw [h]
  exact Subtype.ext rfl

theorem matchRot_move {P : Finset g.Y} {V V' : Config g.Y 3} (hV : V ∈ chart D.tests.τ)
    (hV' : V' ∈ chart D.tests.τ) (x : g.X) (hx : g.index x ∈ P) :
    rotSpin (matchRot D.tests.τ S P V V' x) (S V x) = S V' x := by
  rw [H.matchRot_eq hV hV' x hx]
  exact rotSpin_shortRot _ _

/-- The data of one pair of coarse fields. -/
theorem pairFacts {A W : Finset g.Y} {w : ℕ} (hw : 3 ≤ w) (hj : 2 * j ≤ w) {v : ℝ}
    (hv : 0 < v) (hvr : v ≤ Real.sqrt (D.tests.kpen * D.tests.δ) / 8)
    (hvσ : v ≤ D.tests.σ / 4) {V V' : Config g.Y 3}
    (hV : Ecut D.tests.rate V < 8 * D.tests.T) (hV' : Ecut D.tests.rate V' < 8 * D.tests.T)
    (hag : agreesOff A V V') :
    PairFacts D p S V V' (Compact.neighbourhood A w) (Compact.neighbourhood A (2 * w) ∪ W) v
      (matchRot D.tests.τ S (Compact.neighbourhood A w) V V') C Q c₀ cPath θ alloc := by
  have hVm := H.mem_chart hV
  have hVm' := H.mem_chart hV'
  have h4 : (1:ℝ) ≤ 4 := by norm_num
  have hkδ : 0 < D.tests.kpen * D.tests.δ :=
    mul_pos H.valid.2.1 H.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr : Real.sqrt (D.tests.kpen * D.tests.δ) / 8 < D.tests.σ / 2 :=
    (H.centres_close V (H.mono_chart_mul hVm h4) 0).2
  have hsub : Compact.neighbourhood A w ⊆ Compact.neighbourhood A (2 * w) :=
    DelPairedReverse.nbhd_mono A (by omega)
  refine
    { valid := H.valid
      rules := H.rules
      step := H.step
      b := H.b
      Z := H.Z
      Z_pos := H.Z_pos
      support := H.support
      V_mem := hVm
      V'_mem := hVm'
      V_cut := hV
      V'_cut := hV'
      sub := hsub.trans Finset.subset_union_left
      fixed := fun x hx => matchRot_fix _ _ _ x hx
      move := H.matchRot_move hVm hVm'
      agree := fun Y hY => hag Y fun h => hY (DelPairedReverse.self_nbhd A w h)
      centres := fun x hx => centres_local H.loc_centres A hj V V' hag x hx
      close := fun x => (H.centres_close V (H.mono_chart_mul hVm h4) x).1
      close' := fun x => (H.centres_close V' (H.mono_chart_mul hVm' h4) x).1
      bonds := fun f hf => by
        have h := bond_blocks H.legal H.L10 A hw f hf
        exact ⟨Finset.subset_union_left h.1, Finset.subset_union_left h.2⟩
      v_pos := hv
      flatσ := by linarith
      flatδ := ?_ }
  have h3 : (Real.sqrt (D.tests.kpen * D.tests.δ))^2 = D.tests.kpen * D.tests.δ :=
    Real.sq_sqrt hkδ.le
  have h5 : (v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8)^2 ≤
      (Real.sqrt (D.tests.kpen * D.tests.δ) / 4)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith

/-- The restricted transport of the pair. -/
theorem restricted {A W : Finset g.Y} {w : ℕ} (hw : 3 ≤ w) {v : ℝ} {V V' : Config g.Y 3}
    (P : PairFacts D p S V V' (Compact.neighbourhood A w)
      (Compact.neighbourhood A (2 * w) ∪ W) v
      (matchRot D.tests.τ S (Compact.neighbourhood A w) V V') C Q c₀ cPath θ alloc)
    (I : IncrementData g) (Iφ : I.φ = D.φ) (IU : I.U = D.incoming.U) (Iτ : I.τ = D.tests.τ)
    (Is : I.s₀ ≤ w) (hvτ : v ≤ D.tests.τ / 100) {χ : PassProfile (1/2) 1} {eps K : ℝ}
    (hagr : 3 * ((g.L:ℝ)+1)^2 * (Compact.neighbourhood A (2 * w)).card *
      Real.exp (-I.agr * w) ≤ eps / 32)
    (hK : 4 * (I.S + 2 * I.M) * ((g.L:ℝ)+1)^2 + 16 ≤ K) (hI0 : 0 ≤ I.S + 2 * I.M)
    (hKv : K * (Compact.neighbourhood A (2 * w)).card * v ≤ eps / 32) :
    ∃ a : ℝ, DelRestrictedTransport D p S V V' (Compact.neighbourhood A w)
      (Compact.neighbourhood A (2 * w) ∪ W) eps v χ
      (rotEquiv (matchRot D.tests.τ S (Compact.neighbourhood A w) V V')) a := by
  set P₀ := Compact.neighbourhood A w with hP₀
  set P₁ := Compact.neighbourhood A (2 * w) with hP₁
  set O := matchRot D.tests.τ S P₀ V V' with hO
  have hv0 := P.v_pos
  have s01 : P₀ ⊆ P₁ := DelPairedReverse.nbhd_mono A (by omega)
  have hnear : ∀ x ∈ Compact.neighbourhood (fineSites P₀) w, g.index x ∈ P₁ :=
    fun x hx => close_blocks H.legal H.L10 A hw x hx
  have hfine : ∀ R : Finset g.Y,
      ((fineSites R).card : ℝ) ≤ (R.card:ℝ) * ((g.L:ℝ)+1)^2 := by
    intro R
    have h := card_fineSites_le H.legal R
    exact_mod_cast h
  have hbound : 3 * (fineSites P₀).card * Real.exp (-I.agr * w) +
      4 * (I.S + 2 * I.M) * (Compact.neighbourhood (fineSites P₀) w).card * v +
      16 * P₀.card * v ≤ eps/16 := by
    have h01 : (P₀.card:ℝ) ≤ P₁.card := by exact_mod_cast Finset.card_le_card s01
    have h1 : ((fineSites P₀).card : ℝ) ≤ (P₁.card:ℝ) * ((g.L:ℝ)+1)^2 :=
      (hfine P₀).trans (mul_le_mul_of_nonneg_right h01 (by positivity))
    have h2 : ((Compact.neighbourhood (fineSites P₀) w).card : ℝ) ≤
        (P₁.card:ℝ) * ((g.L:ℝ)+1)^2 := by
      refine le_trans ?_ (hfine P₁)
      refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hnear x hx⟩
    have h3 : 3 * ((fineSites P₀).card:ℝ) * Real.exp (-I.agr * w) ≤ eps/32 := by
      refine le_trans ?_ hagr
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith
    have h4 : 4 * (I.S + 2 * I.M) * (Compact.neighbourhood (fineSites P₀) w).card * v +
        16 * P₀.card * v ≤ K * P₁.card * v := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hv0.le
      have h5 := mul_le_mul_of_nonneg_left h2
        (show (0:ℝ) ≤ 4 * (I.S + 2 * I.M) by positivity)
      have h6 := mul_le_mul_of_nonneg_right hK (show (0:ℝ) ≤ P₁.card by positivity)
      have h7 := mul_le_mul_of_nonneg_left h01 (show (0:ℝ) ≤ 16 by norm_num)
      linear_combination h5 + h6 + h7
    linarith
  have hshape : ∀ x, g.index x ∈ P₀ →
      ‖(O x).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Amb 3)‖ = dist (S V x) (S V' x) := by
    intro x hx
    rw [hO, H.matchRot_eq P.V_mem P.V'_mem x hx]
    exact norm_shortRot_sub_id _ _
  have hosc := P.oscillation I Iφ IU Iτ (χ := χ) (w := w) Is hvτ
    (fun x hx => Finset.subset_union_left (hnear x hx)) hbound (rotEquiv O) (fun _ => rfl)
  have hmp : MeasurePreserving (rotField O) (productUnif g.X 3) (productUnif g.X 3) :=
    Bg.ProductRotation.proof 3 O
  exact P.transport H.facts H.incoming H.Zm H.finite H.weight (H.factor V P.V_mem)
    (H.factor V' P.V'_mem) hshape hmp hosc

/-- The mass of the restriction and the accuracy of the two fields on `W`. -/
theorem mass_accuracy {P₀ F W : Finset g.Y} {v δ μ₀ acc : ℝ} {V V' : Config g.Y 3}
    {O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3}
    (P : PairFacts D p S V V' P₀ F v O C Q c₀ cPath θ alloc) (hW : W ⊆ F) (hδ : 0 ≤ δ)
    (hδv : δ ≤ v / 4) (hvacc : v ≤ acc / 2) (hμ : μ₀ ≤ 1 / 2)
    (hdec : ∀ x, g.index x ∉ P₀ → dist (S V x) (S V' x) ≤ δ)
    (hbad : ∀ U : Config g.Y 3, Ecut D.tests.rate U < 8 * D.tests.T →
      (DelJointDraw D p U).real (badDraw p F (S U) (v/4)) ≤ μ₀)
    (χ : PassProfile (1/2) 1) :
    let ψ₀ := DelJointCut p F (S V) χ v
    let ψ₁ := fun z : Config g.X 3 × p.Collection => ψ₀ ((rotEquiv O).symm z.1, z.2)
    let Z₀ := ∫ z, ψ₀ z ∂DelJointDraw D p V
    let Z₁ := ∫ z, ψ₁ z ∂DelJointDraw D p V'
    0 < Z₀ ∧ 0 < Z₁ ∧ min Z₀ Z₁ ≥ 1 - μ₀ ∧
      (∀ z, 0 < ψ₀ z → ∀ x, g.index x ∈ W →
        dist (z.1 x) (S V x) ≤ acc ∧ dist (rotEquiv O z.1 x) (S V' x) ≤ acc) := by
  intro ψ₀ ψ₁ Z₀ Z₁
  have hv0 := P.v_pos
  have hψm : Measurable ψ₀ :=
    (DelPairedReverse.measurable_cut p F χ v).comp (measurable_const.prodMk measurable_id)
  have hψ01 : ∀ z, 0 ≤ ψ₀ z ∧ ψ₀ z ≤ 1 :=
    fun z => DelPairedReverse.cut_bounds p F (S V) χ v z
  have hunmove : Measurable (fun z : Config g.X 3 × p.Collection =>
      ((rotEquiv O).symm z.1, z.2)) :=
    ((continuous_rotField fun x => (O x).symm).measurable.comp measurable_fst).prodMk
      measurable_snd
  have hgood : ∀ (U : Config g.Y 3) (z : Config g.X 3 × p.Collection),
      z ∉ badDraw p F (S U) (v/4) →
      (∀ a ∈ memberList z.2, Disjoint a.sites F) ∧
        ∀ x, g.index x ∈ F → dist (z.1 x) (S U x) ≤ v/4 := by
    intro U z hz
    refine ⟨fun a ha => ?_, fun x hx => le_of_not_gt fun h => hz (Or.inr ⟨x, hx, h⟩)⟩
    obtain ⟨i, hi⟩ := (DelReverseDensity.mem_memberList z.2 a).1 ha
    by_contra h
    refine hz (Or.inl ⟨i, ?_⟩)
    rw [hi]
    exact Finset.not_disjoint_iff_nonempty_inter.1 h
  have hZ₀ : 1 - μ₀ ≤ Z₀ := by
    have := H.facts.prob V P.V_mem
    refine le_trans (sub_le_sub_left (hbad V P.V_cut) 1) ?_
    refine one_sub_le_integral _ hψm (fun z => (hψ01 z).1) (fun z => (hψ01 z).2)
      (measurableSet_badDraw p F (S V) (v/4)) fun z hz => ?_
    obtain ⟨h1, h2⟩ := hgood V z hz
    exact cut_eq_one p F (S V) χ hv0 z h1 fun x hx => (h2 x hx).trans (by linarith)
  have hZ₁ : 1 - μ₀ ≤ Z₁ := by
    have := H.facts.prob V' P.V'_mem
    refine le_trans (sub_le_sub_left (hbad V' P.V'_cut) 1) ?_
    refine one_sub_le_integral _ (ψ := ψ₁) (hψm.comp hunmove) (fun z => (hψ01 _).1)
      (fun z => (hψ01 _).2) (measurableSet_badDraw p F (S V') (v/4)) fun z hz => ?_
    obtain ⟨h1, h2⟩ := hgood V' z hz
    refine cut_eq_one p F (S V) χ hv0 _ h1 fun x hx => ?_
    have h3 := (dist_rot P.fixed P.move hδ hdec ((rotEquiv O).symm z.1) x).2
    have h4 : rotField O ((rotEquiv O).symm z.1) = z.1 := (rotEquiv O).apply_symm_apply z.1
    rw [h4] at h3
    have := h2 x hx
    change dist ((rotEquiv O).symm z.1 x) (S V x) ≤ v/2
    linarith
  refine ⟨by linarith, by linarith, le_min hZ₀ hZ₁, fun z hz x hx => ?_⟩
  have h := (cut_pos p F (S V) χ hv0 z hz).2 x (hW hx)
  have h1 := (dist_rot P.fixed P.move hδ hdec z.1 x).1
  refine ⟨by linarith, ?_⟩
  change dist (rotField O z.1 x) (S V' x) ≤ acc
  linarith

end Setting

end SigmaModel.DelReverseDensity
