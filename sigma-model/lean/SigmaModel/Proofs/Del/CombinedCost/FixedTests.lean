module

public import SigmaModel.Statements.Del.Combined
public import SigmaModel.Proofs.Del.CombinedCost.Reverse
public import SigmaModel.Proofs.Grad.ProjectedRegularity.Proof
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.JetInsertion.Measurable
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# x.del.combined with the tests fixed before the threshold (P2:L3731–3739, L4528–4533)

`DelCombinedCost.proof` proves `DelCombinedCost.Stmt`. As in the paper, the tests, with reserved
penalties positive from `ε` on, are fixed before `C'` and `b₀` (P2:L984–997, L3525). This is the
order of `GradProjectionOmissions.Stmt`. See `Penalty.lean` for why the input marginal of P2:L3735
needs the positivity of the penalties.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad SigmaModel.Stiff
open SigmaModel.Del
open scoped ENNReal

namespace SigmaModel.DelCombinedCost

/-- The identity weights bound the counting norm, hence serve as coarse metric weights. -/
private theorem countSq_le_metric_one {R n : ℕ} [NeZero R] {Kvel : ℝ} (hK : 0 ≤ Kvel)
    (q : Config (Site R R) n) (v : Site R R → Amb n) :
    countSq v / 2 ≤ metric Kvel (1 : Matrix (Site R R) (Site R R) ℝ) q v := by
  have hrow (x : Site R R) : rowMass (1 : Matrix (Site R R) (Site R R) ℝ) x = 1 := by
    simp [rowMass, Matrix.one_apply]
  have hpair : pairForm (1 : Matrix (Site R R) (Site R R) ℝ) q v = 0 := by
    have h (x y : Site R R) : (1 : Matrix (Site R R) (Site R R) ℝ) x y *
        area (v x) ((q y : Amb n) - (q x : Amb n)) = 0 := by
      rcases eq_or_ne x y with rfl | hxy
      · simp [area]
      · simp [hxy]
    simp [pairForm, h]
  have hedge : 0 ≤ edgeForm q v := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hchord : 0 ≤ chordForm q v :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)
  have h0 : 0 ≤ countSq v := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hmass : ∑ x, rowMass (1 : Matrix (Site R R) (Site R R) ℝ) x * ‖v x‖ ^ 2 =
      countSq v := by
    simp [hrow, countSq]
  unfold metric
  rw [hmass, hpair]
  linarith [mul_nonneg hK hedge]

/-- The sum over the centres of the spatial weights of the block derivatives is bounded by the
gradient cost, P2:L3735. -/
private theorem sum_weighted_blocks_le {R n : ℕ} [NeZero R] {Y : Type*} [Fintype Y]
    (w : Y → Site R R → ℝ) {S : ℝ} (hS : 0 ≤ S) (hw : ∀ x, ∑ o, w o x ≤ S)
    {t : Tests} (hg : CutoffGuards (R := R) (n := n) t) (b Kvel : ℝ)
    (U : Config (Site R R) n → ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (f : Config (Site R R) n → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ q : Config (Site R R) n, q ∈ chart t.τ → ∀ v, Tangent q v →
      countSq v / 2 ≤ metric Kvel W q v ∧ metric Kvel W q v ≤ B * countSq v)
    (hcost : costIntegrable t b Kvel U W f) :
    (∀ o, Integrable (fun q => ∑ x, w o x * complexSiteSq f q x) (compactLaw t b U)) ∧
      ∑ o, ∫ q, ∑ x, w o x * complexSiteSq f q x ∂compactLaw t b U ≤
        S * B * gradientCost t b Kvel U W f := by
  set μ := compactLaw t b U with hμ
  have hsite (x : Site R R) : Integrable (fun q => complexSiteSq f q x) μ := by
    rw [hμ, ← GradProjectionVariance.omittedLaw_empty hg]
    exact hcost.2 x ∅
  have hint (o : Y) : Integrable (fun q => ∑ x, w o x * complexSiteSq f q x) μ :=
    integrable_finsetSum _ fun x _ => (hsite x).const_mul _
  refine ⟨hint, ?_⟩
  have h0 (x : Site R R) : 0 ≤ ∫ q, complexSiteSq f q x ∂μ :=
    integral_nonneg fun q => GradProjectionVariance.siteSq_nonneg f q x
  have h1 : ∑ x, ∫ q, complexSiteSq f q x ∂μ ≤ B * ∫ q, complexDualSq Kvel W f q ∂μ := by
    rw [← integral_finsetSum _ fun x _ => hsite x, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun x _ => hsite x) (hcost.1.const_mul B) ?_
    exact (GradProjectionVariance.ae_compactLaw hg b U).mono fun q hq =>
      (GradProjectionVariance.sum_complexSiteSq_le_dual hB hW f hq.1).2
  have h2 : ∫ q, complexDualSq Kvel W f q ∂μ ≤ gradientCost t b Kvel U W f := by
    rw [gradientCost]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => Real.sSup_nonneg ?_)
    rintro _ ⟨D, -, rfl⟩
    exact integral_nonneg fun q => GradProjectionVariance.siteSq_nonneg f q x
  calc ∑ o, ∫ q, ∑ x, w o x * complexSiteSq f q x ∂μ
      = ∑ x, (∑ o, w o x) * ∫ q, complexSiteSq f q x ∂μ := by
        have h3 (o : Y) : ∫ q, ∑ x, w o x * complexSiteSq f q x ∂μ =
            ∑ x, w o x * ∫ q, complexSiteSq f q x ∂μ := by
          rw [integral_finsetSum _ fun x _ => (hsite x).const_mul _]
          simp only [integral_const_mul]
        simp only [h3]
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ ∑ x, S * ∫ q, complexSiteSq f q x ∂μ :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw x) (h0 x)
    _ = S * ∑ x, ∫ q, complexSiteSq f q x ∂μ := by rw [Finset.mul_sum]
    _ ≤ S * (B * gradientCost t b Kvel U W f) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hB)) hS
    _ = S * B * gradientCost t b Kvel U W f := by ring

/-- **x.del.combined with the tests fixed first** (P2:L3731–3739). The hypotheses and the
conclusion after the choice of `C'` and `b₀` are those of `DelCombinedCost.Stmt`, with
`D.tests = t`. -/
theorem of_fixed_tests :
    ∀ (L : ℕ) (C α c₀ cPath u c Kvel B : ℝ), 10 ≤ L → 1 ≤ C →
    0 < α → 0 < c₀ → 0 < cPath → 0 < u → u ≤ α/16 →
    0 < c → 1 ≤ Kvel → 0 < B →
    ∀ t : Tests, (∀ s ≥ t.ε, 0 < t.B t.δ s) →
    ∀ P sStar : ℕ, ∃ C' b₀ : ℝ, 0 < C' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b → D.tests = t →
      GradObservationInput D p θ alloc C α c₀ cPath P sStar →
    ∀ W, (∀ q : Config g.X 3, q ∈ chart D.tests.τ →
      ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v ∧
        metric Kvel W q v ≤ B*countSq v) →
    ∀ f : Config g.X 3 → ℂ, Measurable f →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let μ := omittedLaw D.tests (D.b*θ) U'
      let R := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D p u o f)
      (∀ o E, Integrable (DelReverseCost D p u c f o) (μ E)) ∧
      ∑ o, sSup (Set.range fun E : Finset g.Y =>
        ∫ V, DelReverseCost D p u c f o V ∂μ E) ≤
          C'*(gradientCost D.tests D.b Kvel D.incoming.U W f + Real.exp (-c*D.b)*R) := by
  intro L C α c₀ cPath u c Kvel B _ hC _ hc₀ hcPath hu huα _ hKvel hB t hres P sStar
  by_cases ht : t.Valid
  swap
  · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
    intro g _ D p θ alloc _ _ htests hin
    obtain ⟨-, -, -, -, -, -, hgf, -⟩ := hin
    exact absurd (htests ▸ hgf.1) ht
  obtain ⟨b₀, hb₀, hgain⟩ := exists_restored_le t ht hres C P c₀ cPath hC hc₀ hcPath
  obtain ⟨Su, hSu, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hu
  have hSu0 : 0 ≤ Su := zero_le_one.trans hSu
  refine ⟨Su * B + 1, b₀, by positivity, hb₀, ?_⟩
  intro g _ D p θ alloc _ hb htests hin W hW f hfm hfs hfi U' μ R
  have hrep := (GradProjectedRegularity.repaired 2 le_rfl g D p θ alloc C α c₀ cPath P sStar
    hin f hfm hfs).2.2.2 Kvel (1 : Matrix g.Y g.Y ℝ) fun V _ v _ =>
      countSq_le_metric_one (zero_le_one.trans hKvel) V v
  have hrem := (hrep.2 u hu huα)
  obtain ⟨hleg, hφ, hθ, hθ', hbp, hZ, hg, hg', hp, hs, _, _, hstep, hS⟩ := hin
  subst htests
  have hcoarse : 3 ≤ g.coarse := hleg.1
  -- the reverse law of the step
  have hS' : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V x => (D.centres V x : Amb 3)))
      (ambientChart (chart D.tests.τ)) := by
    have hτ : 0 < D.tests.τ := hg.1.2.2.2.2.1
    exact hS.mono fun v ⟨h0, hv⟩ => ⟨h0, fun e => (hv e).trans (by linarith)⟩
  obtain ⟨-, -, hV, -, hmeas, -, -, hlast⟩ := HistoryObservationKernel.proof 3 le_rfl D.φ hφ
    D.tests C P c₀ cPath hC hc₀ hcPath g hleg hg hg' p hp hs D.incoming.U D.centres θ alloc
    hθ hθ' hstep hS'
  have hinput : p.input.map Prod.fst = compactLaw D.tests p.b D.incoming.U :=
    (HistoryObservationKernel.proof 3 le_rfl D.φ hφ D.tests C P c₀ cPath hC hc₀ hcPath g hleg
      hg hg' p hp hs D.incoming.U D.centres θ alloc hθ hθ' hstep hS').1
  obtain ⟨hfin, -, hw, -⟩ := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath hC hc₀ hcPath
    g.coarse hcoarse g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  have := hfin
  have hU' : U' = g.nextEnergy D.φ D.tests p.b (p.b * θ) D.incoming.U D.centres (p.Z ∅) := by
    change g.nextEnergy D.φ D.tests D.b (θ * D.b) D.incoming.U D.centres D.Z = _
    rw [hbp, hZ, mul_comm θ]
  have hμ (E : Finset g.Y) : μ E = omittedLaw D.tests (p.b * θ)
      (g.nextEnergy D.φ D.tests p.b (p.b * θ) D.incoming.U D.centres (p.Z ∅)) E := by
    change omittedLaw D.tests (D.b * θ) U' E = _
    rw [hU', hbp]
  have hres' (V : Config g.Y 3) : compactResidual D V =
      g.conditionalFine D.φ D.tests p.b D.incoming.U D.centres (p.Z ∅) V := by
    unfold compactResidual
    rw [hbp, hZ]
  -- the block derivatives under the incoming law
  set wt : g.Y → g.X → ℝ := fun o x => Real.exp (-u * siteDist o (g.index x)) with hwt
  have hwsum (x : g.X) : ∑ o, wt o x ≤ Su := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_)) (hsum g.coarse (g.index x))
    simp only [hwt]
    rw [CompactHistoryInput.siteDist_comm]
  obtain ⟨hFi, hFsum⟩ := sum_weighted_blocks_le wt hSu0 hwsum hg D.b Kvel D.incoming.U W f
    hB.le hW hfi
  set F : g.Y → Config g.X 3 → ℝ := fun o X => ∑ x, wt o x * complexSiteSq f X x with hF
  have hF0 (o : g.Y) (X : Config g.X 3) : 0 ≤ F o X :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.exp_pos _).le (GradProjectionVariance.siteSq_nonneg f X x)
  have hFm (o : g.Y) : Measurable (F o) :=
    Finset.measurable_sum _ fun x _ =>
      (GradProjectionVariance.measurable_siteSq f x).const_mul _
  have hundo : Measurable fun z : State g.X g.Y 3 × p.Collection =>
      (Collection.undo z.2 z.1).1 :=
    measurable_fst.comp (HistoryJetInsertion.measurable_collection_undo hp)
  -- the first term of the reverse cost
  have hfirst (o : g.Y) (E : Finset g.Y) :
      Integrable (fun V => ∫ q, ∫ γ, F o (Collection.undo γ (q, V)).1 ∂p.π ∅ (q, V)
        ∂compactResidual D V) (μ E) ∧
      ∫ V, ∫ q, ∫ γ, F o (Collection.undo γ (q, V)).1 ∂p.π ∅ (q, V)
        ∂compactResidual D V ∂μ E ≤ ∫ X, F o X ∂compactLaw D.tests D.b D.incoming.U := by
    have hmarg := hgain g hcoarse p (hbp ▸ hb) hp hs hstep.2.2.2.2.2.2.2.2.2.2.1
      (fun e r hr => hstep.2.2.2.2.2.2.2.2.2.2.2.2 _ r hr) E
    rw [← hlast E, hinput] at hmarg
    have hFi' : Integrable (F o) (compactLaw D.tests p.b D.incoming.U) := by
      rw [← hbp]
      exact hFi o
    have h := integrable_reverse_average p D.φ D.tests D.incoming.U D.centres hw
      (omittedLaw D.tests (p.b * θ)
        (g.nextEnergy D.φ D.tests p.b (p.b * θ) D.incoming.U D.centres (p.Z ∅)) E)
      (ae_omittedLaw_chart _ _ _ _) hmeas
      (fun z => F o (Collection.undo z.2 z.1).1) ((hFm o).comp hundo) (fun z => hF0 o _)
      (M := ∫ X, F o X ∂compactLaw D.tests p.b D.incoming.U) (integral_nonneg (hF0 o)) (by
        rw [← lintegral_map (hFm o).ennreal_ofReal hundo,
          ofReal_integral_eq_lintegral_ofReal hFi' (Filter.Eventually.of_forall (hF0 o))]
        exact lintegral_mono' hmarg le_rfl)
    simp only [hres', hμ E]
    rw [hbp]
    exact h
  -- the removal term
  set Q : g.Y → Config g.Y 3 → ℝ := fun o V => residualRemoval D p u (some o) f V with hQ
  have hQi (o : g.Y) (E : Finset g.Y) : Integrable (Q o) (μ E) := hrem.2 o E
  have hQ0 (o : g.Y) (V : Config g.Y 3) : 0 ≤ Q o V := by
    refine integral_nonneg fun q => integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hcost (o : g.Y) (V : Config g.Y 3) : DelReverseCost D p u c f o V =
      (∫ q, ∫ γ, F o (Collection.undo γ (q, V)).1 ∂p.π ∅ (q, V) ∂compactResidual D V) +
        Real.exp (-c * D.b) * Q o V := rfl
  have hint (o : g.Y) (E : Finset g.Y) : Integrable (DelReverseCost D p u c f o) (μ E) := by
    have h := (hfirst o E).1.add ((hQi o E).const_mul (Real.exp (-c * D.b)))
    exact h.congr (Filter.Eventually.of_forall fun V => (hcost o V).symm)
  refine ⟨hint, ?_⟩
  set TQ : g.Y → ℝ := fun o => sSup (Set.range fun E : Finset g.Y => ∫ V, Q o V ∂μ E) with hTQ
  have hle (o : g.Y) : sSup (Set.range fun E : Finset g.Y =>
      ∫ V, DelReverseCost D p u c f o V ∂μ E) ≤
      (∫ X, F o X ∂compactLaw D.tests D.b D.incoming.U) + Real.exp (-c * D.b) * TQ o := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨E, rfl⟩
    dsimp only
    simp only [hcost]
    rw [integral_add (hfirst o E).1 ((hQi o E).const_mul _), integral_const_mul]
    refine add_le_add (hfirst o E).2 (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self E)
  have hTQ0 (o : g.Y) : 0 ≤ TQ o := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨E, rfl⟩
    exact integral_nonneg (hQ0 o)
  have hTQR : ∑ o, TQ o ≤ R := by
    refine le_add_of_nonneg_left (integral_nonneg fun V => integral_nonneg fun q =>
      integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_)
    split
    · exact le_rfl
    · exact mul_nonneg zero_le_one (sq_nonneg _)
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun o _ => hTQ0 o).trans hTQR
  have hG0 : 0 ≤ gradientCost D.tests D.b Kvel D.incoming.U W f := by
    refine add_nonneg (integral_nonneg_of_ae ?_)
      (Finset.sum_nonneg fun x _ => Real.sSup_nonneg ?_)
    · exact (GradProjectionVariance.ae_compactLaw hg D.b D.incoming.U).mono fun q hq =>
        (GradProjectionVariance.sum_complexSiteSq_le_dual hB.le hW f hq.1).1
    · rintro _ ⟨E, -, rfl⟩
      exact integral_nonneg fun q => GradProjectionVariance.siteSq_nonneg f q x
  have heR : 0 ≤ Real.exp (-c * D.b) * R := mul_nonneg (Real.exp_pos _).le hR0
  refine (Finset.sum_le_sum fun o _ => hle o).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add hFsum (mul_le_mul_of_nonneg_left hTQR (Real.exp_pos _).le)).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hSu0 hB.le) heR, hG0, heR]

/-- P2:L3731–3739. -/
theorem proof : DelCombinedCost.Stmt := of_fixed_tests

end SigmaModel.DelCombinedCost
