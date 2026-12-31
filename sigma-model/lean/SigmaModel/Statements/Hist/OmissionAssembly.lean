module

public import SigmaModel.Statements.Hist.Omissions
public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Compact.Tests

/-!
# p.cpt.omit at the levels `-1 ≤ i < J` (P2:L1893–1914)

The two bounds of p.cpt.omit for the literal output laws of the first stage and of the
observation stages, assembled from the kernel identities, the omission bound on label sets
and the reserved bonds. The last level is `historyTerminalOmissionAssembly`.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ContDiff

namespace SigmaModel

section Bounds

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem omittedJoint_empty (L : Finset J) : d.omittedJoint L ∅ = 0 := by
  unfold StepData.omittedJoint
  simp

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem omissionBounds_zero (μ : Measure (Config X n)) (c : ℝ) {m : ℕ}
    (hm : m ≠ 0) : OmissionBounds d 0 μ c m := by
  refine ⟨fun G _ => by simp, ?_, fun h => absurd h hm⟩
  unfold StepData.restoredFine
  rw [Measure.map_zero]
  exact Measure.zero_le _

end Bounds

private theorem penalty_nonneg' (f : PassProfile 1 2) {s t : ℝ} (hs : 0 < s) :
    0 ≤ penalty (fun v => 1 - f.f v) s t := by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro v hv
  refine sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) ?_))
  apply intervalIntegral.integral_nonneg (div_nonneg hv.1 hs.le)
  intro u hu
  exact div_nonneg (sub_nonneg.mpr (f.bounds u).2) hu.1

private theorem continuous_test {R n : ℕ} [NeZero R] (d : Tests) (x : Site R R) :
    Continuous (fun q : Config (Site R R) n => d.χ q x) := by
  have hchord : ∀ e : Bond R, Continuous (fun q : Config (Site R R) n => chord q e) := by
    intro e
    unfold chord
    fun_prop
  unfold Tests.χ Tests.Ezero
  refine d.cut.smooth.continuous.comp ((continuous_finsetSum _ fun e _ => ?_).div_const d.T)
  split_ifs
  · exact (continuous_const.mul ((hchord e).rpow_const
      fun _ => Or.inr (by norm_num [p]))).mul
        (continuous_const.sub (d.chordCut.smooth.continuous.comp (hchord e)))
  · exact continuous_const

private theorem card_union_le_any {α : Type*} (i : DecidableEq α) (s t : Finset α) :
    (@Union.union _ (@Finset.instUnion α i) s t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

private theorem measurableSet_badOutput {R n : ℕ} [NeZero R] (t : Tests) (D : Finset (Site R R)) :
    MeasurableSet (badOutput t D : Set (Config (Site R R) n)) := by
  have h : (badOutput t D : Set (Config (Site R R) n)) = ⋂ x ∈ D, {q | t.χ q x < 1} := by
    ext q; simp [badOutput]
  rw [h]
  exact Finset.measurableSet_biInter _ fun x _ =>
    measurableSet_lt (continuous_test t x).measurable measurable_const

/-- P2:L1895-1899 at i = -1. -/
theorem historyInitialOmissionAssembly (hKernel : HistoryInitialKernel.Stmt)
    (hOmit : HistorySiteOmission.Stmt) (hRes : CompactReservedBonds.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → (∀ u ≥ t.ε, 0 < t.B t.δ u) →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ c b₀ : ℝ, 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    ∀ D : Finset (Site R R),
      OmissionBounds d ((omittedLaw t d.b (initialEnergy d.b fun q => d.Z ∅ (spinState q)) D).bind
        (fun q => (d.weights ∅).joint (spinState q))) (torusLaw d.b R R n) c D.card := by
  intro n hn t ht hB C P c₀ cPath hC hc₀ hcPath
  obtain ⟨K, cr, hK, hcr, hres⟩ := hRes t ht hB
  obtain ⟨c, b₀, hc, hb₀, hom⟩ := hOmit n hn C P c₀ cPath cr (K + 1) hC hc₀ hcPath hcr
    (by linarith)
  refine ⟨c, b₀, hc, hb₀, ?_⟩
  intro R hR _ _ hg d hb hd hs hstep D
  obtain ⟨hin, -, -, -, hlast⟩ := hKernel n hn t C P c₀ cPath hC hc₀ hcPath R hR hg d hd hs hstep
  obtain ⟨-, -, -, -, -, -, -, hpass⟩ := hstep
  have hdb : 0 < d.b := by linarith
  rw [hlast D, ← hin]
  by_cases hE : ∃ q : Config (Site R R) n, q ∈ badOutput t D
  · obtain ⟨q₀, hq₀⟩ := hE
    have hset : MeasurableSet {r : State (Site R R) Empty n | r.1 ∈ badOutput t D} :=
      measurable_fst (measurableSet_badOutput t D)
    have hc1 : (initialCutoffLabels D).card ≤ D.card := Finset.card_image_le
    have hc2 : ((initialReservedLabels t D).card : ℝ) ≤ K * D.card :=
      le_trans (by exact_mod_cast Finset.card_image_le) (hres n R hn hR q₀ D hq₀).1
    exact hom R hR _ _ _ d hb hd hs D.card (initialCutoffLabels D) (initialReservedLabels t D)
      (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx'
        cases h)
      (by
        refine le_trans (Nat.cast_le.mpr (card_union_le_any _ _ _)) ?_
        rw [Nat.cast_add]
        have h2 : ((initialCutoffLabels D).card : ℝ) ≤ D.card := by exact_mod_cast hc1
        linarith)
      _ hset
      (fun h => by
        rw [Finset.card_eq_zero] at h
        subst h
        ext r; simp [badOutput])
      (fun r hr => by
        refine le_trans ?_ ((hres n R hn hR r.1 D hr.1).2 d.b hdb)
        unfold initialReservedLabels reservedBonds
        refine le_trans (le_of_eq (Finset.prod_image fun a _ b _ h => Sum.inl_injective h)) ?_
        apply Finset.prod_le_prod₀
        · intro e _
          rw [hpass]
          exact (Real.exp_pos _).le
        · intro e _
          rw [hpass]
          apply Real.exp_le_exp.mpr
          have hp : 0 ≤ t.B t.δ (chord r.1 e) :=
            penalty_nonneg' t.penProfile ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have : 0 ≤ d.b * t.ζ * t.B t.δ (chord r.1 e) :=
            mul_nonneg (mul_nonneg hdb.le ht.2.2.1.le) hp
          linarith)
  · have hDne : D.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero] at h
      subst h
      exact hE ⟨fun _ => ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩, by simp [badOutput]⟩
    have hempty : {r : State (Site R R) Empty n | r.1 ∈ badOutput t D} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hE ⟨r.1, h⟩
    rw [hempty, omittedJoint_empty]
    exact omissionBounds_zero d _ c hDne

/-- P2:L1895-1899 at 0 ≤ i < J. -/
theorem historyObservationOmissionAssembly (hKernel : HistoryObservationKernel.Stmt)
    (hOmit : HistorySiteOmission.Stmt) (hRes : CompactReservedBonds.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ t : Tests, t.Valid → (∀ u ≥ t.ε, 0 < t.B t.δ u) →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ c b₀ : ℝ, 0 < c ∧ 1 ≤ b₀ ∧
    ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
      CutoffGuards (R := g.fine) (n := n) t → CutoffGuards (R := g.coarse) (n := n) t →
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (θ : ℝ) (a : Allocation g),
      1 / 2 ≤ θ → θ ≤ 2 → ObservationStep g d φ t U S θ a →
      ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
        (ambientChart (chart t.τ)) →
    ∀ D : Finset g.Y,
      OmissionBounds d ((omittedLaw t (d.b * θ)
          (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) D).bind
        (g.reverseJoint φ t d.b U S (d.weights ∅))) (compactLaw t d.b U) c D.card := by
  intro n hn φ hφ t ht hB C P c₀ cPath hC hc₀ hcPath
  obtain ⟨K, cr, hK, hcr, hres⟩ := hRes t ht hB
  obtain ⟨c, b₀, hc, hb₀, hom⟩ := hOmit n hn C P c₀ cPath cr (K + 1) hC hc₀ hcPath hcr
    (by linarith)
  refine ⟨c, b₀, hc, hb₀, ?_⟩
  intro g hgl _ hg hg' d hb hd hs U S θ a hθ hθ' hstep hS D
  obtain ⟨hin, -, -, -, -, -, -, hlast⟩ := hKernel n hn φ hφ t C P c₀ cPath hC hc₀ hcPath g hgl
    hg hg' d hd hs U S θ a hθ hθ' hstep hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrun, -, hpass⟩ := hstep
  have hdb : 0 < d.b := by linarith
  rw [hlast D, ← hin]
  by_cases hE : ∃ q : Config g.Y n, q ∈ badOutput t D
  · obtain ⟨q₀, hq₀⟩ := hE
    have hset : MeasurableSet {r : State g.X g.Y n | r.2 ∈ badOutput t D} :=
      measurable_snd (measurableSet_badOutput t D)
    have hc1 : (observationCutoffLabels g D).card ≤ D.card := Finset.card_image_le
    have hc2 : ((observationReservedLabels g t D).card : ℝ) ≤ K * D.card :=
      le_trans (by exact_mod_cast Finset.card_image_le) (hres n g.coarse hn hgl.1 q₀ D hq₀).1
    exact hom g.coarse hgl.1 _ _ _ d hb hd hs D.card (observationCutoffLabels g D)
      (observationReservedLabels g t D)
      (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx'
        cases h)
      (by
        refine le_trans (Nat.cast_le.mpr (card_union_le_any _ _ _)) ?_
        rw [Nat.cast_add]
        have h2 : ((observationCutoffLabels g D).card : ℝ) ≤ D.card := by exact_mod_cast hc1
        linarith)
      _ hset
      (fun h => by
        rw [Finset.card_eq_zero] at h
        subst h
        ext r; simp [badOutput])
      (fun r hr => by
        refine le_trans ?_ ((hres n g.coarse hn hgl.1 r.2 D hr.1).2 d.b hdb)
        unfold observationReservedLabels reservedBonds
        refine le_of_eq ((Finset.prod_image fun a _ b _ h => by cases h; rfl).trans
          (Finset.prod_congr rfl fun e _ => ?_))
        exact hpass _ r (hrun r hr.2))
  · have hDne : D.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero] at h
      subst h
      exact hE ⟨fun _ => ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩, by simp [badOutput]⟩
    have hempty : {r : State g.X g.Y n | r.2 ∈ badOutput t D} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hE ⟨r.2, h⟩
    rw [hempty, omittedJoint_empty]
    exact omissionBounds_zero d _ c hDne

end SigmaModel
