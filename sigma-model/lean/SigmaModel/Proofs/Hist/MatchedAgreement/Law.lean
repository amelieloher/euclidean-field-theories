module

public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.MatchedAgreement.Measure
public import SigmaModel.Proofs.Hist.MatchedAgreement.Numbers

/-!
# The history law of one step on the retained collections (P2:L2163, L2176–2180)

The law is written on any measurable set which carries its weights. Histories outside a
neighbourhood, or longer than the common size limit, are excluded, and the remaining
collections carry the whole restricted law. Excluding every history gives the coverage bound.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryMatchedAgreement

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

/-- The excluded histories: those leaving `B`, and those longer than the common size limit. -/
@[expose] def outside (B : Finset (Site R R)) (cap : ℕ) : Set d.Word :=
  {g | ¬g.sites ⊆ B ∨ (g.IsHistory d.cap ∧ cap < g.1.count)}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_outside (B : Finset (Site R R)) (cap : ℕ) :
    MeasurableSet (outside d B cap) := by
  have h1 : MeasurableSet {g : d.Word | g.sites ⊆ B} :=
    measurableSet_shape fun s => (s.1.biUnion fun j => (d.rules j).patch) ⊆ B
  have h2 : MeasurableSet {g : d.Word | cap < g.1.count} :=
    measurableSet_shape fun s => cap < s.count
  exact h1.compl.union ((measurableSet_isHistory d.cap).inter h2)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_retained (B : Finset (Site R R)) (cap : ℕ) :
    MeasurableSet (retainedCollections d B cap) := by
  have h1 : MeasurableSet {g : d.Word | g.sites ⊆ B} :=
    measurableSet_shape fun s => (s.1.biUnion fun j => (d.rules j).patch) ⊆ B
  have h2 : MeasurableSet {g : d.Word | d.tieFree g} := measurableSet_tieFree
  exact measurableSet_collections cap
    (H := retainedWords d B cap) ((measurableSet_isHistory cap).inter (h1.inter h2))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The weights of an active retained collection are carried by the retained set. -/
theorem ae_mem_retained (hfin : ∀ j, IsFiniteMeasure (d.rules j).reference)
    (E : Set d.Word) (r : State X Y n) (B : Finset (Site R R)) (cap : ℕ) :
    ∀ᵐ γ ∂(collectionReference (rules := d.rules) (budget := d.budget) d.cap),
      d.weight (E ∪ outside d B cap) r γ ≠ 0 → γ ∈ retainedCollections d B cap := by
  filter_upwards [ae_tieFree (budget := d.budget) hfin d.cap] with γ htie hw
  have ha : d.active (E ∪ outside d B cap) r γ := by
    by_contra h
    exact hw (by rw [StepData.weight, ite_eq_right h])
  obtain ⟨-, hv, hm⟩ := ha
  have hmem : ∀ g ∈ memberList γ, g.IsHistory d.cap → g.1.count ≤ cap ∧ g.sites ⊆ B := by
    intro g hg hh
    have h : g ∉ outside d B cap := fun h => (hm g hg).1 (Or.inr h)
    exact ⟨not_lt.mp fun hc => h (Or.inr ⟨hh, hc⟩), not_not.mp fun hs => h (Or.inl hs)⟩
  have hhist : ∀ j g, γ j = Sum.inr g → g.IsHistory cap ∧ g.sites ⊆ B := by
    intro j g hj
    have hh := (hv.1 j g hj).1
    have h := hmem g ((mem_memberList γ g).mpr ⟨j, hj⟩) hh
    exact ⟨⟨hh.1, hh.2.1, hh.2.2.1, h.1⟩, h.2⟩
  refine ⟨⟨fun j g hj => ⟨(hhist j g hj).1, (hv.1 j g hj).2⟩, hv.2⟩, fun g hg => ?_⟩
  obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
  exact ⟨(hhist j g hj).1, (hhist j g hj).2, htie g hg⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The history law written on a set which carries its weights. -/
theorem law_on_set (E : Set d.Word) (r : State X Y n) (hm : Measurable (d.weight E r))
    (h0 : ∀ γ, 0 ≤ d.weight E r γ) (hZ : 0 ≤ d.Z E r) {S : Set d.Collection}
    (hS : MeasurableSet S)
    (hsupp : ∀ᵐ γ ∂(collectionReference (rules := d.rules) (budget := d.budget) d.cap),
      d.weight E r γ ≠ 0 → γ ∈ S) (F : d.Collection → ℂ) :
    (∫ γ, F γ ∂d.π E r) = (∫ x : S, ((d.weight E r x.val / d.Z E r : ℝ) : ℂ) * F x.val
        ∂Measure.comap Subtype.val
          (collectionReference (rules := d.rules) (budget := d.budget) d.cap)) ∧
      (∫ x : S, d.weight E r x.val ∂Measure.comap Subtype.val
          (collectionReference (rules := d.rules) (budget := d.budget) d.cap)) = d.Z E r := by
  set μ := collectionReference (rules := d.rules) (budget := d.budget) d.cap with hμ
  constructor
  · have h1 : d.π E r = μ.withDensity fun γ => ENNReal.ofReal (d.weight E r γ / d.Z E r) :=
      rfl
    rw [h1, integral_withDensity_eq_integral_toReal_smul (hm.div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_subtype_comap hS fun γ => ((d.weight E r γ / d.Z E r : ℝ) : ℂ) * F γ,
      setIntegral_eq_integral_of_ae_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun γ => ?_)
      simp only [ENNReal.toReal_ofReal (div_nonneg (h0 γ) hZ), Complex.real_smul]
    · filter_upwards [hsupp] with γ h hγ
      have : d.weight E r γ = 0 := not_not.mp fun h' => hγ (h h')
      simp [this]
  · rw [integral_subtype_comap hS fun γ => d.weight E r γ,
      setIntegral_eq_integral_of_ae_compl_eq_zero]
    · rfl
    · filter_upwards [hsupp] with γ h hγ
      exact not_not.mp fun h' => hγ (h h')

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Excluding every history leaves the empty collection. -/
theorem integral_univ (E : Set d.Word) (r : State X Y n)
    (hp : IsProbabilityMeasure (d.π (E ∪ Set.univ) r))
    (ha : ∀ᵐ γ ∂d.π (E ∪ Set.univ) r, d.active (E ∪ Set.univ) r γ) (F : d.Collection → ℂ) :
    (∫ γ, F γ ∂d.π (E ∪ Set.univ) r) = F empty := by
  have h : ∀ᵐ γ ∂d.π (E ∪ Set.univ) r, F γ = F empty := by
    filter_upwards [ha] with γ hγ
    rw [eq_empty_of_forall_not_mem fun g hg => (hγ.2.2 g hg).1 (Or.inr (Set.mem_univ g))]
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

end SigmaModel.HistoryMatchedAgreement
