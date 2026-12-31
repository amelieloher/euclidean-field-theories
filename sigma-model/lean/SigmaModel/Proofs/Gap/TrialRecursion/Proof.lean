module

public import SigmaModel.Statements.Gap.Trials
import SigmaModel.Proofs.Gap.Annulus.Vertex
import SigmaModel.Proofs.Gap.GoodRing.Disintegrate
import SigmaModel.Proofs.Gap.TrialRecursion.CoupledVariation
import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingLift
import SigmaModel.Proofs.Prob.Coupling.ConditionalCoupling

/-!
# GapTrialRecursion

Repeated trials along growing prescribed sets, P2:L5933–5949 and P2:L6095–6097.
For a fixed pair of current assignments, couple the chosen reveal and lift that coupling
to the two arrays. The prescribed-law tower identifies the two mixtures of continuations.
Backward induction bounds the variation uniformly on each front.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapTrialRecursion

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

private theorem marginal_bind (h : GapAnnulus.Bounded v) {S S' : v.Sites} (hSS' : S ⊆ S')
    (Q : v.Sites) (q : v.Array) :
    (v.given S q).bind (fun z => marginal (v.given S' z) Q) = marginal (v.given S q) Q := by
  have hQ : Measurable (Q.restrict : v.Array → Q → X) := Finset.measurable_restrict Q
  have hG := h.measurable_given S'
  have hGQ : Measurable (fun z => marginal (v.given S' z) Q) :=
    (Measure.measurable_map _ hQ).comp hG
  ext A hA
  rw [Measure.bind_apply hA hGQ.aemeasurable]
  change (∫⁻ z, (v.given S' z).map Q.restrict A ∂v.given S q) =
    (v.given S q).map Q.restrict A
  simp_rw [Measure.map_apply hQ hA]
  exact h.lintegral_given hSS' q (hQ hA)

private theorem couple_reveal [StandardBorelSpace X] (h : GapAnnulus.Bounded v)
    (S T : v.Sites) (q q' : v.Array) :
    ∃ γ : Measure (v.Array × v.Array), Bg.IsCoupling (v.given S q) (v.given S q') γ ∧
      γ {z | T.restrict z.1 ≠ T.restrict z.2} =
        Bg.tv (marginal (v.given S q) T) (marginal (v.given S q') T) := by
  have hT : Measurable (T.restrict : v.Array → T → X) := Finset.measurable_restrict T
  let μ := v.given S q
  let ν := v.given S q'
  let α := marginal μ T
  let β := marginal ν T
  let : IsProbabilityMeasure μ := h.isProbability_given S q
  let : IsProbabilityMeasure ν := h.isProbability_given S q'
  let : IsProbabilityMeasure α :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure β :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  obtain ⟨K, _, hK⟩ := ProbConditionalCoupling.proof Unit (T → X)
    (Kernel.const Unit α) (Kernel.const Unit β)
  obtain ⟨hπ, hπerr⟩ : Bg.IsCoupling α β (K ()) ∧
      K () {z | z.1 ≠ z.2} = Bg.tv α β := by simpa only [Kernel.const_apply] using hK ()
  obtain ⟨γ, hγ, hγmap⟩ := Bg.CouplingLift.proof v.Array v.Array (T → X) (T → X)
    μ ν T.restrict T.restrict hT hT (K ()) hπ
  refine ⟨γ, hγ, ?_⟩
  have hne : MeasurableSet {z : (T → X) × (T → X) | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [← hγmap, Measure.map_apply (hT.prodMap hT) hne] at hπerr
  exact hπerr

private theorem trial_step [StandardBorelSpace X] (h : GapAnnulus.Bounded v)
    {S S' T Q : v.Sites} (hSS' : S ⊆ S') (q q' : v.Array) {e a b : ℝ≥0∞}
    (hfail : Bg.tv (marginal (v.given S q) T) (marginal (v.given S q') T) ≤ e)
    (hnext : ∀ z z' : v.Array, (∀ x ∈ S, z x = q x) → (∀ x ∈ S, z' x = q' x) →
      Bg.tv (marginal (v.given S' z) Q) (marginal (v.given S' z') Q) ≤ a + b)
    (hmatch : ∀ z z' : v.Array, (∀ x ∈ S, z x = q x) → (∀ x ∈ S, z' x = q' x) →
      (∀ x ∈ T, z x = z' x) →
      Bg.tv (marginal (v.given S' z) Q) (marginal (v.given S' z') Q) ≤ a) :
    Bg.tv (marginal (v.given S q) Q) (marginal (v.given S q') Q) ≤ a + b * e := by
  obtain ⟨γ, hγ, hγerr⟩ := couple_reveal h S T q q'
  let : IsProbabilityMeasure (v.given S q) := h.isProbability_given S q
  let : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    (f := Prod.fst) measurable_fst.aemeasurable).mp (hγ.1.symm ▸ inferInstance)
  let D : Set (v.Array × v.Array) := {z | T.restrict z.1 ≠ T.restrict z.2}
  have hT : Measurable (T.restrict : v.Array → T → X) := Finset.measurable_restrict T
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun (hT.comp measurable_fst) (hT.comp measurable_snd)).compl
  let K : v.Array → Measure (Q → X) := fun z => marginal (v.given S' z) Q
  have hK : Measurable K := (Measure.measurable_map _ (Finset.measurable_restrict Q)).comp
    (h.measurable_given S')
  have hleft : ∀ᵐ z ∂γ, ∀ x ∈ S, z.1 x = q x :=
    ae_of_ae_map measurable_fst.aemeasurable (hγ.1.symm ▸ h.ae_given S q)
  have hright : ∀ᵐ z ∂γ, ∀ x ∈ S, z.2 x = q' x :=
    ae_of_ae_map measurable_snd.aemeasurable (hγ.2.symm ▸ h.ae_given S q')
  have hbound : ∀ᵐ z ∂γ, Bg.tv (K z.1) (K z.2) ≤ a + D.indicator (fun _ => b) z := by
    filter_upwards [hleft, hright] with z hz hz'
    by_cases hmem : z ∈ D
    · rw [Set.indicator_of_mem hmem]
      exact hnext z.1 z.2 hz hz'
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have he : T.restrict z.1 = T.restrict z.2 := not_ne_iff.mp hmem
      exact hmatch z.1 z.2 hz hz' fun x hx => congrFun he ⟨x, hx⟩
  rw [← marginal_bind h hSS' Q q, ← marginal_bind h hSS' Q q']
  calc
    _ ≤ ∫⁻ z, a + D.indicator (fun _ => b) z ∂γ :=
      tv_bind_le_of_coupling hγ hK hK hbound
    _ = a + b * γ D := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const hD]
    _ ≤ a + b * e := by
      have hmass : γ D ≤ e := hγerr.le.trans hfail
      exact add_le_add le_rfl (mul_le_mul' le_rfl hmass)

private theorem tv_marginal_given_le_one {C c : ℝ} (hinc : v.increments C c)
    (S Q : v.Sites) (q q' : v.Array) :
    Bg.tv (marginal (v.given S q) Q) (marginal (v.given S q') Q) ≤ 1 := by
  have hQ : Measurable (Q.restrict : v.Array → Q → X) := Finset.measurable_restrict Q
  have hprob (z : v.Array) : IsProbabilityMeasure (marginal (v.given S z) Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr
      (GapGoodRing.isProbabilityMeasure_given hinc S z)
  let : IsProbabilityMeasure (marginal (v.given S q) Q) := hprob q
  let : IsProbabilityMeasure (marginal (v.given S q') Q) := hprob q'
  exact Bg.TotalVariation.le_iff_event.mpr fun _ _ =>
    ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩

end GapTrialRecursion

open GapTrialRecursion in
theorem GapTrialRecursion.proof : GapTrialRecursion.Stmt := by
  intro X _ _ v C c _ _ hinc m front E Q p δ _ hp₁ hδ htrial
  have h : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  let a := ENNReal.ofReal δ
  let e := ENNReal.ofReal (1 - p)
  have bound : ∀ k i : ℕ, i + k = m → ∀ S, front i S → ∀ q q' : v.Array,
      (∀ x ∈ E, q x = q' x) →
      Bg.tv (marginal (v.given S q) Q) (marginal (v.given S q') Q) ≤ a + e ^ k := by
    intro k
    induction k with
    | zero =>
        intro i _ S _ q q' _
        simpa only [pow_zero] using (tv_marginal_given_le_one hinc S Q q q').trans
          (le_add_self (b := a))
    | succ k ih =>
        intro i hi S hS q q' hq
        have him : i < m := by omega
        have hrem : (i + 1) + k = m := by omega
        obtain ⟨hES, hchoose⟩ := htrial i him S hS
        obtain ⟨S', T, hS', hSS', _, hfail, hmatch⟩ := hchoose q q' hq
        have hnext (z z' : v.Array) (hz : ∀ x ∈ S, z x = q x)
            (hz' : ∀ x ∈ S, z' x = q' x) :
            Bg.tv (marginal (v.given S' z) Q) (marginal (v.given S' z') Q) ≤ a + e ^ k :=
          ih (i + 1) hrem S' hS' z z' fun x hx =>
            (hz x (hES hx)).trans ((hq x hx).trans (hz' x (hES hx)).symm)
        rw [pow_succ]
        exact trial_step h hSS' q q' hfail hnext hmatch
  intro S hS q q' hq
  rw [ENNReal.ofReal_add (pow_nonneg (sub_nonneg.mpr hp₁) _) hδ,
    ENNReal.ofReal_pow (sub_nonneg.mpr hp₁), add_comm]
  exact bound m 0 (Nat.zero_add m) S hS q q' hq

end SigmaModel
