module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Proofs.Prob.Prescribed.Kernel
public import SigmaModel.Proofs.Prob.Prescribed.Support
public import SigmaModel.Proofs.Prob.Prescribed.Tower

/-!
# Prescribed laws of a finite vertex law

General facts used by GapAnnulus (P2:L5902–5950) and GapRingEntropyBase (P2:L5966–5974).
Bounded one-site increments give a weight between two positive constants, hence the all-point
prescribed laws are probability laws with the tower, support and measurability properties.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapAnnulus

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- One-site increments bounded by `C` give a globally bounded oscillation of the energy. -/
theorem energy_oscillation {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C) (x y : v.Array) :
    |v.energy x - v.energy y| ≤ C * (Finset.univ : v.Sites).card := by
  have key : ∀ S : v.Sites,
      |v.energy (probPatch S x y) - v.energy y| ≤ C * S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : probPatch (∅ : v.Sites) x y = y := by
        funext i
        simp [probPatch]
      simp [this]
    | insert i S hi ih =>
      have he : probPatch (insert i S) x y = Function.update (probPatch S x y) i (x i) := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp [probPatch]
        · simp [probPatch, hk]
      rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have h1 := h (probPatch S x y) i (x i)
      have h2 := abs_sub_le (v.energy (Function.update (probPatch S x y) i (x i)))
        (v.energy (probPatch S x y)) (v.energy y)
      linarith
  have hu : probPatch (Finset.univ : v.Sites) x y = x := by
    funext i
    simp [probPatch]
  simpa only [hu] using key Finset.univ

/-- A vertex law with bounded one-site increments. -/
abbrev Bounded (v : VertexLaw X) : Prop :=
  ∃ C : ℝ, ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C

variable {v}

/-- The Gibbs weight lies between two positive constants. -/
theorem Bounded.exp_bounds (h : Bounded v) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ x : v.Array,
      lo ≤ Real.exp (-v.energy x) ∧ Real.exp (-v.energy x) ≤ hi := by
  obtain ⟨C, hC⟩ := h
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨x₀⟩ : Nonempty v.Array := inferInstance
  refine ⟨Real.exp (-v.energy x₀ - C * (Finset.univ : v.Sites).card),
    Real.exp (-v.energy x₀ + C * (Finset.univ : v.Sites).card), Real.exp_pos _, fun x => ?_⟩
  have := abs_le.mp (energy_oscillation v hC x x₀)
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith [this.1, this.2]

theorem Bounded.weight_bounds (h : Bounded v) :
    ∃ lo hi : ℝ≥0∞, 0 < lo ∧ hi < ∞ ∧ ∀ x : v.Array, lo ≤ v.weight x ∧ v.weight x ≤ hi := by
  obtain ⟨lo, hi, hlo, hb⟩ := h.exp_bounds
  exact ⟨ENNReal.ofReal lo, ENNReal.ofReal hi, ENNReal.ofReal_pos.mpr hlo,
    ENNReal.ofReal_lt_top, fun x =>
      ⟨ENNReal.ofReal_le_ofReal (hb x).1, ENNReal.ofReal_le_ofReal (hb x).2⟩⟩

variable (v)

theorem measurable_weight : Measurable v.weight :=
  (v.measurable_energy.neg.exp).ennreal_ofReal

/-- Prescribing no coordinates gives the original law. -/
theorem given_empty (q : v.Array) : v.given ∅ q = v.law := by
  have h : probPatch (∅ : v.Sites) q = id := by
    funext z i
    simp [probPatch]
  simp only [VertexLaw.given, probPrescribedLaw, h, Measure.map_id, id_eq]
  rfl

variable {v}

theorem Bounded.isProbability_given (h : Bounded v) (s : v.Sites) (q : v.Array) :
    IsProbabilityMeasure (v.given s q) := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := h.weight_bounds
  have hm := Prescribed.weight_mass (fun _ : Site v.w v.w => v.base) v.weight lo hi hlo hhi hb s q
  have := isProbabilityMeasure_normalize hm.1 hm.2
  exact (Measure.isProbabilityMeasure_map_iff
    (Prescribed.measurable_patch_right s q).aemeasurable).mpr this

theorem Bounded.isProbability_law (h : Bounded v) : IsProbabilityMeasure v.law := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q⟩ : Nonempty v.Array := inferInstance
  rw [← given_empty v q]
  exact h.isProbability_given ∅ q

/-- The prescribed law depends measurably on the assignment. -/
theorem Bounded.measurable_given (h : Bounded v) (s : v.Sites) : Measurable (v.given s) := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := h.weight_bounds
  obtain ⟨K, _, hK⟩ := ProbPrescribedKernel.proof (Site v.w v.w) (fun _ => X)
    (fun _ => v.base) v.weight lo hi hlo hhi (measurable_weight v) hb
  have he : v.given s = fun q => K s q := funext fun q => (hK s q).symm
  rw [he]
  exact (K s).measurable

/-- Pointwise tower for nested prescriptions. -/
theorem Bounded.given_bind (h : Bounded v) {s t : v.Sites} (hst : s ⊆ t)
    (q : v.Array) : (v.given s q).bind (v.given t) = v.given s q := by
  have hm := h.measurable_given t
  have hp := h.isProbability_given t
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := h.weight_bounds
  let U : Kernel v.Array v.Array := ⟨v.given t, hm⟩
  have : IsMarkovKernel U := ⟨hp⟩
  exact ProbPrescribedTower.proof (Site v.w v.w) (fun _ => X) (fun _ => v.base) v.weight lo hi
    hlo hhi (measurable_weight v) hb s t hst q U (fun _ => rfl)

/-- The tower identity on an event. -/
theorem Bounded.lintegral_given (h : Bounded v) {s t : v.Sites} (hst : s ⊆ t)
    (q : v.Array) {E : Set v.Array} (hE : MeasurableSet E) :
    ∫⁻ z, v.given t z E ∂v.given s q = v.given s q E := by
  conv_rhs => rw [← h.given_bind hst q]
  rw [Measure.bind_apply hE (h.measurable_given t).aemeasurable]

theorem Bounded.given_congr [MeasurableSingletonClass X] (h : Bounded v)
    {s : v.Sites} {x y : v.Array} (hxy : ∀ i ∈ s, x i = y i) : v.given s x = v.given s y := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := h.weight_bounds
  exact (ProbPrescribedSupport.proof (Site v.w v.w) (fun _ => X) (fun _ => v.base) v.weight
    lo hi hlo hhi (measurable_weight v) hb s x y).1 hxy

/-- The prescribed law is carried by the arrays with the prescribed values. -/
theorem Bounded.ae_given [MeasurableSingletonClass X] (h : Bounded v)
    (s : v.Sites) (q : v.Array) : ∀ᵐ z ∂v.given s q, ∀ i ∈ s, z i = q i := by
  have := h.isProbability_given s q
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := h.weight_bounds
  have h1 := (ProbPrescribedSupport.proof (Site v.w v.w) (fun _ => X) (fun _ => v.base) v.weight
    lo hi hlo hhi (measurable_weight v) hb s q q).2
  have hm : MeasurableSet {z : v.Array | ∀ i ∈ s, z i = q i} := by
    have he : {z : v.Array | ∀ i ∈ s, z i = q i} =
        ⋂ i ∈ s, (fun z : v.Array => z i) ⁻¹' {q i} := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply i) (measurableSet_singleton _)
  exact (mem_ae_iff_prob_eq_one hm).mpr h1

end SigmaModel.GapAnnulus
