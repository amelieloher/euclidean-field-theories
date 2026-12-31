module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.Step

/-!
# One transition from the simultaneous mismatch estimate
For `CalRestrictedCoupling`, P2:L4780–4793: the conclusion of `CalFailureMany` at a fixed dimension
and fixed rule constants, applied to one step.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

/-- The part of `CalFailureMany` which remains once the constants and the diameter are chosen. -/
@[expose] def ManyAt (n : ℕ) (C : ℝ) (P : ℕ) (c₀ cPath B c b₀ : ℝ) (diam r₀ : ℕ) : Prop :=
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J],
  ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
    RuleProperties d C P c₀ cPath → RuleSmooth d C P → Cal.OmissionMass d →
  ∃ G : Cal.Simulator d, G.Valid d ∧
    ∀ radius ≥ r₀, B*logarithmic C P d.b ≤ radius →
    ∀ (m : ℕ) (A : Fin m → Finset (Site R R)),
      (∀ a, (A a).Nonempty ∧ Hist.setDiameter (A a) ≤ diam) →
      (∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
        (Compact.neighbourhood (A b) (3*radius))) →
    let S := Finset.univ.biUnion fun a => Cal.selectNear d (A a) radius
    let event := fun a => {z : State X Y n × Cal.Seeds d |
      ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
        (Cal.simOutput d G S z.1 z.2)}
    (∀ a, MeasurableSet (event a)) ∧
    (∀ a, ∀ᵐ z ∂d.input.prod (Cal.seedLaw d),
      d.Agree (A a) (Cal.simOutput d G S z.1 z.2)
        (Cal.simOutput d G (Cal.selectNear d (A a) radius) z.1 z.2)) ∧
    ∀ I : Finset (Fin m), (d.input.prod (Cal.seedLaw d)).real (⋂ a ∈ I, event a) ≤
      Real.exp (-c*radius*I.card)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath B c b₀ : ℝ} {diam r₀ : ℕ}
  {d : StepData X Y (Site R R) J n}

theorem many_step (many : ManyAt n C P c₀ cPath B c b₀ diam r₀) (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hb : b₀ ≤ d.b) (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hom : Cal.OmissionMass d) {ν : Y → Kernel (Config X n) (Sph n)} {supp : Set (Config X n)}
    (hN : Noise d ν supp) {out : State X Y n → Config (Site R R) n} (ho : Output d out)
    {radius m : ℕ} (hr : r₀ ≤ radius) (hB : B*logarithmic C P d.b ≤ radius)
    (hρ : 4 * ⌈logarithmic C P d.b⌉₊ ≤ radius) {A : Fin m → Finset (Site R R)}
    (hA : ∀ a, (A a).Nonempty ∧ Hist.setDiameter (A a) ≤ diam)
    (hdisj : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
      (Compact.neighbourhood (A b) (3*radius)))
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (input : Ω → Config X n)
    (result : Ω → Config (Site R R) n) (hpair : AEMeasurable (fun z => (input z, result z)) Q)
    (hJ : Q.map (fun z => (input z, result z)) =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, out z.1))) :
    ∃ (κ : ∀ a : Fin m, Kernel (Config X n) (Config (A a) n))
      (μ : Measure ((Config X n × Config (Site R R) n) × (∀ a, Config (A a) n)))
      (K : Kernel (Config X n) (∀ a, Config (A a) n)),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = Q.map (fun z => (input z, result z)) ∧
      μ.map (fun z => (z.1.1, z.2)) = Q.map input ⊗ₘ K ∧
      (∀ v, K v = Measure.pi fun a => κ a v) ∧
      (∀ a q q', (∀ x, d.block x ∈ Compact.neighbourhood (A a) (2*radius) → q x = q' x) →
        κ a q = κ a q') ∧
      (∀ I : Finset (Fin m), μ.real
        (⋂ a ∈ I, {z | Cal.restrictField (A a) z.1.2 ≠ z.2 a}) ≤
        Real.exp (-c*radius*I.card)) ∧
      ∀ a, ∀ v ∈ supp, κ a v =
        (Cal.selectedOutput d (Cal.selectNear d (A a) radius) v).map
          fun r => Cal.restrictField (A a) (out r) := by
  obtain ⟨G, hG, hfail⟩ := many R hR X Y J d hb h hs hom
  obtain ⟨-, hae, hbound⟩ := hfail radius hr hB m A hA hdisj
  exact step_coupling hn hR h hs hN ho hG hρ hdisj hae hbound Q input result hpair hJ

end SigmaModel.CalRestrictedCoupling
