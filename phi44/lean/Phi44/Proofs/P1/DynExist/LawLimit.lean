module

public import Phi44.Proofs.P1.DynExist.LimitProps
public import Phi44.Proofs.P1.DynExist.LawPassage
public import Phi44.Defs.P1b.Dynamics

/-!
# Reversibility of the limit

The torus solutions are reversible at every horizon (for the Gibbs initial law); equal laws pass to the almost sure limit.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

/-- Reversibility of the finite-dimensional laws at every horizon. -/
def RevLaw {Ω : Type*} [MeasurableSpace Ω] (Y : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc 0 T) →
    P.map (fun q i => Y (T - t i) q) = P.map (fun q i => Y (t i) q)

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]
  {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

omit [∀ M, NeZero (L M)] in
theorem tendsto_limY {m : ℕ → ℕ} (hu : UniformAlong P φT m) :
    ∀ᵐ q ∂P, ∀ (s : ℝ), 0 ≤ s → ∀ x, Tendsto (fun j => ext (L (m j)) (φT (m j)) s q x) atTop
      (𝓝 (limY φT m s q x)) := by
  filter_upwards [hu] with q hq s hs x
  obtain ⟨T, hT⟩ := exists_nat_ge s
  exact (hq x T).tendsto_at ⟨hs, hT⟩

theorem TorusSys.aemeasurable_limY (h : TorusSys P ξ lam g φT C) {m : ℕ → ℕ} (hu : UniformAlong P φT m) {s : ℝ}
    (hs : 0 ≤ s) (x : Site) : AEMeasurable (fun q => limY φT m s q x) P :=
  aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ) (fun j => h.aemeasurable_ext (m j) hs x)
    ((tendsto_limY hu).mono fun _ hq => hq s hs x)

theorem TorusSys.aemeasurable_limY' (h : TorusSys P ξ lam g φT C) {m : ℕ → ℕ} (hu : UniformAlong P φT m) {s : ℝ}
    (hs : 0 ≤ s) : AEMeasurable (limY φT m s) P :=
  aemeasurable_pi_iff.mpr (h.aemeasurable_limY hu hs)

theorem TorusSys.revLaw_limY [IsProbabilityMeasure P] (h : TorusSys P ξ lam g φT C) {m : ℕ → ℕ}
    (hu : UniformAlong P φT m)
    (hrev : ∀ M, ∀ T : ℝ, 0 ≤ T → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc 0 T) →
      P.map (fun q i => φT M (T - t i) q) = P.map (fun q i => φT M (t i) q)) :
    RevLaw (limY φT m) P := by
  intro T hT n t ht
  have hn : ∀ i, 0 ≤ t i := fun i => (ht i).1
  have hn' : ∀ i, 0 ≤ T - t i := fun i => sub_nonneg.mpr (ht i).2
  -- coordinates on `Fin n × Site`
  let X : ℕ → Ω → Fin n × Site → ℝ := fun j q p => ext (L (m j)) (φT (m j)) (T - t p.1) q p.2
  let Z : ℕ → Ω → Fin n × Site → ℝ := fun j q p => ext (L (m j)) (φT (m j)) (t p.1) q p.2
  let X' : Ω → Fin n × Site → ℝ := fun q p => limY φT m (T - t p.1) q p.2
  let Z' : Ω → Fin n × Site → ℝ := fun q p => limY φT m (t p.1) q p.2
  have hlaw : ∀ j, P.map (X j) = P.map (Z j) := by
    intro j
    let Φ : (Fin n → TorusField (L (m j))) → (Fin n × Site → ℝ) := fun v p => v p.1 (toTorusSite (L (m j)) p.2)
    have hΦ : Measurable Φ := by fun_prop
    have hmT : ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → AEMeasurable (fun q i => φT (m j) (s i) q) P := fun s hs =>
      aemeasurable_pi_iff.mpr fun i => (h.law (m j) _ (hs i)).aemeasurable
    have eX : X j = Φ ∘ (fun q i => φT (m j) (T - t i) q) := funext fun q => funext fun p => by
      simp only [X, Φ, Function.comp_apply]
      exact ext_apply_of_nonneg _ (hn' p.1) q p.2
    have eZ : Z j = Φ ∘ (fun q i => φT (m j) (t i) q) := funext fun q => funext fun p => by
      simp only [Z, Φ, Function.comp_apply]
      exact ext_apply_of_nonneg _ (hn p.1) q p.2
    rw [eX, eZ, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hmT _ hn'),
      ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hmT _ hn), hrev (m j) T hT n t ht]
  have hc := tendsto_limY hu
  have key : P.map X' = P.map Z' := by
    refine map_eq_of_tendsto (X := X) (Z := Z) (X' := X') (Z' := Z')
      (fun j p => h.aemeasurable_ext (m j) (hn' p.1) p.2) (fun j p => h.aemeasurable_ext (m j) (hn p.1) p.2)
      (fun p => h.aemeasurable_limY hu (hn' p.1) p.2) (fun p => h.aemeasurable_limY hu (hn p.1) p.2) hlaw
      (hc.mono fun q hq p => hq _ (hn' p.1) p.2) (hc.mono fun q hq p => hq _ (hn p.1) p.2)
    
  let e : (Fin n × Site → ℝ) → (Fin n → Field) := fun w i x => w (i, x)
  have he : Measurable e := by fun_prop
  have hX' : AEMeasurable X' P := aemeasurable_pi_iff.mpr fun p => h.aemeasurable_limY hu (hn' p.1) p.2
  have hZ' : AEMeasurable Z' P := aemeasurable_pi_iff.mpr fun p => h.aemeasurable_limY hu (hn p.1) p.2
  have e1 : (fun q i => limY φT m (T - t i) q) = e ∘ X' := rfl
  have e2 : (fun q i => limY φT m (t i) q) = e ∘ Z' := rfl
  rw [e1, e2, ← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hX',
    ← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hZ', key]

end Phi44.Proofs.DynExist
