module

public import SigmaModel.Proofs.Gap.SeamIncrement.Patch
public import SigmaModel.Defs.Cal.Setup

/-! # Sampling inputs to the spin increment estimate, P2:L5821–5824. -/

public section

namespace SigmaModel.GapSeamIncrement

open Cal Compact Stiff MeasureTheory

/-- The pointwise consequences of the sampling law used for replacements. -/
structure SamplingFacts {R K n : ℕ} (S : Samplers n) (a₂ : ℝ) : Prop where
  admissible : ∀ z : Vertices R K n, outputAdmissible (K := K) a₂ (Cal.output S z)
  unchanged : ∀ (z : Vertices R K n) x u y, y ∉ incident (K := K) x →
    Cal.output S z y = Cal.output S (Function.update z x u) y

theorem sampling_facts (law : CalSamplingLaw.Stmt) {s : Schedule} {hs : s.Valid}
    {D : Chain s hs} {r : Rules} (hr : r.Valid) {ref : Bool} {E : Reference D ref}
    (hE : E.Valid r) (i : Fin (s.J+1)) [NeZero (s.sideAt ref i / s.mesh)] :
    SamplingFacts (R := s.sideAt ref i) (K := s.mesh) E.samplers r.a₂ := by
  have hn : 3 ≤ s.n := hE.1.1.symm ▸ hr.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, hm, _⟩ := hr
  have hK : 2 ≤ s.mesh := hE.1.2.2.1.symm ▸ hm
  have hleg : 3 ≤ s.sideAt ref i / s.mesh := by
    rw [hE.1.2.2.1]
    exact hE.1.2.2.2.2.2.1 ref i (by omega)
  let := s.levelNeZero hs ref i
  obtain ⟨cK, hcK, hS⟩ := hE.2.2.1
  have h := law s.n hn s.mesh (s.sideAt ref i) hK hleg r.a₂ r.cut ha.le cK hcK
    E.samplers hS (fun _ => 0) measurable_const ⟨0, by simp⟩
  refine ⟨fun z => (h.2.2.2.2.1 z).1, ?_⟩
  intro z x u y hy
  apply h.2.2.2.2.2 {x} z (Function.update z x u)
  · intro w hw
    simp [Function.update_of_ne (Finset.notMem_singleton.mp hw)]
  · simpa [incidentSet] using hy

variable {K R R' n : ℕ} (P : MeshPatch K R R')
variable [NeZero (R/K)] [NeZero (R'/K)]

theorem MeshPatch.energy_increment {S : Samplers n} {a₂ : ℝ} {cut : PassProfile 1 2}
    {W : Config (Site R R) n → ℝ} {W' : Config (Site R' R') n → ℝ}
    {z : Vertices R K n} {z' : Vertices R' K n} (h : P.agrees z z') (u : Vertex n) :
    (energy S W a₂ cut (Function.update z P.center u) - energy S W a₂ cut z) -
      (energy S W' a₂ cut (Function.update z' P.target u) - energy S W' a₂ cut z') =
    (W (Cal.output S (Function.update z P.center u)) - W (Cal.output S z)) -
      (W' (Cal.output S (Function.update z' P.target u)) - W' (Cal.output S z')) := by
  have he := log_increment_eq S a₂ cut P.center P.target u (vertexMap K R R' P.offset)
    (vertexMap_injective P.width _) P.roots_image
    (fun _ => P.root_agreement h) (fun _ => P.root_agreement (P.update_agrees h u))
  rw [energy_update, energy_update, he]
  ring

end SigmaModel.GapSeamIncrement
