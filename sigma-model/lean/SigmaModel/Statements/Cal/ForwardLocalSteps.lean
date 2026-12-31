module

public import SigmaModel.Statements.Cal.Forward
public import SigmaModel.Statements.Cal.Failures

/-!
# Division of `CalForwardLocal`, P2:L4633–4649
Every step of the forward experiment is a function of its input and of independent seeds on the
coarser grid, and two runs which agree near a set differ on it with exponentially small
probability. The second statement is the composition over the levels, with the geometry of the
retained regions; the histories do not enter it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

/-- A joint law of an input and an output, read on the sites of one grid, comes from a local
functional of the input and of independent seeds at the sites: two runs with the right laws whose
inputs and seeds agree within distance `radius` of A have different outputs on A with probability
at most C |A| exp(-c radius). The two runs may be coupled arbitrarily. P2:L4633–4640. -/
def Cal.LocalStage {R : ℕ} [NeZero R] {I O α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (pI : I → Site R R) (pO : O → Finset (Site R R)) (law : Measure ((I → α) × (O → β)))
    (C c : ℝ) (r₀ : ℕ) : Prop :=
  ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ)
    (F : (I → α) × (Site R R → Θ) → (O → β)),
    IsProbabilityMeasure ν ∧ Measurable F ∧
    let base := (law.map Prod.fst).prod (Measure.pi fun _ : Site R R => ν)
    base.map (fun z => (z.1, F z)) = law ∧
    ∀ π : Measure (((I → α) × (Site R R → Θ)) × ((I → α) × (Site R R → Θ))),
      IsProbabilityMeasure π → π.map Prod.fst = base → π.map Prod.snd = base →
      ∀ (A : Finset (Site R R)) (radius : ℕ), r₀ ≤ radius →
        π.real {z | (∀ x, pI x ∈ Compact.neighbourhood A radius → z.1.1 x = z.2.1 x) ∧
          (∀ y ∈ Compact.neighbourhood A radius, z.1.2 y = z.2.2 y) ∧
          ∃ x, pO x ⊆ A ∧ F z.1 x ≠ F z.2 x} ≤ C*A.card*Real.exp (-c*radius)

/-- The initial cutoff, every change of level and the terminal draws are local stages, with
common constants and a least radius logarithmic in the strength. -/
def Cal.ForwardStages {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
    (E : Reference D ref) (C c : ℝ) (P : ℕ) : Prop :=
  let r₀ := fun i : Fin (s.J+1) => ⌈C*(1+Real.log (D.b i.val))^P⌉₊
  (letI := s.levelNeZero hs ref 0
   LocalStage (R := s.sideAt ref (0 : Fin (s.J+1))) (fun x : s.LevelSite ref 0 => x)
     (fun x : s.LevelSite ref 0 => {x})
     (E.P.map fun z => (z.q, z.v 0)) C c (r₀ 0)) ∧
  (∀ i : Fin s.J, letI := s.levelNeZero hs ref i.succ
    LocalStage (R := s.sideAt ref i.succ)
      (fun x : s.LevelSite ref i.castSucc => (s.grid hs ref i).index x)
      (fun x : s.LevelSite ref i.succ => {x})
      (E.P.map fun z => (z.v i.castSucc, z.v i.succ)) C c (r₀ i.castSucc)) ∧
  (letI := s.levelNeZero hs ref (Fin.last s.J)
   LocalStage (R := s.sideAt ref (Fin.last s.J)) (fun x : s.LevelSite ref (Fin.last s.J) => x)
     (fun y : Site (s.sideAt ref (Fin.last s.J)/s.mesh) (s.sideAt ref (Fin.last s.J)/s.mesh) =>
       incident (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) y)
     (E.P.map fun z => (z.v (Fin.last s.J), z.ω)) C c (r₀ (Fin.last s.J)))

/-- One stage: the noises are sampled site by site, the words by the simulator of
`CalFailurePaths`, whose bound is used for each of the two runs against the run of the labels near
A. The omission masses are those of `CalOmissionMass`, the vertex draws those of
`Reference.VertexEquations`. P2:L4633–4640, L4646. -/
def CalForwardStage.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ (ref : Bool) (E : Reference D ref), E.Valid r → ForwardStages E C c P

/-- The composition over the levels: the retained regions, the independent exterior microscopic
spins given the retained ones, the shared seeds inside the regions and fresh seeds elsewhere, and
the sum of the errors at the first discrepancy. P2:L4642–4649. -/
def CalForwardCompose.Stmt : Prop :=
  ∀ r : Rules, r.Valid → ∀ (C₁ c₁ : ℝ) (P : ℕ), 0 < C₁ → 0 < c₁ →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ (ref : Bool) (E : Reference D ref), E.Valid r → ForwardStages E C₁ c₁ P →
    ∀ m : ℕ, ∀ (A : Fin m → Finset (Site (s.sideAt ref (Fin.last s.J)/s.mesh)
        (s.sideAt ref (Fin.last s.J)/s.mesh))) (t : ℝ), 1 ≤ t →
    let X := fun a => A a → Vertex s.n
    let B := fun a => retained s hs ref (A a) ⌈C*t⌉₊
    ∃ (κ : ∀ a : Fin m, Kernel (Level s ref 0) (X a))
      (K : Kernel (Level s ref 0) (∀ a, X a))
      (μ : Measure (Run s ref × (∀ a, X a))),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = E.P ∧
      μ.map (fun z => (z.1.q,z.2)) = (E.P.map Run.q) ⊗ₘ K ∧
      (∀ a q, (K.map fun z => z a) q = κ a q) ∧
      (∀ a q q', Set.EqOn q q' (B a) → κ a q = κ a q') ∧
      (∀ I : Finset (Fin m), (∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (B a) (B b)) →
        ∀ q, (K.map fun z (a : I) => z a.val) q =
          Measure.pi (fun a : I => κ a.val q)) ∧
      ∀ a, μ.map (fun z => z.2 a) = E.P.map (fun z x => z.ω x.val) ∧
        μ.real {z | (fun x : A a => z.1.ω x.val) ≠ z.2 a} ≤
          C * (A a).card * Real.exp (-c*t)

/-- P2:L4610–4649. -/
theorem calForwardLocal_of (stage : CalForwardStage.Stmt) (compose : CalForwardCompose.Stmt) :
    CalForwardLocal.Stmt := by
  intro r hr
  obtain ⟨C₁, c₁, P, hC₁, hc₁, H₁, hH₁, stage⟩ := stage r hr
  obtain ⟨H₂, hH₂, compose⟩ := compose r hr C₁ c₁ P hC₁ hc₁
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun H hH => ?_⟩
  obtain ⟨C, c, hC, hc, compose⟩ := compose H ((le_max_right _ _).trans hH)
  exact ⟨C, c, hC, hc, fun s hs D hHs ref E hE => compose s hs D hHs ref E hE
    (stage s hs D (((le_max_left _ _).trans hH).trans hHs.ge) ref E hE)⟩

end
end SigmaModel
