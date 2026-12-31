module

public import Phi44Eps.Statements.Foundations.P1b.Dynamics
import Phi44Eps.Proofs.Foundations.Reversible.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy

/-!
# Finite Langevin systems: reversibility and semigroup

`FiniteLangevinReversible.Stmt` and `FiniteLangevinSemigroup.Stmt` (paper `paper/phi44eps.tex`, line 5673). The Langevin
equation with a symmetric interaction `A`, the mass `m` and the coupling `0 < g < ∞` is the diffusion with the mobility `1`
and the energy `spinEnergy g 0 (-(A + m)) 0`, whose Gibbs measure is the law of the finite system (`spinEnergy`). The two
equations agree for paths of the noise that vanish at the time `0`, which holds for almost every path of a Brownian motion.
So both statements are the case `B = 1` of `diffusionReversible` and `diffusionSemigroupOfDynamics`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace Phi44Eps.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The energy of the finite Langevin system with the interaction `A` and the mass `m`. -/
private noncomputable abbrev langevinEnergy (A : Matrix X X ℝ) (m : ℝ) (g : ℝ≥0∞) : (X → ℝ) → ℝ :=
  Phi44Eps.spinEnergy g 0 (-(A + Matrix.diagonal fun _ => m)) 0

omit [Fintype X] in
private theorem isSymm_langevinMatrix {A : Matrix X X ℝ} (hA : A.IsSymm) (m : ℝ) :
    (-(A + Matrix.diagonal fun _ => m)).IsSymm :=
  (hA.add (Matrix.isSymm_diagonal _)).neg

/-- The Langevin dynamics is the diffusion of `langevinEnergy` with the mobility `1`: almost every path of the noise starts at `0`. -/
private theorem isLangevinFrom_iff {A : Matrix X X ℝ} (hA : A.IsSymm) (m : ℝ) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤)
    {μ : Measure (X → ℝ)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : X → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → X → ℝ} :
    IsLangevinFrom A m g.toReal μ W φ P ↔ IsDiffusionFrom 1 (langevinEnergy A m g) μ W φ P := by
  have key (hW : IsSiteNoise W P) : ∀ᵐ ω ∂P, (IsLangevinPath A m g.toReal (noisePath W ω) (fun t => φ t ω) ↔
      IsDiffusionPath 1 (langevinEnergy A m g) (noisePath W ω) fun t => φ t ω) := by
    have h0 : ∀ᵐ ω ∂P, ∀ x, W x 0 ω = 0 := ae_all_iff.2 fun x => (hW.brownian x).eval_zero_ae_eq_zero
    filter_upwards [h0] with ω hω
    exact (spinEnergy X g 0 _ 0 hg hg' (isSymm_langevinMatrix hA m)).2.2.2.2 A m rfl rfl (noisePath W ω) _ hω
  exact ⟨fun h => ⟨h.data, (Filter.eventually_congr (key h.data.noise)).1 h.solution⟩,
    fun h => ⟨h.data, (Filter.eventually_congr (key h.data.noise)).2 h.solution⟩⟩

/-- The finite Langevin dynamics is stationary and reversible for the law with the density proportional to `e^{-H}`, and its paths
have exactly one law (line 5673). -/
public theorem finiteLangevinReversible : Phi44Eps.FiniteLangevinReversible.Stmt := by
  intro X _ _ A m g hA hg hg' μ
  obtain ⟨hU, hlaw, -⟩ := spinEnergy X g 0 _ 0 hg hg' (isSymm_langevinMatrix hA m)
  have hμ : μ = gibbsMeasure (langevinEnergy A m g) := hlaw
  obtain ⟨hrev, hex⟩ := diffusionReversible X 1 (langevinEnergy A m g) (by simp) hU
  rw [← hμ] at hrev hex
  refine ⟨fun Ω _ P _ W φ h => hrev Ω P W φ ((isLangevinFrom_iff hA m hg hg').1 h), ?_⟩
  refine (existsUnique_congr fun Q => ?_).2 hex
  simp only [IsLangevinPathLaw, isLangevinFrom_iff hA m hg hg', id]

/-- The semigroup of the closed form `𝔼[|∂F|²]` is that of the finite Langevin dynamics (line 5673). -/
public theorem finiteLangevinSemigroup : Phi44Eps.FiniteLangevinSemigroup.Stmt := by
  intro X _ _ A m g hA hg hg' μ Ω _ P _ W φ h
  obtain ⟨hU, hlaw, -⟩ := spinEnergy X g 0 _ 0 hg hg' (isSymm_langevinMatrix hA m)
  have hμ : μ = gibbsMeasure (langevinEnergy A m g) := hlaw
  have hsemi := (diffusionSemigroupOfDynamics X 1 (langevinEnergy A m g) (by simp) hU Ω P W).1 φ
  rw [← hμ] at hsemi
  exact hsemi ((isLangevinFrom_iff hA m hg hg').1 h)

end Phi44Eps.Proofs
