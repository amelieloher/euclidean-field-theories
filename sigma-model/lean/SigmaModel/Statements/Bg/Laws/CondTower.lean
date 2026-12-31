module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# b.cond-tower

Explicit Gibbs laws for subregions and the plane (L203–L209, L239–L246).
Users are b.fibred-l2, e.cost.higher, e.cost.sub, e.mob.matrix, e.scr.fix, l.cost.labels/i,
l.mob.trials/i, l.scr.local/ii, t.cost.trace/i, u.s1213.additive, u.s1213.inverse,
u.s1415.separate, u.s1415.telescope and x.s1415.boxlaw.
See L4753–L4756, L4778, L4812–L4865, L5123–L5126, L5378, L5531–L5541,
L5633–L5645, L5729, L5799–L5825 and L5918–L5969.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

/-- The density gives a Markov kernel even when the ambient site set is infinite. The
parameter can be the full configuration or its restriction off the resampled set.
For x.s1415.boxlaw the extension of any exterior law is obtained by kernel integration.
The positivity of `n` is used for the reference probability (L198, L208). -/
def CondLawKernel.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q : Finset (Site t w)),
    ∃ κ : Kernel (Config {x : Site t w // x ∉ Q} n) (Config Q n),
      IsMarkovKernel κ ∧ ∀ η, κ (exterior Q η) = condLaw β Q η

/-- The full resampling update is a measurable Markov kernel. This includes the
empty region and justifies the measure binds in the tower and Gibbs identities. -/
def CondUpdateKernel.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q : Finset (Site t w)),
    ∃ κ : Kernel (Config (Site t w) n) (Config (Site t w) n),
      IsMarkovKernel κ ∧ ∀ η, κ η = condUpdate β Q η

/-- Agreement on the exterior neighbours suffices for equality, for e.cost.higher and
e.point.dual (L4778, L5645, L7508). All density parameters are fixed before the boundary data. -/
def CondLawLocality.Stmt : Prop :=
  ∀ (n t w : ℕ) (β : ℝ) (Q : Finset (Site t w)) (η η' : Config (Site t w) n),
    Set.EqOn η η' (exteriorNeighbours Q) → condLaw β Q η = condLaw β Q η'

/-- The exterior field is the sum over crossing bonds at each site in the box. -/
noncomputable def exteriorField {n t w : ℕ} (Q : Finset (Site t w))
    (η : Config (Site t w) n) (x : Q) : Amb n :=
  ∑ i : Fin 2,
    ((if (x : Site t w) + step t w i ∈ Q then 0 else (η (x + step t w i) : Amb n)) +
     (if (x : Site t w) - step t w i ∈ Q then 0 else (η (x - step t w i) : Amb n)))

/-- For x.s1415.boxlaw the dependence on the exterior can be represented by the
field on the box (L5729–L5735). Expanding each crossing square leaves a constant
in the input spins, which cancels in the normalization. The additional weight
`J` of L5729 multiplies this fibre density without further normalization. -/
def CondLawExteriorField.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n),
    condLaw β Q η = normalize ((productUnif Q n).withDensity fun q =>
      ENNReal.ofReal (Real.exp
        (-(∑ i : Fin 2, ∑ x : Q, if h : (x : Site t w) + step t w i ∈ Q then
          β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site t w) + step t w i, h⟩ : Amb n)‖ ^ 2
          else 0) + β * ∑ x : Q, inner ℝ (q x : Amb n) (exteriorField Q η x))))

/-- Identical embedded bond patches give identical laws on the relabelled region.
The maps in e.cost.higher come from the local tile embedding (L4778); they can
also be the quotient map from the plane to a torus on an injective patch (L7508).
Only the sites of the region and its exterior neighbours need to embed. -/
def CondLawTransport.Stmt : Prop :=
  ∀ (n t w t' w' : ℕ) (β : ℝ) (Q : Finset (Site t w)) (Q' : Finset (Site t' w'))
    (f : Site t w → Site t' w') (e : Q ≃ Q'),
    (∀ x : Q, ((e x : Q') : Site t' w') = f x) →
    Set.InjOn f ((Q : Set (Site t w)) ∪ exteriorNeighbours Q) →
    (∀ i : Fin 2, ∀ x ∈ bondsMeeting Q i, f (x + step t w i) = f x + step t' w' i) →
    ∀ (η : Config (Site t w) n) (η' : Config (Site t' w') n),
      (∀ x ∈ exteriorNeighbours Q, η' (f x) = η x) →
      (condLaw β Q η).map (fun q y => q (e.symm y)) = condLaw β Q' η'

/-- The explicit update preserves continuous tests, for passing the finite-volume Gibbs
identity to local weak limits. Boundedness follows from compactness of the product. -/
def CondUpdateContinuous.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q : Finset (Site t w))
    (f : C(Config (Site t w) n, ℝ)),
    Continuous fun η => ∫ q, f q ∂condUpdate β Q η

/-- Updating a subset of a conditional volume leaves that law unchanged. A subsequent
update of the whole volume also leaves it unchanged. The subset hypothesis comes
from the subdivisions or the fixing of spins in L4753, L4814, L5816–L5825. -/
def CondTower.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q R : Finset (Site t w)), Q ⊆ R →
    ∀ η : Config (Site t w) n,
      (condUpdate β R η).bind (condUpdate β Q) = condUpdate β R η ∧
      (condUpdate β Q η).bind (condUpdate β R) = condUpdate β R η

/-- The torus density is invariant under every update. The two nonzero periods are
supplied by L200; the formula also holds for the smaller nonzero periods. -/
def TorusDisintegration.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w],
    IsGibbsLaw β (torusLaw β t w n)

/-- Bridge from explicit Gibbs updates to Mathlib regular conditional distributions.
Update invariance comes from the torus density, the tower for a finite box with mixed
boundary, or passage of the local Gibbs identities to the plane limit (L239–L246).
The equality holds with respect to the full law evaluated at its exterior projection. -/
def CondDistribBridge.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (μ : Measure (Config (Site t w) n))
    [IsProbabilityMeasure μ] (Q : Finset (Site t w)),
    μ.bind (condUpdate β Q) = μ →
    letI : Nonempty (Config Q n) := (nonempty_of_isProbabilityMeasure μ).map Q.restrict
    ∀ᵐ q ∂μ, condDistrib Q.restrict (exterior Q) μ (exterior Q q) = condLaw β Q q

/-- Integrate a globally integrable test by conditioning in a region. Global
integrability is supplied by the L² pairing or norm estimates at L4753, L5123–L5126
and L5531–L5541. The same assertion applies to a bounded measurable exterior
multiplier times a test. The inner integral is integrable in the outer law. -/
def CondLawFubini.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (μ : Measure (Config (Site t w) n))
    [IsProbabilityMeasure μ] (Q : Finset (Site t w)),
    μ.bind (condUpdate β Q) = μ →
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : Config (Site t w) n → E), Integrable F μ →
      (∀ᵐ η ∂μ, Integrable (fun q => F (glue Q q η)) (condLaw β Q η)) ∧
      Integrable (fun η => ∫ q, F (glue Q q η) ∂condLaw β Q η) μ ∧
      (∫ η, (∫ q, F (glue Q q η) ∂condLaw β Q η) ∂μ) = ∫ q, F q ∂μ

/-- Independence of finitely many disjoint regions with no joining bond, conditional
on the exterior of their union. The geometry is supplied at L4836, L5633 and L5924.
The empty family has the unit product law. -/
def CondSeparated.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n t w : ℕ), 0 < n →
    ∀ (β : ℝ) (Q : ι → Finset (Site t w)),
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) →
      (∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j) →
      ∀ η : Config (Site t w) n,
        (condUpdate β (Finset.univ.biUnion Q) η).map (fun q i => (Q i).restrict q) =
          Measure.pi (fun i => condLaw β (Q i) η)

/-- The conditional laws and the torus law commute with simultaneous orthogonal maps (L5762, L5837, L5869, L6582). -/
def CondLawRotation.Stmt : Prop :=
  ∀ (n t w : ℕ) (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) (g : Amb n ≃ₗᵢ[ℝ] Amb n),
    condLaw β Q (rotConfig g η) = (condLaw β Q η).map (rotConfig g) ∧
    condUpdate β Q (rotConfig g η) = (condUpdate β Q η).map (rotConfig g) ∧
    ∀ [NeZero t] [NeZero w], (torusLaw β t w n).map (rotConfig g) = torusLaw β t w n

/-- The joint law of the exterior and the inside spins, for every law invariant under the conditional update. -/
def CondLawDisintegration.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q : Finset (Site t w)),
    ∃ κ : Kernel (Config {x : Site t w // x ∉ Q} n) (Config Q n), IsMarkovKernel κ ∧
      (∀ η, κ (exterior Q η) = condLaw β Q η) ∧
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ], μ.bind (condUpdate β Q) = μ →
        (μ.map (exterior Q)) ⊗ₘ κ = μ.map (fun q => (exterior Q q, Q.restrict q))

end SigmaModel.Bg
