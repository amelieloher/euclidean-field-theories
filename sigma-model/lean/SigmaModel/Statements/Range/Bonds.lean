module

public import SigmaModel.Defs.Range.Bonds
public import SigmaModel.Defs.Range.Tests
public import SigmaModel.Statements.Range.Spectral
public import SigmaModel.Statements.Mass.Local

/-!
# l.range.bonds and its steps (P2:L6358–6457)
All limits are uniform in eligible integer periods, at fixed time before
temperature tends to infinity. The lower response uses only the positive
infinite-lattice kernel, with no Gaussian approximation of the spin law.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

/-- b.range.lattice-heat, P2:L6391–6397. The nonnegative Poisson kernel
has mass one, acts by convolution, and solves the spatial heat equation.
The finite period may be three, so every formula is cyclic. -/
def RelaxBondLatticeKernel.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (t : ℝ), 0 ≤ t →
    ∀ f : Site R R → ℝ,
      (∀ x, Summable (fun j : ℕ =>
        (4 * t) ^ j / (j.factorial : ℝ) * (relaxBondAverage^[j]) f x)) ∧
      (let p := relaxBondHeat (R := R) t (fun x => if x = 0 then 1 else 0)
       (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
       ∀ x, relaxBondHeat t f x = ∑ y, p y * f (x - y)) ∧
      (∑ x, |relaxBondHeat t f x|) ≤ ∑ x, |f x| ∧
      (∀ x, relaxBondHeat 0 f x = f x) ∧
      ∀ x, HasDerivWithinAt (fun s => relaxBondHeat s f x)
        (-4 * (relaxBondHeat t f x - relaxBondAverage (relaxBondHeat t f) x))
        (Set.Ici 0) t

/-- b.range.lattice-heat, P2:L6434–6437. Uniform convergence on compact
time windows follows from the Poisson tail and matching finite walks.
Strict positivity is asserted for positive times only. -/
def RelaxBondLatticeLimit.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ t : ℝ, 0 < t → 0 < relaxBondKLimit t ∧ relaxBondKLimit t ≤ C / (1 + t) ^ 2) ∧
    ContinuousOn relaxBondKLimit (Set.Ici 0) ∧
    IntegrableOn relaxBondKLimit (Set.Ioi 0) ∧
    ∀ (T ε : ℝ), 0 ≤ T → 0 < ε → ∃ R₀ : ℕ, 3 ≤ R₀ ∧
      ∀ (R : ℕ) [NeZero R], R₀ ≤ R → ∀ t ∈ Set.Icc 0 T,
        |relaxBondK R t - relaxBondKLimit t| ≤ ε

/-- P2:L6381–6384, from the spin difference input P2:L801–809.
The moment constant precedes m, its threshold follows m. Only even
integer moments are needed here. -/
def RelaxBondMoments.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
    -- A single C works at every fixed displacement.
    ∀ m : ℕ, 1 ≤ m → ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
        ∀ x : Site R R, ∀ i : Fin 2,
          eLpNorm (fun q : Config (Site R R) n => √β •
            ((q x : Amb n) - (q (x + m • step R R i) : Amb n)))
            (p : ℝ≥0∞) (torusLaw β R R n) ≤
              ENNReal.ofReal (C * √(Real.log (2 + m)))

/-- u.range.bondmoment, P2:L6379–6389. The two actual smooth bond
energies have bounded norm and gradient energy at most C β. -/
def RelaxBondTestEnergy.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
        let μ := torusLaw β R R n
        ∀ [IsProbabilityMeasure μ],
        ∃ F G : RangeState μ,
          IsInvariantTest μ ({0, step R R 1} : Finset _) F ∧
          IsInvariantTest μ ({step R R 0, step R R 0 + step R R 1} : Finset _) G ∧
          F ∈ gradGraph μ ∧ G ∈ gradGraph μ ∧
          F.fst = relaxBondW μ β (relaxBondF R) ∧
          G.fst = relaxBondW μ β (relaxBondG R) ∧
          ‖F.fst‖ ≤ C ∧ ‖G.fst‖ ≤ C ∧
          ‖F.snd‖ ^ 2 + ‖G.snd‖ ^ 2 ≤ C * β

/-- u.range.bond-average, P2:L6391–6403. Uniform L⁴ smallness after
large spatial heat time. First choose m, then the time threshold,
then the inverse-temperature threshold for that fixed m. -/
def RelaxBondAverageTail.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε →
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
          eLpNorm (relaxBondV (n := n) β (relaxBondHeat T (relaxBondF R))) 4
            (torusLaw β R R n) ≤ ENNReal.ofReal ε

/-- u.range.bond-drift, generator calculation, P2:L6405–6419.
The scaled generator of a centred quadratic observable; the constant
carré du champ disappears on centring. The one-site drift has the stated
sign for the positive lattice Laplacian. -/
def RelaxBondGenerator.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ β : ℝ, 0 < β →
    let μ := torusLaw β R R n
    ∀ [IsProbabilityMeasure μ], ∀ f : Site R R → ℝ,
    let drift := fun (q : Config (Site R R) n) (x : Site R R) =>
      (((n : ℝ) - 1) / β -
        (∑ i : Fin 2, (‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 +
          ‖(q x : Amb n) - (q (x - step R R i) : Amb n)‖ ^ 2)) / 2) • (q x : Amb n)
    let lin := fun q => relaxBondV β (fun x => 4 * (f x - relaxBondAverage f x)) q +
      √β • ∑ x, f x • drift q x
    let raw := fun q => (2 * β * ⟪relaxBondV β f q, lin q⟫_ℝ : ℝ)
    ∃ h : FunL2 μ,
      Bg.Spectrum.IsGenerator (gradGraph μ) (relaxBondW μ β f) h ∧
      h =ᵐ[μ] fun q => ((raw q - ∫ η, raw η ∂μ : ℝ) : ℂ)

/-- u.range.bond-drift, P2:L6421–6425. Duhamel on the scaled heat and
the generator norm bound on the fixed translated test. -/
def RelaxBondHeatCompare.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
        let μ := torusLaw β R R n
        ∀ [IsProbabilityMeasure μ],
        (∀ t : ℝ, 0 ≤ t →
          ‖heat μ (t / β) (relaxBondW μ β (relaxBondF R)) -
            relaxBondW μ β (relaxBondHeat t (relaxBondF R))‖ ≤ C * t / √β) ∧
        ∃ h : FunL2 μ,
          Bg.Spectrum.IsGenerator (gradGraph μ) (relaxBondW μ β (relaxBondG R)) h ∧
          ‖h‖ ≤ C * β

/-- u.range.bond-response, derivative identities P2:L6427–6433.
The right derivative at zero is unnecessary for the integration.
The errors are uniform on compact time windows. -/
def RelaxBondDerivatives.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
        let μ := torusLaw β R R n
        ∀ [IsProbabilityMeasure μ],
        ContinuousOn (relaxBondA μ β) (Set.Ici 0) ∧
        ContinuousOn (relaxBondC μ β) (Set.Ici 0) ∧
        ∀ t : ℝ, 0 < t → ∃ A' C' : ℝ,
          HasDerivAt (relaxBondA μ β) A' t ∧
          HasDerivAt (relaxBondC μ β) C' t ∧
          |-A' - ((n : ℝ) - 1) * relaxBondK R t| ≤ C / √β ∧
          |-C' - 4 * relaxBondK R t * relaxBondA μ β t| ≤ C * (1 + t) / √β

/-- u.range.bond-response, P2:L6438–6443. Integrate the first
derivative formula up to a fixed large T, using the vanishing L⁴
spatial average to control the tail in A and in the nonlinear heat. -/
def RelaxBondLinearLimit.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
          let μ := torusLaw β R R n
          ∀ [IsProbabilityMeasure μ],
          ‖heat μ (T / β) (relaxBondW μ β (relaxBondF R))‖ ≤ ε ∧
          ∀ t ∈ Set.Icc 0 T,
            |relaxBondA μ β t - ((n : ℝ) - 1) *
              (∫ s in Set.Ioi t, relaxBondKLimit s)| ≤ ε

/-- u.range.bond-response, P2:L6445–6456. The limiting Laplace
transform is uniformly positive on scaled shifts in [0,1].
The supremum over periods is expressed by the uniform threshold. -/
def RelaxBondResponse.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      IntegrableOn (fun t => Real.exp (-u * t) * relaxBondKLimit t *
        (∫ s in Set.Ioi t, relaxBondKLimit s)) (Set.Ioi 0)) ∧
    ∃ c : ℝ, 0 < c ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        c ≤ 4 * ((n : ℝ) - 1) * (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-u * t) * relaxBondKLimit t *
            (∫ s in Set.Ioi t, relaxBondKLimit s))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
          let μ := torusLaw β R R n
          ∀ [IsProbabilityMeasure μ], ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
          |(relaxScalarPairing (β * u) (relaxBondW μ β (relaxBondG R))
              (relaxBondW μ β (relaxBondF R))).re -
            4 * ((n : ℝ) - 1) * (∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-u * t) * relaxBondKLimit t *
                (∫ s in Set.Ioi t, relaxBondKLimit s))| ≤ ε

/-- l.range.bonds, P2:L6358–6364 and L6456. Dependence on the
previously chosen C₀ is explicit. Common planar representatives may
be taken before fixing z; just rescale both raw bond energies. -/
def RelaxBondTests.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∀ C₀ : ℝ, 2 ≤ C₀ →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ F G : LocalFun (Site 0 0) n,
        F.sites = {0, step 0 0 1} ∧
        G.sites = {step 0 0 0, step 0 0 0 + step 0 0 1} ∧
        ∀ z : ℝ, β / C₀ ^ 2 ≤ z → z ≤ β →
          RelaxCommonTestPair n a β z c C F G

end SigmaModel
