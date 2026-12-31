module

public import KPZ.Statements.Sec11.Existence

/-! # The steps in the proof of Theorem 11.1

The first part of Theorem 11.1 has a long proof. Here it is cut into the steps of the paper.
Except for `scaled_height_estimates`, each statement repeats clauses of the theorem word for word. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- Step 1 in the proof of Theorem 11.1: the heights before the limit.
In order: the weighted growth in space and the increment in time at a point, the two bounds of
(11.9); the modulus in space (11.10); the modulus in time, uniformly on a ball; and (11.12), where
the height at the later time is close to the maximum over the position at the earlier time, with
the maximisers in a ball whose radius is bounded in probability.
The constant depends on the mollifier, the window, the growth exponents and `p`, and not on
the times, the radius `M` or the sequence. The norms are those of extended nonnegative suprema.
The maximum in the last part is attained almost surely for large indices, so the real supremum
in the error has this value there. -/
def scaled_height_estimates.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ S : ℕ → StationaryScale η Cw, IsJointScaling η (fun n => (S n).toKernelScale) →
    (∀ s : ℝ,
      let X := fun n (ω : (S n).toKernelScale.Ω) => ⨆ x : Plane, ENNReal.ofReal
        (|(S n).heightSlice s ω x - (S n).heightSlice s ω 0| / (1 + ‖x‖) ^ (9 / 10 : ℝ))
      (∀ᶠ n in atTop, MemLp (X n) (ENNReal.ofReal p) (S n).toKernelScale.P) ∧
        limsup (fun n => eLpNorm (X n) (ENNReal.ofReal p) (S n).toKernelScale.P) atTop ≤
          ENNReal.ofReal C) ∧
    (∀ᶠ n in atTop, ∀ (s s' : ℝ) (x : Plane), s < s' → s' ≤ s + 1 →
      let X := fun ω => (S n).heightSlice s' ω x - (S n).heightSlice s ω x
      MemLp X (ENNReal.ofReal p) (S n).toKernelScale.P ∧
        eLpNorm X (ENNReal.ofReal p) (S n).toKernelScale.P ≤
          ENNReal.ofReal (C * ((s' - s) + 2 / (S n).T) ^ δ)) ∧
    (∀ M s τ : ℝ, 1 ≤ M → 0 < τ → τ ≤ 1 →
      let X := fun n (ω : (S n).toKernelScale.Ω) =>
        ⨆ (x : Plane) (x' : Plane) (_ : ‖x‖ < M ∧ ‖x'‖ < M ∧ ‖x - x'‖ ≤ τ),
          ENNReal.ofReal |(S n).heightSlice s ω x - (S n).heightSlice s ω x'|
      (∀ᶠ n in atTop, MemLp (X n) (ENNReal.ofReal p) (S n).toKernelScale.P) ∧
        limsup (fun n => eLpNorm (X n) (ENNReal.ofReal p) (S n).toKernelScale.P) atTop ≤
          ENNReal.ofReal (C * M * τ ^ (δ / 2))) ∧
    (∀ M s s' : ℝ, 1 ≤ M → s < s' → s' ≤ s + 1 →
      let X := fun n (ω : (S n).toKernelScale.Ω) =>
        ⨆ (x : Plane) (_ : ‖x‖ < M),
          ENNReal.ofReal |(S n).heightSlice s' ω x - (S n).heightSlice s ω x|
      (∀ᶠ n in atTop, MemLp (X n) (ENNReal.ofReal p) (S n).toKernelScale.P) ∧
        limsup (fun n => eLpNorm (X n) (ENNReal.ofReal p) (S n).toKernelScale.P) atTop ≤
          ENNReal.ofReal (C * M * (s' - s) ^ (δ / 2))) ∧
    ∀ M s t : ℝ, 1 ≤ M → s < t →
      let f := fun n (ω : (S n).toKernelScale.Ω) (y x : Plane) =>
        (S n).heightSlice s ω x + (S n).toKernelScale.landscape η s t x y ω
      let F := fun n (ω : (S n).toKernelScale.Ω) y => ⨆ x : Plane, f n ω y x
      ∃ N : (n : ℕ) → (S n).toKernelScale.Ω → ℝ,
        IsBoundedInProbability (fun n => (S n).toKernelScale.P) N ∧
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).toKernelScale.P, 0 ≤ N n ω ∧
          ∀ y : Plane, ‖y‖ < M →
            IsAttainedMax (f n ω y) (F n ω y) ∧
            ∀ x, f n ω y x = F n ω y → ‖x‖ < M + N n ω) ∧
        ErrorsTendToZero (fun n => (S n).toKernelScale.P) (fun n ω =>
          ⨆ (y : Plane) (_ : ‖y‖ < M), ENNReal.ofReal |(S n).heightSlice t ω y - F n ω y|)

/-- Step 2 in the proof of Theorem 11.1: every sequence has a subsequence with a strong limit. -/
def strong_limit_exists.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    ∀ S : ℕ → StationaryScale η Cw, IsJointScaling η (fun n => (S n).toKernelScale) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Z : Ω → Landscape × LimitHeight), StrongLimitAlong P Z (S ∘ φ)

/-- Step 3 in the proof of Theorem 11.1: part (i) at fixed times, and `h₀(0) = 0`. -/
def strong_limit_fixed_time_maximum.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      (∀ᵐ ω ∂P, (Z ω).2 (0, 0) = 0) ∧
      (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
        ∀ᵐ ω ∂P, HasMaxCompositionAt (Z ω).1 s u t hsu hut) ∧
      ∀ (s t : ℝ) (hst : s < t),
        ∀ᵐ ω ∂P, HasHeightUpdateAt (Z ω).1 (Z ω).2 s t hst

/-- Step 4 in the proof of Theorem 11.1, part (ii): independence. -/
def strong_limit_independence.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      (∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, OrdConnected (I i)) →
        Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j))) →
        iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P) ∧
      ∀ s : ℝ, Indep (landscapeSigma (fun ω => (Z ω).1) (Ici s))
        (MeasurableSpace.comap (fun ω => limitShape (Z ω).2 s) inferInstance) P

/-- Step 4 in the proof of Theorem 11.1, part (iii): the two invariances. -/
def strong_limit_invariance.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      (∀ (a : ℝ) (b : Plane), P.map (fun ω => translateLimit a b (Z ω)) = P.map Z) ∧
      ∀ e : Plane, P.map (fun ω => shearLandscape e (Z ω).1) = P.map (fun ω => (Z ω).1)

/-- The first part of Theorem 11.1 from its steps. -/
theorem strong_limit_exists_and_fixed_time_properties_of_steps
    (h1 : strong_limit_exists.Stmt)
    (h2 : strong_limit_fixed_time_maximum.Stmt)
    (h3 : strong_limit_independence.Stmt)
    (h4 : strong_limit_invariance.Stmt) :
    strong_limit_exists_and_fixed_time_properties.Stmt := by
  intro η Cw hCw
  refine ⟨h1 η Cw hCw, fun Ω _ P _ Z hZ => ?_⟩
  obtain ⟨a, b, c⟩ := h2 η Cw hCw Ω P Z hZ
  obtain ⟨d, e⟩ := h3 η Cw hCw Ω P Z hZ
  obtain ⟨f, g⟩ := h4 η Cw hCw Ω P Z hZ
  exact ⟨a, b, c, d, e, f, g⟩

end KPZ.Foundations
