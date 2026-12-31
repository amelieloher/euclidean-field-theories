module

public import SigmaModel.Defs.Step.Prefix

/-! x.s89.history (L2721-L2726, L2765, L3046-L3049, L3078-L3082).
Finite histories of `TorusChain.observed`, with the Bayes law at every output. -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

namespace TorusChain

variable (X : TorusChain) {n : ℕ}

/-- The finite sequence of spins indexed by level (L2721). A translated grid uses microscopic
coordinates relative to its origin. -/
abbrev LocHistory (J n : ℕ) := ∀ i : Fin (J + 1), Config (X.Grp i) n

/-- Forward transition density against probability area (L2721, L2740). -/
noncomputable def locTransition (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  ∏ Y, (g i).blockKernel (b i)
    (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) (V Y)

/-- The density at one level, normalized by the microscopic mass, by L2765 and L2785. -/
noncomputable def locDensity (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (q : Config (X.Grp i) n) : ℝ :=
  X.observed g b (X.gibbs β) i q / periodPartition (X.per 0).proj n β

/-- The level-`i` law (L2721). -/
noncomputable def locMarginal (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) :
    Measure (Config (X.Grp i) n) :=
  (productUnif (X.Grp i) n).withDensity fun q => ENNReal.ofReal (X.locDensity g b β i q)

/-- The negative log of the normalized density (L2721). -/
noncomputable def locAction (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (q : Config (X.Grp i) n) : ℝ :=
  -Real.log (X.locDensity g b β i q)

/-- All levels jointly, with density the product of the initial density and the transitions. -/
noncomputable def locHistoryLaw (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) :
    Measure (X.LocHistory J n) :=
  (Measure.pi fun i : Fin (J + 1) => productUnif (X.Grp i.val) n).withDensity fun q =>
    ENNReal.ofReal (X.locDensity g b β 0 (q 0) *
      ∏ i : Fin J, X.locTransition g b i (q i.castSucc) (q i.succ))

/-- `π_i` at a supplied output in the pointwise version of L3046-L3049. -/
noncomputable def locBelow (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (V : Config (X.Grp (i + 1)) n) : Measure (Config (X.Grp i) n) :=
  (productUnif (X.Grp i) n).withDensity fun q =>
    ENNReal.ofReal (X.locDensity g b β i q * X.locTransition g b i q V /
      X.locDensity g b β (i + 1) V)

/-- Measurable with respect to the future levels of the history (L2721, L3028). -/
def IsLocFuture {E : Type*} [MeasurableSpace E] {J : ℕ} (k : ℕ)
    (W : X.LocHistory J n → E) : Prop :=
  Measurable W ∧ DependsOn W {i | k ≤ i.val}

end TorusChain

end SigmaModel

