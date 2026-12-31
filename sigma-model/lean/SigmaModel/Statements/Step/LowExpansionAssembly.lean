module

public import SigmaModel.Statements.Step.Evaluation
public import SigmaModel.Statements.Step.JetAssembly

/-! Deterministic short expansion and kernel replacement (L2036–L2066). -/

@[expose] public section


namespace SigmaModel


/-- Taylor bounds after the finite-region exponent and path identification. -/
def LowTaylorJets {n : ℕ} (X : StepData) (Y : Lattice) (E : Finset (EdgeOf Lattice))
    (W : Fin 2 → Config Lattice n → ℝ) (formal : ℕ → Config Lattice n → ℝ)
    (err₆ err₄ : ℝ) : Prop :=
  Periods.plane.SmoothLe 8 X.u' Y E (fun V => W 0 V + W 1 V - formal 8 V) err₆ ∧
  Periods.plane.SmoothLe 8 X.u' Y E (fun V => W 0 V - formal 6 V) err₄

/-- Bounds of the retained factors before taking any Gaussian moments. -/
def LowFactorSizes {n : ℕ} (X : StepData) (Y : Lattice) (E : Finset (EdgeOf Lattice))
    (W : Fin 2 → Config Lattice n → ℝ) (g₂ g₄ : ℝ) : Prop :=
  Periods.plane.SmoothLe 8 X.u' Y E (W 0) g₂ ∧ Periods.plane.SmoothLe 8 X.u' Y E (W 1) g₄

/-- Deterministic window evaluation, Taylor remainder and retained sizes with common cutoffs. -/
def LowExpansionParts.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    let I := X₀.shortIn n
    let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
    I.AvgOne ∧ ∀ (Y : Lattice) (B : Finset Lattice), Periods.plane.ball X₀.M' Y ⊆ B →
      ∀ Z ∈ X.calm B K,
        let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        let W := fun (j : Fin 2) (V : Config Lattice n) => X.lowExpo (X.calmState B V Z) j Y
        let formal := fun (N : ℕ) (V : Config Lattice n) =>
          ∑ j ∈ Finset.range N, X₀.eps ^ ((j : ℤ) - 2) *
            (PowerSeries.coeff j (I.exponentAt Y)).eval
              (X₀.legs Y V (X.noiseField B Z))
        (∀ j < 8, ∀ (V : Config Lattice n), (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
          (PowerSeries.coeff j (I.exponentAt Y)).HasEvalJets
            (fun V' => X₀.legs Y V' (X.noiseField B Z)) 8 V) ∧
        LowTaylorJets X₀ Y E W formal (K * X₀.eps ^ 6 * X₀.big ^ m)
          (K * X₀.eps ^ 4 * X₀.big ^ m) ∧
        LowFactorSizes X₀ Y E W (K * X₀.eps ^ 2 * X₀.big ^ m)
          (K * X₀.eps ^ 4 * X₀.big ^ m)

/-- Assemble the window estimates at the same noise and geometry. -/
theorem lowExpansion (h : LowExpansionParts.Stmt) : LowExpansion.Stmt := by
  intro n Cl hn hCl
  exact Uniformly.mono (by omega) (h n Cl hn hCl) fun _ _ _ _ _ H =>
    ⟨H.1, fun Y B hB Z hZ => by
      obtain ⟨he, ⟨h6, h4⟩, ⟨h2, hSize⟩⟩ := H.2 Y B hB Z hZ
      exact ⟨he, h6, h4, h2, hSize⟩⟩

/-- Comparison of the short and full kernel rows before the paired sums are telescoped.
Uses the window covariance and precision estimates at L2040–L2055. -/
def LowKernelRows.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun _ K X₀ =>
    ((X₀.shortIn n).ops.sub (X₀.formalIn n).ops).SmallOn X₀.g Periods.plane
      Periods.plane K⁻¹ (K * Real.exp (-K⁻¹ * X₀.M))

/-- Connected kernel replacement before reducing the exact orders. Uses LowKernelRows and
FormalReplacementBounds. The exact series identities are named by FormalOrders. -/
def LowKernelConnected.Stmt : Prop :=
  LowKernelRows.Stmt → FormalOrders.Stmt → StepEvaluation.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ => ∀ Y : Lattice,
    let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
    let I := X₀.formalIn n
    (∀ j < 6, (I.lowCoef j Y) =
      if j = 2 then I.second Y else if j = 4 then I.fourth Y else 0) ∧
    (∀ (V : Config Lattice n), (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
      (∀ j < 6, ((X₀.shortIn n).lowCoef j Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V) ∧
      (I.second Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V ∧
      (I.fourth Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V) ∧
    Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V : Config Lattice n =>
        ∑ j ∈ Finset.range 6, X₀.eps ^ j * ((X₀.shortIn n).lowCoef j Y).eval (X₀.legs Y V 0) -
          ∑ j ∈ Finset.range 6, X₀.eps ^ j * (I.lowCoef j Y).eval (X₀.legs Y V 0))
      (K * X₀.eps ^ 6 * X₀.big ^ m)

/-- Reduce the exact orders after the connected replacement. -/
theorem lowKernels (h : LowKernelConnected.Stmt) (hR : LowKernelRows.Stmt)
    (hO : FormalOrders.Stmt) (hE : StepEvaluation.Stmt) : LowKernels.Stmt := by
  intro n Cl hn hCl
  exact Uniformly.mono (by omega) (h hR hO hE n Cl hn hCl) fun _ _ X _ _ H Y => by
    obtain ⟨ho, he, ht⟩ := H Y
    refine ⟨he, ?_⟩
    have heq : (fun V : Config Lattice n =>
        ∑ j ∈ Finset.range 6, X.eps ^ j * ((X.formalIn n).lowCoef j Y).eval (X.legs Y V 0)) =
        fun V => X.eps ^ 2 * ((X.formalIn n).second Y).eval (X.legs Y V 0) +
          X.eps ^ 4 * ((X.formalIn n).fourth Y).eval (X.legs Y V 0) := by
      funext V
      have h0 : (0 : Gram Lattice Lattice).eval (X.legs Y V 0) = 0 := by
        simp [Gram.eval]
      simp [Finset.sum_range_succ, ho 0 (by decide), ho 1 (by decide), ho 2 (by decide),
        ho 3 (by decide), ho 4 (by decide), ho 5 (by decide), h0]
    simpa only [congrFun heq] using ht

end SigmaModel
