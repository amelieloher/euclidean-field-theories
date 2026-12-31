module

public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Statements.Loc.Prefix
public import SigmaModel.Statements.Loc.Chords

/-! d.intro.obs, t.step, t.stiff (L327–364, L2141–2172, L2635–2678).
The common setup is monotone in its constants. `PointPredict` and `PointPredictDyadic` read `|b_i - B_i| ≤ A` with the constant `A` of the
rules. -/

@[expose] public section

namespace SigmaModel

/-- A larger constant gives weaker rules. -/
theorem LocRegularRules.mono {K : StepRules} {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {Ag : ℕ → ℝ}
    {A A' : ℝ} {σ : ℕ → ℕ → ℝ} (h : LocRegularRules K φ L Ag A σ) (hA : A ≤ A') :
    LocRegularRules K φ L Ag A' σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, ⟨h4.pos, h4.symm, fun i μ S => (h4.bound i μ S).trans hA, h4.root, h4.nonneg,
    h4.square, h4.base⟩, h5, fun i p hp => ⟨(h6 i p hp).1, fun S => ((h6 i p hp).2 S).trans hA⟩⟩

/-- A larger constant admits fewer tori. -/
theorem StepRules.HasPrefix.mono {K : StepRules} {n : ℕ} {s : StepScales n} {A A' β : ℝ}
    {b : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {j : ℕ} (h : K.HasPrefix s A β b Y j) (hA : A ≤ A') :
    K.HasPrefix s A' β b Y j :=
  ⟨h.1, fun X hX => h.2 X ⟨hX.le, hX.compatible, fun i hi => (hX.long i hi).mono
    (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))⟩⟩

variable {n : ℕ} {φ : ℝ → ℝ} {K : StepRules} {s : StepScales n}
    {Ag : ℕ → ℝ} {F : FormClass} {c₀ c Cst A A' : ℝ} {σ : ℕ → ℕ → ℝ} {β M₀ M₁ : ℝ}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef}

/-- Larger constants give a weaker setup. -/
theorem RegularSetup.mono (h : RegularSetup φ K s Ag F c₀ c Cst A σ β M₀ b B Y κ C O ε)
    (hA : A ≤ A') (hM : M₀ ≤ M₁) : RegularSetup φ K s Ag F c₀ c Cst A' σ β M₁ b B Y κ C O ε :=
  { h with
    valid := by
      obtain ⟨i, h4⟩ := h.valid
      exact ⟨i, h4.pos, h4.symm, fun i μ S => (h4.bound i μ S).trans hA, h4.root, h4.nonneg,
        h4.square, h4.base⟩
    coeff := fun i p hp => ⟨(h.coeff i p hp).1, fun S => ((h.coeff i p hp).2 S).trans hA⟩
    «prefix» := fun i hi => (h.prefix i hi).mono hA
    root := fun i => ⟨(h.root i).symm, (h.root i).form, (h.root i).nonneg,
      fun S => ((h.root i).bound S).trans hA, (h.root i).turn⟩
    strength := fun i hi => ⟨(h.strength i hi).1, (h.strength i hi).2.1,
      (h.strength i hi).2.2.trans hM⟩ }

/-- The rules for Loc. -/
theorem RegularSetup.rules [NeZero s.L]
    (h : RegularSetup φ K s Ag F c₀ c Cst A σ β M₀ b B Y κ C O ε) :
    LocRegularRules K φ s.L Ag A σ :=
  ⟨by have := (h.step 0).grid; rwa [h.grid] at this, h.grid, h.symm, h.valid.2, h.c₀_le, h.coeff⟩

/-- The scales for Loc. -/
theorem RegularSetup.scales (h : RegularSetup φ K s Ag F c₀ c Cst A σ β M₀ b B Y κ C O ε) :
    LocChordScales s s.L s.P s.D s.H M₀ β b B := by
  refine ⟨?_, h.beta_ge, h.strength_zero, h.strength⟩
  cases s with
  | mk L H P D N => exact congrArg (StepScales.mk (n := n) L H P D) h.top

/-- d.intro.obs, t.step, t.stiff (L327–364, L2141–2172, L2635–2678). The existence statement with one constant for the rules and the strengths. -/
def RegularSetupOne.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (L₀ : ℕ), 0 < c₀ ∧ 0 < c ∧ 0 < Cst ∧ 8 ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (κ : ℕ → Lattice → ℝ)
      (C₀ : ℕ → Lattice → Lattice → ℝ) (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
      ∃ P₀ : ℝ, 1000 ≤ P₀ ∧ ∀ P ≥ P₀, ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ D ≥ D₀,
        ∃ A H₀ : ℝ, 3 ≤ A ∧ 2 ≤ H₀ ∧ LocRegularRules K φ L Ag A σpoly ∧
        ∀ H ≥ H₀, ∀ β ≥ H, ∃ (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
          RegularSetup φ K ⟨L, H, P, D, gridTop n L H β⟩ Ag F c₀ c Cst A σpoly β A b B Y κ C₀ O ε

/-- One constant for both follows from the setup, by enlarging `A` after `D` and before `H`. -/
theorem regularSetupOne (h : RegularSetupExists.Stmt) : RegularSetupOne.Stmt := by
  intro n hn φ hφ
  obtain ⟨Ag, F, c₀, c, Cst, L₀, h1, h2, h3, h4, h⟩ := h n hn φ hφ
  refine ⟨Ag, F, c₀, c, Cst, L₀, h1, h2, h3, h4, fun L _ hL hdy => ?_⟩
  obtain ⟨K, A, σ, κ, C, O, ε, hA, hr, P₀, hP₀, h⟩ := h L hL hdy
  refine ⟨K, σ, κ, C, O, ε, P₀, hP₀, fun P hP => ?_⟩
  obtain ⟨D₀, hD₀, h⟩ := h P hP
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  obtain ⟨H₀, M₀, hH₀, -, h⟩ := h D hD
  refine ⟨max A M₀, H₀, hA.trans (le_max_left _ _), hH₀, hr.mono (le_max_left _ _),
    fun H hH β hβ => ?_⟩
  obtain ⟨b, B, Y, h⟩ := h H hH β hβ
  exact ⟨b, B, Y, h.mono (le_max_left _ _) (le_max_right _ _)⟩

end SigmaModel
