module

public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Statements.Spin.Means

/-! d.intro.obs, t.step and t.stiff (L327–L364, L2141–L2167, L2635–L2678).
Common inputs to the spin estimates at every prefix (L3247, L3652–L3659). -/

@[expose] public section

namespace SigmaModel

/-- The Drift setup provides the forms, prefixes and strength comparisons used by Spin. -/
theorem SpinMeanSetup.ofRegular {n : ℕ} {φ : ℝ → ℝ} {K : StepRules} {s : StepScales n}
    {Ag : ℕ → ℝ} {F : FormClass} {c₀ c Cst A : ℝ} {σ : ℕ → ℕ → ℝ} {β M₀ : ℝ}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef}
    (h : RegularSetup φ K s Ag F c₀ c Cst A σ β M₀ b B Y κ C O ε) :
    SpinMeanSetup φ K s A F σ β M₀ b B Y κ C := by
  have hInput : SpinActionInput K s F κ σ A β b Y :=
    ⟨h.prefix, h.base, h.strength_zero, h.poly_zero, h.lawful,
      fun i hi => ⟨h.form i, h.coeff i, (h.strength i hi).1, h.root i⟩⟩
  have hScaleEq : s = ⟨s.L, s.H, s.P, s.D, gridTop n s.L s.H β⟩ := by
    cases s with
    | mk L H P D N => exact congrArg (StepScales.mk (n := n) L H P D) h.top
  have hScales : LocChordScales s s.L s.P s.D s.H M₀ β b B :=
    ⟨hScaleEq, h.beta_ge, h.strength_zero, h.strength⟩
  exact ⟨h.grid, hInput, h.form, h.tower, h.symm, h.valid, h.c₀_le, h.coeff,
    h.p_large, h.h_large, hScales⟩

/-- Theorem B and t.step, L339–L364, L2141–L2167 and L2635–L2678.
The ordinary tower and stopped run supply the common regular prefix, all strengths,
the free forms and valid geometry. This statement concerns the inputs to
`SpinVarianceAccumulation` and carries no integrals. -/
def SpinSetupExists.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ (Agrid : ℕ → ℝ) (F : FormClass) (L₀ : ℕ), 3 ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L → (ordinaryGrid φ L).IsRegular Agrid ∧
    ∃ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A M₀ P D H₀ : ℝ), 0 < A ∧ 0 < M₀ ∧ 1 < H₀ ∧
    ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
    ∃ (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (κ : ℕ → Lattice → ℝ)
      (C : ℕ → Lattice → Lattice → ℝ),
      SpinMeanSetup φ K (⟨L, H, P, D, gridTop n L H β⟩ : StepScales n) A F σpoly β M₀ b B Y κ C

/-- Instantiate the fixed cutoffs of the variance setup from Drift's general setup. -/
theorem spin_setup_exists (h : RegularSetupExists.Stmt) : SpinSetupExists.Stmt := by
  intro n hn φ hφ
  obtain ⟨Ag, F, c₀, c, Cst, L₀, _, _, _, hL₀, h⟩ := h n hn φ hφ
  refine ⟨Ag, F, L₀, by omega, ?_⟩
  intro L _ hL hdy
  obtain ⟨K, A, σ, κ, C, O, ε, hA, hr, P, _, h⟩ := h L hL hdy
  obtain ⟨D, _, h⟩ := h P le_rfl
  obtain ⟨H₀, M₀, hH, hM, h⟩ := h D le_rfl
  exact ⟨hr.1, K, σ, A, M₀, P, D, H₀, by linarith, hM, by linarith,
    fun H β hH' hβ => by
      obtain ⟨b, B, Y, hs⟩ := h H hH' β hβ
      exact ⟨b, B, Y, κ, C, SpinMeanSetup.ofRegular hs⟩⟩

end SigmaModel


