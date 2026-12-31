module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Statements.Obs.Scales

/-!
# The inequalities for large `H` at one step (paper, L1016-L1030, L1302-L1311)

`LargeStep` puts the inequalities of `LargeScales` into the variables of a step. `Uniformly.step` is
the way to use them: a bound `Q` implies a bound `Q'` with new constants, for large `H`.
-/

@[expose] public section

namespace SigmaModel

/-- The inequalities for large `H`, for a fixed power `s` and a constant `K`. -/
structure StepData.IsLarge (X : StepData) (s : ℕ) (K : ℝ) : Prop where
  /-- `X_* ≥ 1`, `b ≥ 1` -/
  normal : X.IsNormal
  /-- `p ≥ 1` -/
  one_le_p : 1 ≤ X.p
  /-- `M` and `M'` are large -/
  range : K ≤ X.M ∧ K ≤ X.M'
  /-- `M'` and `M` are comparable -/
  ratioM : X.M' ≤ X.M ∧ (X.M : ℝ) ≤ 2 * X.M'
  /-- `u` and `u'` are comparable -/
  ratioU : 0 < X.u ∧ X.u ≤ X.u' ∧ X.u' ≤ 2 * X.u
  /-- `u` is `g p` up to a factor (L1580) -/
  window : X.eps * X.p ≤ 2 * X.u ∧ X.u ≤ 2 * (X.eps * X.p)
  /-- `g` beats every power of `X_*` -/
  small : K * X.big ^ s * X.eps ≤ 1
  /-- the threshold beats powers of `M` -/
  cost : K * (X.M : ℝ) ^ s ≤ X.p
  /-- the masks are local -/
  mask : K * Real.log (2 / X.u) ≤ X.M
  /-- tails beyond `M` -/
  tail : K * X.big ^ s * X.b ^ s * Real.exp (-(X.M : ℝ) / K) ≤ 1
  /-- Gaussian tails beyond `p` -/
  gauss : K * X.big ^ s * X.b ^ s * Real.exp (-X.p ^ 2 / K) ≤ 1
  /-- the weights of long bonds -/
  weight : K * X.big ^ s * X.b ^ s * Real.exp (-X.p ^ (1 / 4 : ℝ) / 2) ≤ 1

/-- **The inequalities for large `H` at one step** (x.s45.scales). The threshold for `P_cut` depends
on the power only. From `LargeScales`. -/
def LargeStep.Stmt : Prop :=
  ∀ (n s : ℕ) (Cl : StepClass), 3 ≤ n → ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∀ L : ℕ, 2 ≤ L →
    ∀ K : ℝ, 1 ≤ K →
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ (σ : ℕ → ℕ → ℝ) (a W Kc : ℝ) (k : ℕ), 1 ≤ k → ∀ X : StepData,
      X.IsRegular Cl n L σ a W Kc P H k → X.IsLarge s K

/-- **A bound with new constants, for large `H`**. The new power `f' m` and the power `f m` in the
inequalities may depend on the old power only, the new constant and the constant `F m K` also on
`K`. -/
theorem UniformlyFrom.step {L₀ n : ℕ} {Cl : StepClass} {Q Q' : ℕ → ℝ → StepData → Prop}
    (hS : LargeStep.Stmt)
    (hn : 3 ≤ n) (hL₀ : 2 ≤ L₀) (h : UniformlyFrom L₀ n Cl Q) (f f' : ℕ → ℕ) (F F' : ℕ → ℝ → ℝ)
    (hF' : ∀ m K, 1 ≤ K → 1 ≤ F' m K)
    (hQ : ∀ m K X, 1 ≤ K → X.IsLarge (f m) (max 1 (F m K)) → Q m K X → Q' (f' m) (F' m K) X) :
    UniformlyFrom L₀ n Cl Q' := by
  obtain ⟨m, P₀, h⟩ := h
  obtain ⟨P₁, hS⟩ := hS n (f m) Cl hn
  refine ⟨f' m, max P₀ P₁, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨F' m K, hF' m K hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P (le_trans (le_max_left _ _) hP)
  obtain ⟨H₁, hS⟩ := hS P (le_trans (le_max_right _ _) hP) L (hL₀.trans hL)
    (max 1 (F m K)) (le_max_left _ _)
  exact ⟨max H₀ H₁, fun H hH k hk X hX => hQ m K X hK
    (hS H (le_trans (le_max_right _ _) hH) σ a W Kc k hk X hX)
    (h H (le_trans (le_max_left _ _) hH) k hk X hX)⟩

/-- **A bound with new constants, for large `H`**. The new power `f' m` and the power `f m` in the
inequalities may depend on the old power only, the new constant and the constant `F m K` also on
`K`. -/
theorem Uniformly.step {n : ℕ} {Cl : StepClass} {Q Q' : ℕ → ℝ → StepData → Prop}
    (hS : LargeStep.Stmt)
    (hn : 3 ≤ n) (h : Uniformly n Cl Q) (f f' : ℕ → ℕ) (F F' : ℕ → ℝ → ℝ)
    (hF' : ∀ m K, 1 ≤ K → 1 ≤ F' m K)
    (hQ : ∀ m K X, 1 ≤ K → X.IsLarge (f m) (max 1 (F m K)) → Q m K X → Q' (f' m) (F' m K) X) :
    Uniformly n Cl Q' := by
  obtain ⟨L₀, h⟩ := h.exists_from
  exact ((h.raise (le_max_left _ _)).step hS hn (le_max_right _ _) f f' F F' hF' hQ).toUniformly

end SigmaModel

