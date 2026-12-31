module

public import SigmaModel.Proofs.Spin.Output.Potential
public import SigmaModel.Proofs.Spin.Output.Precision
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Loc.FreeMoment.Kernels
import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-! Uniform finite kernel bounds for SpinOutputRegular, L5212–L5218. -/

public section

namespace SigmaModel.SpinOutput

open scoped Matrix
open Matrix

theorem auxiliary_cardinality (a : ℝ) (ha : 1 ≤ a) (L : ℕ) [NeZero L] (n : ℕ) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ b σ : ℝ, 1 ≤ b → 1 ≤ σ → Real.log b ≤ 2 * σ →
      let X := spinAux L (spinRadius a b)
      (Fintype.card (X.Grp 0 × Fin n) : ℝ) ≤ N * σ ^ 20 ∧
      (Fintype.card (X.Grp 1 × Fin n) : ℝ) ≤ N * σ ^ 20 := by
  let E := a * (2 ^ 10 + 1) + 1
  let N := 1 + ((L : ℝ) * (8 * E + 3)) ^ 2 * n
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have ha₀ : 0 ≤ a := by linarith
  refine ⟨N, le_add_of_nonneg_right (by positivity), ?_⟩
  intro b σ hb hs hlog X
  have hσ : 0 ≤ σ := by linarith
  have hs' : 1 ≤ σ ^ 10 := one_le_pow₀ hs
  have hpow := pow_le_pow_left₀ (Real.log_nonneg hb) hlog 10
  rw [mul_pow] at hpow
  have hceil : (⌈Real.log b ^ 10⌉₊ : ℝ) ≤ (2 ^ 10 + 1) * σ ^ 10 := by
    linarith [(Nat.ceil_lt_add_one (pow_nonneg (Real.log_nonneg hb) 10)).le]
  let r := spinRadius a b
  have hr : (r : ℝ) ≤ E * σ ^ 10 := by
    unfold r spinRadius
    have h := Nat.ceil_lt_add_one (show 0 ≤ a * (⌈Real.log b ^ 10⌉₊ : ℝ) by positivity)
    dsimp only [E]
    nlinarith only [h.le, mul_le_mul_of_nonneg_left hceil ha₀, hs']
  let k := ⌈4 * (r : ℝ) / L⌉₊
  have hk : (k : ℝ) ≤ 4 * (r : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 4 * (r : ℝ) / L by positivity)).le.trans
      (add_le_add_left (div_le_self (by positivity) hL) _)
  have hside : (spinAuxSide L r : ℝ) ≤ (8 * E + 3) * σ ^ 10 := by
    change ((2 * k + 1 : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith only [hk, hr, hs']
  have hc₀ : (Fintype.card (X.Grp 0 × Fin n) : ℝ) =
      ((L : ℝ) * spinAuxSide L r) ^ 2 * n := by
    change (Fintype.card (Site (towerSide L (spinAuxSide L r) 1 0)
      (towerSide L (spinAuxSide L r) 1 0) × Fin n) : ℝ) = _
    have h : towerSide L (spinAuxSide L r) 1 0 = L * spinAuxSide L r := by simp [towerSide]
    simp only [Site, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [h]
    push_cast
    ring
  have hc₁ : (Fintype.card (X.Grp 1 × Fin n) : ℝ) =
      (spinAuxSide L r : ℝ) ^ 2 * n := by
    change (Fintype.card (Site (towerSide L (spinAuxSide L r) 1 1)
      (towerSide L (spinAuxSide L r) 1 1) × Fin n) : ℝ) = _
    have h : towerSide L (spinAuxSide L r) 1 1 = spinAuxSide L r := by simp [towerSide]
    simp only [Site, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [h]
    push_cast
    ring
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ (L : ℝ) * spinAuxSide L r)
      (mul_le_mul_of_nonneg_left hside (by positivity : 0 ≤ (L : ℝ))) 2)
    (Nat.cast_nonneg (α := ℝ) n)
  have h' : ((L : ℝ) * spinAuxSide L r) ^ 2 * n ≤ N * σ ^ 20 := by
    refine h.trans ?_
    dsimp only [N]
    rw [show ((L : ℝ) * ((8 * E + 3) * σ ^ 10)) ^ 2 * n =
      (((L : ℝ) * (8 * E + 3)) ^ 2 * n) * σ ^ 20 by ring]
    gcongr
    linarith
  refine ⟨hc₀.trans_le h', hc₁.trans_le ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) hL) 2) (Nat.cast_nonneg n)).trans h'

/-- Both the covariance and prediction rows have uniform absolute sums after folding. -/
theorem kernel_rows (hCov : Covariance.Stmt) (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {r n : ℕ} (D : SpinAuxiliary L r n)
      (O : StepOps Lattice Lattice) (c C : ℝ)
      (κ : Lattice → ℝ) (P : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
      O.IsRegularStep (ordinaryGrid φ L) A F D.c₀ c C κ P ε ε' →
      D.ops = O.fold ((spinAux L r).per 0) ((spinAux L r).per 1) →
      (∀ x, ∑ y, ‖D.ops.cov x y‖ ≤ B) ∧ (∀ x, ∑ y, ‖D.ops.pred x y‖ ≤ B) ∧
      ∀ x y, ‖D.ops.avg y x‖ ≤ B := by
  let g := ordinaryGrid φ L
  by_cases hg : g.IsRegular A
  · obtain ⟨B, hB, hrow⟩ := LocFreeMoment.uniformKernelRows hCov A F g hg
    obtain ⟨r₀, c₀, _, _, hAvg⟩ := ObsFold.avg_abs hg
    let B' := max 1 (max B r₀)
    refine ⟨B', le_max_left _ _, ?_⟩
    intro r n D O c C κ P ε ε' hO hD
    obtain ⟨_, hcov, hpred⟩ := hrow κ P hO.form hO.cov
    let X := spinAux L r
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hD]
      change ∑ y, ‖foldKernel (X.per 0).lift (X.per 0).proj O.cov x y‖ ≤ _
      rw [hO.step.1]
      exact (LocFreeMoment.fold_row_bound _ _ _ x (hcov _).1 (hcov _).2).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro x
      rw [hD]
      change ∑ y, ‖foldKernel (X.per 0).lift (X.per 1).proj O.pred x y‖ ≤ _
      rw [hO.step.2.1]
      exact (LocFreeMoment.fold_row_bound _ _ _ x (hpred _).1 (hpred _).2).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro x y
      rw [hD]
      change ‖foldKernel (X.per 1).lift (X.per 0).proj O.avg y x‖ ≤ _
      rw [hO.step.2.2.1]
      have h : Summable (fun x => ‖g.avg ((X.per 1).lift y) x‖) ∧
          (∑' x, ‖g.avg ((X.per 1).lift y) x‖) ≤ r₀ := by
        simpa [Bg.KernelBound] using hAvg.1 ((X.per 1).lift y)
      exact (LocFreeMoment.fold_column_bound _ _ _ y x h.1 h.2).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · refine ⟨1, le_rfl, ?_⟩
    intro r n D O c C κ P ε ε' hO _
    exact (hg hO.grid).elim

end SigmaModel.SpinOutput
