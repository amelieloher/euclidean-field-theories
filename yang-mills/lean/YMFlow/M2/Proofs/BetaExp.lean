module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.M2.Proofs.BetaExp.Beta

/-!
# l.betaexp (Lemma 12.4): the coefficients over many steps

(i) is `disc` (helper `Disc`) with `c = cst n A`, for a bound `A` of the numbers `a_{m,h}`, `1 ≤ h ≤ n`.
(ii) is `beta_bound` (helper `Beta`) for `u j = β_{m+j}`: the drift bound comes from (e.rough) (the field
`rough` of the flow), the bound per step from (e.betaflow) (t.energy at `q = n`, the same flow `Fd`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.BetaExp

open Finset

private theorem def_le {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) {k l : ℕ}
    (h : F.Def l) (hkl : k ≤ l) : F.Def k :=
  ⟨h.1.trans' hkl, fun k' hk' => h.2 k' (lt_of_lt_of_le hk' hkl)⟩

/-- The drift per step from (e.rough): `β_{k+1} ≥ β_k - M`. -/
private theorem drift {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) {k : ℕ}
    (h : F.Def (k + 1)) :
    F.βs k - (|kappa N * Real.log K.b| + |ε * kappa N * Real.log K.b|) ≤ F.βs (k + 1) := by
  have h1 := (abs_le.1 (F.rough k h)).1
  have h2 := le_abs_self (kappa N * Real.log K.b)
  have h3 := le_abs_self (ε * kappa N * Real.log K.b)
  linarith

/-- l.betaexp for one flow `Fd`, from a bound `A` of its numbers and (e.betaflow). -/
private theorem stmt_of_bound {N : ℕ} {ε : ℝ} {K : Construction N ε}
    (hE : _root_.YMFlow.M2.Energy.Stmt N ε K) {n : ℕ} (Fd : PertFlow K n) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m h, h ∈ Icc 1 n → |Fd.a m h| ≤ A) :
    ∃ c C : ℝ, 0 < c ∧
    (∀ m i : ℕ,
      (∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ∀ i' < i,
        1 + ∑ h ∈ Finset.Icc 1 n, (Fd.a (m + i') h : ℂ) * zflowC Fd.a m n i' z ^ h ≠ 0) ∧
      AnalyticOnNhd ℂ (zflowC Fd.a m n i) (Metric.closedBall 0 (c / (1 + (i : ℝ)))) ∧
      ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC Fd.a m n i z - z‖ ≤ ‖z‖ / 4) ∧
    ∀ (F : Flow K) (m i : ℕ), C ≤ F.βs m → (i : ℝ) ≤ Real.sqrt (F.βs m) → F.Def (m + i) →
      |(F.βs (m + i))⁻¹ - zflow Fd.a m n i (F.βs m)⁻¹| ≤
        C * (1 + (i : ℝ)) * F.βs m ^ (-((n : ℝ) + 2)) := by
  obtain ⟨C1, hC1⟩ := hE.2 n Fd
  refine ⟨cst n A, bigC n A (|kappa N * Real.log K.b| + |ε * kappa N * Real.log K.b|) C1,
    cst_pos hA0, fun m i => disc hA0 hA m i, fun F m i hC hi hD => ?_⟩
  have hdef : ∀ j < i, F.Def (m + j + 1) := fun j hj => def_le F hD (by omega)
  have hb := beta_bound hA0 hA (by positivity) (u := fun j => F.βs (m + j)) (m := m) rfl hC hi
    (fun j hj => drift F (hdef j hj))
    (fun j hj hpos => by
      have h := hC1 F (m + j) (hdef j hj)
      rwa [sum_rpow hpos, rpow_neg_nat hpos] at h)
  have h4 := four_le_bigC (n := n) hA0
    (|kappa N * Real.log K.b| + |ε * kappa N * Real.log K.b|) C1
  have hβ : 0 < F.βs m := by linarith
  have hr : F.βs m ^ (-((n : ℝ) + 2)) = (F.βs m ^ (n + 2))⁻¹ := by
    rw [show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring, rpow_neg_nat hβ]
  rw [hr]
  exact hb

/-- l.betaexp from a bound of the numbers of every flow (`YMFlow.Lib.Poly.a_bound`). -/
private theorem proof_of_bound {N : ℕ} {ε : ℝ} {K : Construction N ε}
    (hbound : ∀ (n : ℕ) (Fd : PertFlow K n), ∃ A : ℝ, ∀ m h, h ∈ Icc 1 n → |Fd.a m h| ≤ A)
    (hE : _root_.YMFlow.M2.Energy.Stmt N ε K) : _root_.YMFlow.M2.BetaExp.Stmt N ε K := by
  intro n hn Fd
  obtain ⟨A, hA⟩ := hbound n Fd
  exact stmt_of_bound hE Fd ((abs_nonneg _).trans (hA 0 1 (mem_Icc.2 ⟨le_rfl, hn⟩))) hA

/-- **Lemma l.betaexp** (Lemma 12.4). The bound of the numbers `a_{m,h}` is `YMFlow.Lib.Poly.a_bound`. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.M2.Energy.Stmt N ε K) →
    _root_.YMFlow.M2.BetaExp.Stmt N ε K :=
  fun _ _ _ _ hE => proof_of_bound (fun _ Fd => YMFlow.Lib.Poly.a_bound Fd) hE

end YMFlow.M2.Proofs.BetaExp
