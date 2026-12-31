module

public import YMFlow.M1.Proofs.Pointwise.Assemble
public import YMFlow.Lib.SUChart.SUChart01

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}

theorem core (hL : LogOK N c₁ L) (hN : N ≠ 0)
    (hHaar : Facts.Haar.InvStmt N ∧ Facts.Haar.PosStmt N ∧ Facts.Haar.ChartStmt N)
    (hMixed : Mixed.Stmt N) (hWeak : Weak.Stmt N ε K) (hJoint : Joint.Stmt N ε K)
    (hRows : Rows.Stmt N ε K) : _root_.YMFlow.Pointwise.Stmt N ε K := by
  have hMx : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ k → Mixed.Bound N k C) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨C, hC, hb, -⟩ := hMixed k hk
      exact ⟨C, hC.le, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose Cm hCm0 hCm using hMx
  obtain ⟨Bm, hBm1, hBm⟩ := exists_Bm N 6
  obtain ⟨CR, hCR0, hRowF⟩ := rowData_flow hRows
  set κb := kappa N * Real.log K.b with hκb
  set Cw : ℝ := 1 + |2 * κb| / 3 with hCw
  set Cmax : ℝ := ∑ k ∈ Finset.range 7, Cm k with hCmax
  set DLmax : ℝ := ∑ k ∈ Finset.range 7, Dlog k Bm with hDLmax
  have hCw1 : 1 ≤ Cw := by have := abs_nonneg (2 * κb); rw [hCw]; linarith
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun k _ => hCm0 k
  have hDL0 : 0 ≤ DLmax := Finset.sum_nonneg fun k _ => Dlog_nonneg k (by linarith)
  have hCmk : ∀ k, k ≤ 6 → Cm k ≤ Cmax := fun k hk =>
    Finset.single_le_sum (f := Cm) (fun k _ => hCm0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hDLk : ∀ k, k ≤ 6 → Dlog k Bm ≤ DLmax := fun k hk => Dlog_le_sum hk Bm (by linarith)
  set C5 : ℝ := CR + Cw * Bm with hC5
  set C6 : ℝ := Cmax * (DLmax * Cw ^ 6 + (6 * CR + DLmax * Cw ^ 6)) with hC6
  have hC50 : 0 ≤ C5 := by
    have : 0 ≤ Cw * Bm := by positivity
    rw [hC5]; linarith
  have hC60 : 0 ≤ C6 := by rw [hC6]; positivity
  refine ⟨Cw + |K.C| + C5 + C6, fun F m hm hm1 => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h3 : 3 ≤ F.βs (m' + 1) := (F.adm (m' + 1) hm).three_le
  have hweak := hWeak F m' hm
  have hw2 : F.βs m' ≤ F.βs (m' + 1) + 2 * κb := hweak.2
  have hγα : F.βs m' ≤ Cw * F.βs (m' + 1) := weak_part h3 hweak.1 hw2
  have hα0 : 0 < F.βs (m' + 1) := by linarith
  have hγ3 : 3 ≤ F.βs m' := by linarith [hweak.1]
  obtain ⟨d, hT, hdB⟩ := hRowF F (m' + 1) hm hm1 hα0
  have hr := energyRep_flow hHaar hJoint F m' hm
  have hΥ : ∀ U, F.Upsilon (m' + 1) hm U =
      (F.S (m' + 1) hm U - F.S (m' + 1) hm 1) - F.energyAt (m' + 1) hm U +
        F.energyAt (m' + 1) hm 1 := fun U => by unfold Flow.Upsilon; ring
  have hCle : Cw ≤ Cw + |K.C| + C5 + C6 := by
    have := abs_nonneg K.C; linarith
  unfold _root_.YMFlow.Pointwise.Body
  refine ⟨⟨?_, ?_, ?_⟩, ups_isCk d hL hN hT hr hΥ, hr.isCk, fun U => ?_, fun U A => ?_,
    fun k hk1 hk6 es As hAs U => ?_⟩
  · simpa only [Nat.add_sub_cancel] using hweak.1
  · simp only [Nat.add_sub_cancel]
    rw [mul_assoc]; exact hweak.2
  · simp only [Nat.add_sub_cancel]
    exact hγα.trans (mul_le_mul_of_nonneg_right hCle hα0.le)
  · refine (upsilon_le F (m' + 1) hm U).trans ?_
    have hN0 : 0 ≤ F.βs (m' + 1) ^ 2 * (plaqCount (F.tau (m' + 1) hm) U : ℝ) := by positivity
    have : K.C ≤ Cw + |K.C| + C5 + C6 := by
      have := le_abs_self K.C; linarith
    nlinarith
  · exact generic_curve d hL hN hT hr hΥ hBm1 (fun V => hBm V 2 (by norm_num)) (by linarith)
      (by linarith) hγα hdB (by have := abs_nonneg K.C; linarith) U A
  · exact generic_mixed d hL hN hT hr hΥ hCm0 hCm hCmk hDLk hCR0 hCw1 hBm1 hBm (by linarith)
      (by linarith) hγα hdB (by have := abs_nonneg K.C; linarith) hk1 hk6 es As hAs U

end YMFlow.M1.Pointwise
