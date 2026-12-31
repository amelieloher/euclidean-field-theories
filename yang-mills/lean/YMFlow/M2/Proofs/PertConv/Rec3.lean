module

public import YMFlow.M2.Proofs.PertConv.Rec2
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Torus.Torus01

/-!
# x.pertconv, helper: convergence of the solutions of `F_{m+1} = J_m^*F_m + F̃_m` (08:366-372)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem one_lt_b (K : Construction N ε) : 1 < (K.params.b : ℝ) := by
  have := K.three_le_b
  show (1 : ℝ) < (K.b : ℝ)
  exact_mod_cast (show 1 < K.b by omega)

theorem inv_one_sub_pos {c : ℝ} (hc : 0 < c) : 0 ≤ 1 / (1 - Real.exp (-c)) := by
  have := Real.exp_lt_one_iff.2 (show -c < 0 by linarith)
  exact div_nonneg zero_le_one (by linarith)

/-- The differences decay exponentially. -/
theorem stepB {K : Construction N ε} {a : ℝ} (hJ : ∀ m, Lib.Torus.RowB (Jseq K.params m) a ∧ Lib.Torus.ColB (Jseq K.params m) a)
    (hKinf : ∃ Kinf, IsKinf K.params Kinf) (hIV : M2.ScalingAll.PartIV N K.params)
    {l : ℕ} (hl : 0 < l) {P : Form N l → Prop} (hPsub : ∀ F G, P F → P G → P (F - G))
    (hPull : PullP K.params P) (F Ft : ℕ → Form N l) (hP : ∀ m, P (F m))
    (hrec : ∀ m, F (m + 1) = formPullK (Jseq K.params m) (F m) + Ft m) {ν0 ν1 B1 Ct ct : ℝ}
    (hν0 : 0 < ν0) (hν1 : 0 < ν1) (hB1 : 0 ≤ B1) (hF : ∀ m, (F m).wnorm ν1 ≤ ENNReal.ofReal B1)
    (hct : 0 < ct) (hFt : GoodF ν0 Ct ct Ft) :
    ∃ ν5 B5 c6 : ℝ, 0 < ν5 ∧ 0 ≤ B5 ∧ 0 < c6 ∧
      ∀ k, (F (k + 1) - F k).wnorm ν5 ≤ ENNReal.ofReal (B5 * Real.exp (-(c6 * k))) := by
  obtain ⟨Kinf, hKinf⟩ := hKinf
  obtain ⟨c4, ν4, C4, -, hν4, hC4, h4⟩ := hIV l hl ν1 hν1
  have h4' := fun m => (h4 Kinf hKinf m).2
  have hfinF : ∀ n, (F n).wnorm ν1 ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hF n)
  have habs : ∀ m n, M2.ScalingAll.AbsConv (Jseq K.params m) (F n) := fun m n =>
    absConv_of_colB hl (hJ m).2 (ne_top_of_le_ne_top (hfinF n) (Lib.OneStep.wnorm_mono_Actions _ hν1.le))
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → Form N l, ∀ k, R k =
      (F (k + 1 + 1) - F (k + 1)) - formPullK (Jseq K.params (1 + k)) (F (k + 1) - F k) :=
    ⟨_, fun k => rfl⟩
  have hR : ∀ k, R k = (formPullK (Jseq K.params (k + 1)) (F k) - formPullK (Jseq K.params k) (F k)) +
      (Ft (k + 1) - Ft k) := fun k => by rw [hRdef k]; exact rem_eq F Ft habs hrec k
  have hX := stepB_inputs (one_lt_b K) hC4.le hB1 hct h4' F Ft hF hFt R hR
  set c2 := min (Real.log K.params.b) ct
  have hc2 : 0 < c2 := lt_min (log_b_pos K) hct
  set B2 := 2 * B1 + (2 * C4 * B1 + Ct) * Real.exp c2
  have hB2 : 0 ≤ B2 := by
    have := hFt.1
    have : 0 ≤ 2 * C4 * B1 := by positivity
    have : 0 ≤ (2 * C4 * B1 + Ct) * Real.exp c2 := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  set ν2 := min (min ν4 ν0) ν1
  have hν2 : 0 < ν2 := lt_min (lt_min hν4 hν0) hν1
  obtain ⟨c5, ν5, C5, hc5, hν5, hC5, h5⟩ := hPull ν2 hν2
  have hDfin : ∀ k, ∃ ν, 0 < ν ∧ (F (k + 1) - F k).wnorm ν ≠ ⊤ := fun k =>
    ⟨ν1, hν1, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfinF _, hfinF _⟩) (Lib.OneStep.wnorm_sub_le _ _ _)⟩
  have hPX : ∀ i, P (shiftIn (F 1 - F 0) R i) := fun i => by
    cases i with
    | zero => exact hPsub _ _ (hP 1) (hP 0)
    | succ k =>
      show P (R k)
      rw [hRdef k]
      exact hPsub _ _ (hPsub _ _ (hP _) (hP _))
        (pullP_pres hPull (hPsub _ _ (hP _) (hP _)) (hDfin k) (Lib.Misc.jseq_mem _ _)).2
  have hpull : ∀ i j, (formPullK (Jmulti K.params (1 + i) j) (shiftIn (F 1 - F 0) R i)).wnorm ν5 ≤
      ENNReal.ofReal (C5 * Real.exp (-(c5 * j))) * (shiftIn (F 1 - F 0) R i).wnorm ν2 := fun i j =>
    (h5 j _ (Lib.Misc.jmulti_mem _ _ _) _ (hPX i) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hX i))).2.2
  have hrecD : ∀ m, F (m + 1 + 1) - F (m + 1) =
      formPullK (Jseq K.params (1 + m)) (F (m + 1) - F m) + shiftIn (F 1 - F 0) R (m + 1) := fun m => by
    show _ = _ + R m
    rw [hRdef m]
    abel
  have hD := solve_bound hl hJ 1 (shiftIn (F 1 - F 0) R) (fun k => F (k + 1) - F k) hν2.le hν5.le hc5
    hC5.le hB2 hc2.le hX hpull rfl hrecD
  refine ⟨ν5, C5 * B2 * (1 / (1 - Real.exp (-(c5 / 2)))), min (c5 / 2) c2, hν5, ?_,
    lt_min (by linarith) hc2, hD⟩
  have := inv_one_sub_pos (show 0 < c5 / 2 by linarith)
  positivity

/-- **Convergence of the recursion.** -/
theorem conv_of_rec {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hIV : M2.ScalingAll.PartIV N K.params) {l : ℕ} (hl : 0 < l) {P : Form N l → Prop}
    (hPsub : ∀ F G, P F → P G → P (F - G)) (hPull : PullP K.params P) (F Ft : ℕ → Form N l)
    (hP : ∀ m, P (F m)) (hfin : ∀ m, ∃ ν, 0 < ν ∧ (F m).wnorm ν ≠ ⊤)
    (hrec : ∀ m, F (m + 1) = formPullK (Jseq K.params m) (F m) + Ft m) {ν0 : ℝ} (hν0 : 0 < ν0)
    (hF0 : (F 0).wnorm ν0 ≠ ⊤) (hFt : ConvF ν0 Ft) : ∃ ν, 0 < ν ∧ ConvF ν F := by
  obtain ⟨a, hJ⟩ := jseq_rowcol hKm hFl
  obtain ⟨Ct, ct, hct, hFt⟩ := hFt
  have hPt : ∀ m, P (Ft m) := fun m => by
    have e : Ft m = F (m + 1) - formPullK (Jseq K.params m) (F m) := by rw [hrec m]; abel
    rw [e]
    exact hPsub _ _ (hP (m + 1)) (pullP_pres hPull (hP m) (hfin m) (Lib.Misc.jseq_mem _ m)).2
  obtain ⟨ν1, B1, hν1, hB1, hF⟩ := stepA hJ hl hPull F Ft (hP 0) hPt hrec hν0 hF0 hFt
  have hKinf : ∃ Kinf, IsKinf K.params Kinf := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hK, -⟩ := hKm
    exact hK
  obtain ⟨ν5, B5, c6, hν5, hB5, hc6, hD⟩ :=
    stepB hJ hKinf hIV hl hPsub hPull F Ft hP hrec hν0 hν1 hB1 hF hct hFt
  have hS := inv_one_sub_pos hc6
  refine ⟨min ν1 ν5, lt_min hν1 hν5, max B1 (B5 * (1 / (1 - Real.exp (-c6)))), c6, hc6,
    le_max_of_le_left hB1, fun m => ?_, fun m n hmn => ?_⟩
  · exact (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans ((hF m).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · refine (Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _)).trans ((telescope_le hB5 hc6 F hD m n hmn).trans
      (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end YMFlow.M2.Proofs.PertConv
