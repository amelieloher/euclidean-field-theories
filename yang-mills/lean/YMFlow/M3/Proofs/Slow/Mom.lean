module

public import YMFlow.M3.Proofs.Slow.Lat
public import YMFlow.Paper.Defs.AppBFun

/-!
# l.slow, helper: reproduction of the affine fields and the moments of a kernel

A kernel of the class `RB` which maps the affine fields to the affine fields has the moments of order zero and
one of B:467 ("the value and the first derivatives of a symbol at `k = 0` determine the action of the kernel on
affine fields"), and conversely.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {S S' : Type}

theorem lin_affineFun (p : S → Dir → ℝ) (c : Lie N) (d : Dir → Lie N) : Lib.Resolvent.Lin p (affineFun p c d) := by
  refine ⟨‖c‖ + ∑ k, ‖d k‖, by positivity, fun s => ?_⟩
  have hd : ‖∑ k, p s k • d k‖ ≤ ‖p s‖ * ∑ k, ‖d k‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (p s) k) (norm_nonneg _)
  have h0 : 0 ≤ ∑ k, ‖d k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖affineFun p c d s‖ ≤ ‖c‖ + ‖p s‖ * ∑ k, ‖d k‖ := (norm_add_le _ _).trans (add_le_add le_rfl hd)
    _ ≤ _ := by nlinarith [norm_nonneg (p s), norm_nonneg c]

/-- The action on a field `w(s') v` with a scalar weight of linear growth. -/
theorem app_scalar {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (w : S' → ℝ) {W : ℝ} (hw : ∀ s', |w s'| ≤ W * (1 + ‖p' s'‖)) (v : Lie N) (s : S) :
    Summable (fun s' => w s' • F s s') ∧ Lib.Resolvent.app F (fun s' => w s' • v) s = matAct (∑' s', w s' • F s s') v := by
  obtain ⟨B, -, hB⟩ := hF.le 1
  have hle : ∀ s', ‖w s' • F s s'‖ ≤ (max W 0 * (1 + ‖p s‖)) * (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ 1) := by
    intro s'
    rw [norm_smul, Real.norm_eq_abs, pow_one]
    calc |w s'| * ‖F s s'‖ ≤ (max W 0 * ((1 + ‖p s‖) * (1 + ‖p s - p' s'‖))) * ‖F s s'‖ := by
          refine mul_le_mul_of_nonneg_right ((hw s').trans ?_) (norm_nonneg _)
          exact mul_le_mul (le_max_left _ _) (Lib.Resolvent.one_add_norm_le _ _) (by positivity) (le_max_right _ _)
      _ = _ := by ring
  have hs : Summable (fun s' => w s' • F s s') :=
    Summable.of_norm_bounded ((hB s).1.mul_left _) hle
  refine ⟨hs, ?_⟩
  simp only [Lib.Resolvent.app]
  rw [matAct_tsum_left hs]
  exact tsum_congr fun s' => by rw [matAct_smul_right, Lib.SUChart.matAct_smul_left]

theorem abs_ind_le (ℓ : ℝ) (P : Prop) [Decidable P] : |ℓ * (if P then 1 else 0)| ≤ |ℓ| * (1 + 0) := by
  split_ifs <;> simp

/-- **Reproduction gives the moments** (B:467): zeroth and first moments in each direction. -/
theorem moments_of_rep {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (ℓ ℓ' : ℝ) (dir : S → Dir) (dir' : S' → Dir)
    (hrep : ∀ c d, Lib.Resolvent.app F (affineField p' (fun _ => ℓ') dir' c d) = affineField p (fun _ => ℓ) dir c d)
    (s : S) (j : Dir) :
    ∑' s', (ℓ' * (if dir' s' = j then 1 else 0)) • F s s' = (ℓ * (if dir s = j then 1 else 0)) • (1 : LieEnd N) ∧
    ∀ k, ∑' s', (ℓ' * (if dir' s' = j then 1 else 0) * (p' s' k - p s k)) • F s s' = 0 := by
  have hw0 : ∀ s', |ℓ' * (if dir' s' = j then 1 else 0)| ≤ |ℓ'| * (1 + ‖p' s'‖) := fun s' =>
    (abs_ind_le _ _).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (p' s')]) (abs_nonneg _))
  have hw1 : ∀ k s', |ℓ' * (if dir' s' = j then 1 else 0) * p' s' k| ≤ |ℓ'| * (1 + ‖p' s'‖) := fun k s' => by
    rw [abs_mul]
    refine (mul_le_mul (abs_ind_le _ _) (norm_le_pi_norm (p' s') k) (abs_nonneg _) (by positivity)).trans ?_
    nlinarith [abs_nonneg ℓ', norm_nonneg (p' s')]
  have e0 : ∀ v : Lie N, affineField p' (fun _ => ℓ') dir' (Pi.single j v) 0 =
      fun s' => (ℓ' * (if dir' s' = j then 1 else 0)) • v := fun v => by
    funext s'; by_cases h : dir' s' = j <;> simp [affineField, h]
  have e1 : ∀ (k : Dir) (v : Lie N), affineField p' (fun _ => ℓ') dir' 0
      (fun k' j' => if k' = k then (if j' = j then v else 0) else 0) =
      fun s' => (ℓ' * (if dir' s' = j then 1 else 0) * p' s' k) • v := fun k v => by
    funext s'
    by_cases h : dir' s' = j <;> simp [affineField, h, smul_ite, Finset.sum_ite_eq', smul_smul, mul_comm]
  have f0 : ∀ v : Lie N, affineField p (fun _ => ℓ) dir (Pi.single j v) 0 s =
      matAct ((ℓ * (if dir s = j then 1 else 0)) • (1 : LieEnd N)) v := fun v => by
    rw [Lib.SUChart.matAct_smul_left, Lib.SUChart.matAct_one]
    by_cases h : dir s = j <;> simp [affineField, h]
  have f1 : ∀ (k : Dir) (v : Lie N), affineField p (fun _ => ℓ) dir 0
      (fun k' j' => if k' = k then (if j' = j then v else 0) else 0) s =
      matAct ((ℓ * (if dir s = j then 1 else 0) * p s k) • (1 : LieEnd N)) v := fun k v => by
    rw [Lib.SUChart.matAct_smul_left, Lib.SUChart.matAct_one]
    by_cases h : dir s = j <;> simp [affineField, h, smul_ite, Finset.sum_ite_eq', smul_smul, mul_comm]
  have m0 : ∑' s', (ℓ' * (if dir' s' = j then 1 else 0)) • F s s' = (ℓ * (if dir s = j then 1 else 0)) • (1 : LieEnd N) := by
    refine YMFlow.Lib.SUChart.matAct_ext fun v => ?_
    rw [← (app_scalar hF _ hw0 v s).2, ← e0, hrep, f0]
  refine ⟨m0, fun k => ?_⟩
  have m1 : ∑' s', (ℓ' * (if dir' s' = j then 1 else 0) * p' s' k) • F s s' =
      (ℓ * (if dir s = j then 1 else 0) * p s k) • (1 : LieEnd N) := by
    refine YMFlow.Lib.SUChart.matAct_ext fun v => ?_
    rw [← (app_scalar hF _ (hw1 k) v s).2, ← e1, hrep, f1]
  have hs0 := (app_scalar hF _ hw0 0 s).1
  have hs1 := (app_scalar hF _ (hw1 k) 0 s).1
  have e : (fun s' => (ℓ' * (if dir' s' = j then 1 else 0) * (p' s' k - p s k)) • F s s') =
      fun s' => (ℓ' * (if dir' s' = j then 1 else 0) * p' s' k) • F s s' -
        p s k • ((ℓ' * (if dir' s' = j then 1 else 0)) • F s s') := by
    funext s'; rw [smul_smul, ← sub_smul]; ring_nf
  rw [e, hs1.tsum_sub (hs0.const_smul _), tsum_const_smul'' , m1, m0, smul_smul, ← sub_smul]
  ring_nf; simp

/-- **Reproduction of the affine functions gives the moments.** -/
theorem moments_of_repFun {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (hrep : ∀ c d, Lib.Resolvent.app F (affineFun p' c d) = affineFun p c d) (s : S) :
    ∑' s', F s s' = 1 ∧ ∀ k, ∑' s', (p' s' k - p s k) • F s s' = 0 := by
  have hw0 : ∀ s', |(1 : ℝ)| ≤ 1 * (1 + ‖p' s'‖) := fun s' => by simp [norm_nonneg]
  have hw1 : ∀ k s', |p' s' k| ≤ 1 * (1 + ‖p' s'‖) := fun k s' => by
    rw [one_mul]; exact (norm_le_pi_norm (p' s') k).trans (by linarith [norm_nonneg (p' s')])
  have m0 : ∑' s', (1 : ℝ) • F s s' = 1 := by
    refine YMFlow.Lib.SUChart.matAct_ext fun v => ?_
    rw [← (app_scalar hF _ hw0 v s).2, Lib.SUChart.matAct_one]
    have e : affineFun p' v 0 = fun _ => v := by funext s'; simp [affineFun]
    have := congrFun (hrep v 0) s
    rw [e] at this
    simpa [affineFun] using this
  simp only [one_smul] at m0
  refine ⟨m0, fun k => ?_⟩
  have m1 : ∑' s', p' s' k • F s s' = p s k • (1 : LieEnd N) := by
    refine YMFlow.Lib.SUChart.matAct_ext fun v => ?_
    rw [← (app_scalar hF _ (hw1 k) v s).2, Lib.SUChart.matAct_smul_left, Lib.SUChart.matAct_one]
    have e : affineFun p' 0 (Pi.single k v) = fun s' => p' s' k • v := by
      funext s'; simp [affineFun, Pi.single_apply]
    have := congrFun (hrep 0 (Pi.single k v)) s
    rw [e] at this
    simpa [affineFun, Pi.single_apply] using this
  have hs0 := (app_scalar hF _ hw0 0 s).1
  have hs1 := (app_scalar hF _ (hw1 k) 0 s).1
  simp only [one_smul] at hs0
  simp only [sub_smul]
  rw [hs1.tsum_sub (hs0.const_smul _), tsum_const_smul'', m1, m0, sub_self]

end YMFlow.M3.Proofs.Slow
