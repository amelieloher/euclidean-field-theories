module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! The nonnegative maximum and the scalar recurrence at L4285–L4288. -/

public section

open scoped NNReal

namespace SigmaModel.LiftLag

/-- The finite upper envelope used in the target statement. -/
@[expose] noncomputable def peak (G : ℕ → ℝ) (k i : ℕ) : ℝ :=
  ((Finset.Icc i k).sup (fun j => (G j).toNNReal) : ℝ≥0)

theorem peak_nonneg (G : ℕ → ℝ) (k i : ℕ) : 0 ≤ peak G k i := NNReal.coe_nonneg _

theorem le_peak {G : ℕ → ℝ} {k i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    G j ≤ peak G k i := by
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j => (G j).toNNReal) (Finset.mem_Icc.mpr ⟨hi,hj⟩)))

theorem peak_sq_bound {G W : ℕ → ℝ} {k : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hW : ∀ j < k, 0 ≤ W j)
    (h : ∀ i ≤ k, G i ^ 2 ≤ A + ∑ j ∈ Finset.Ico i k, W j) :
    ∀ i ≤ k, peak G k i ^ 2 ≤ A + ∑ j ∈ Finset.Ico i k, W j := by
  intro i hi
  have hB : 0 ≤ A + ∑ j ∈ Finset.Ico i k, W j :=
    add_nonneg hA (Finset.sum_nonneg fun j hj => hW j (Finset.mem_Ico.mp hj).2)
  have hpeak : peak G k i ≤ Real.sqrt (A + ∑ j ∈ Finset.Ico i k, W j) := by
    unfold peak
    have hb : (Finset.Icc i k).sup (fun j => (G j).toNNReal) ≤
        (Real.sqrt (A + ∑ j ∈ Finset.Ico i k, W j)).toNNReal := by
      apply Finset.sup_le
      intro j hj
      obtain ⟨hij,hjk⟩ := Finset.mem_Icc.mp hj
      apply Real.toNNReal_le_toNNReal
      apply (Real.le_sqrt_of_sq_le ?_)
      refine (h j hjk).trans (add_le_add_right ?_ A)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨hjl, hlk⟩ := Finset.mem_Ico.mp hl
        exact Finset.mem_Ico.mpr ⟨hij.trans hjl, hlk⟩
      · intro l hl _
        exact hW l (Finset.mem_Ico.mp hl).2
    exact (NNReal.coe_le_coe.mpr hb).trans_eq
      (Real.coe_toNNReal _ (Real.sqrt_nonneg _))
  exact (pow_le_pow_left₀ (peak_nonneg G k i) hpeak 2).trans_eq (Real.sq_sqrt hB)

/-- A short correction sum is controlled by the maximum of the subsequent gradients. -/
theorem short_sum_bound {G δ b : ℕ → ℝ} {K : ℝ} {k i l : ℕ}
    (hi : i < l) (hl : l ≤ k)
    (hbi : 0 < b i) (hlog : 1 ≤ Real.log (b i))
    (hclose : ∀ j, i ≤ j → j ≤ l → b i/2 ≤ b j ∧ b j ≤ 2*b i)
    (hδ : ∀ j < k, 0 ≤ δ j ∧
      δ j ≤ K * spinNoise (b j) * Real.log (b j) * G (j+1))
    (hG : ∀ j ≤ k, 0 ≤ G j) :
    ∑ j ∈ Finset.range (l-(i+1)), δ (i+1+j)^2 ≤
      8*K^2 * ((l-i : ℕ) : ℝ) * (b i)⁻¹ * Real.log (b i)^2 * peak G k (i+1)^2 := by
  let P := peak G k (i+1)
  have hP := peak_nonneg G k (i+1)
  have hγ : ∀ j, i ≤ j → j < l → spinNoise (b j)^2 ≤ 2*(b i)⁻¹ := by
    intro j hij hj
    have hb := hclose j hij hj.le
    have hb' : 0 < b j := by linarith
    rw [SpinPredictionBounds.noise_sq hb']
    calc
      _ ≤ (b i / 2)⁻¹ := (inv_le_inv₀ hb' (by positivity)).2 hb.1
      _ = _ := by rw [inv_div, div_eq_mul_inv]
  have hσ : ∀ j, i ≤ j → j < l → Real.log (b j) ≤ 2*Real.log (b i) := by
    intro j hij hj
    have hb := hclose j hij hj.le
    have hb' : 0 < b j := by linarith
    have h := Real.log_le_log hb' hb.2
    rw [Real.log_mul (by norm_num) hbi.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hpt (j : ℕ) (hj : i+1 ≤ j) (hj' : j < l) :
      δ j ^ 2 ≤ 8*K^2*(b i)⁻¹*Real.log (b i)^2*P^2 := by
    have hb := hclose j (by omega) hj'.le
    have hb' : 0 < b j := by linarith
    have hlogj := Real.log_nonneg (show 1 ≤ b j from by
      have h := (Real.le_log_iff_exp_le hbi).1 hlog
      linarith [Real.add_one_le_exp 1])
    have hd := hδ j (by omega)
    have hg := le_peak (G := G) (k := k) (i := i+1) (j := j+1) (by omega) (by omega)
    calc
      _ ≤ (K * spinNoise (b j) * Real.log (b j) * G (j+1))^2 :=
        pow_le_pow_left₀ hd.1 hd.2 2
      _ = K^2 * spinNoise (b j)^2 * Real.log (b j)^2 * G (j+1)^2 := by ring
      _ ≤ K^2 * (2*(b i)⁻¹) * (2*Real.log (b i))^2 * P^2 := by
        gcongr
        · exact hγ j (by omega) hj'
        · exact hσ j (by omega) hj'
        · exact hG _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j ∈ Finset.range (l-(i+1)), 8*K^2*(b i)⁻¹*Real.log (b i)^2*P^2 :=
      Finset.sum_le_sum fun j hj => hpt (i+1+j) (by omega)
        (by have := Finset.mem_range.mp hj; omega)
    _ = ((l-(i+1) : ℕ) : ℝ) * (8*K^2*(b i)⁻¹*Real.log (b i)^2*P^2) := by simp
    _ ≤ ((l-i : ℕ) : ℝ) * (8*K^2*(b i)⁻¹*Real.log (b i)^2*P^2) := by
      gcongr
      omega
    _ = _ := by ring

end SigmaModel.LiftLag
