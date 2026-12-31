module

public import YMFlow.M2.Proofs.FlowSeries.Maxwell
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10

/-!
# Maxwell coefficient zero passes to limits: the moments (l.flowseries, helper)

See `Maxwell.lean`: the decomposition of a symbol entry into its moments and a cubic remainder, the vanishing
of the moments for a kernel with Maxwell coefficient `0`, their continuity, and the limit theorem
`hasMaxwell_zero_of_limit`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology Complex

variable (K : Kern) (i i' : Dir)

theorem summable_row_pow (hS : Summable fun z => wz z * |row K i i' z|) (k : Dir → ℝ) {j : ℕ}
    (hj : j ≤ 3) : Summable fun z => (row K i i' z : ℂ) * (Lib.Misc.lin k z : ℂ) ^ j := by
  refine Summable.of_norm_bounded (hS.mul_left ((1 + 4 * kEuc k) ^ 3)) fun z => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have := abs_xz_pow_le k z hj
  calc |row K i i' z| * |Lib.Misc.lin k z| ^ j ≤ |row K i i' z| * ((1 + 4 * kEuc k) ^ 3 * wz z) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = (1 + 4 * kEuc k) ^ 3 * (wz z * |row K i i' z|) := by ring

theorem summable_row_exp (hS : Summable fun z => wz z * |row K i i' z|) (k : Dir → ℝ) :
    Summable fun z => (row K i i' z : ℂ) * exp (I * (Lib.Misc.lin k z : ℂ)) := by
  refine Summable.of_norm_bounded hS fun z => ?_
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_wz z)

theorem symbol_entry (k : Dir → ℝ) :
    K.symbolK k i i' = ∑' z, (row K i i' z : ℂ) * exp (I * (Lib.Misc.lin k z : ℂ)) := by
  unfold Kern.symbolK row Lib.Misc.lin
  rw [Matrix.of_apply]
  refine tsum_congr fun z => ?_
  push_cast
  rfl

/-- The entry minus its second order Taylor polynomial in the moments. -/
theorem symbol_sub_moments (hS : Summable fun z => wz z * |row K i i' z|) (k : Dir → ℝ) :
    K.symbolK k i i' - (mom K i i' k 0 + I * mom K i i' k 1 - mom K i i' k 2 / 2) =
      ∑' z, (row K i i' z : ℂ) * (exp (I * (Lib.Misc.lin k z : ℂ)) - (1 + I * (Lib.Misc.lin k z : ℂ) - (Lib.Misc.lin k z : ℂ) ^ 2 / 2)) := by
  have hE := (summable_row_exp K i i' hS k).hasSum
  have h0 := (summable_row_pow K i i' hS k (j := 0) (by norm_num)).hasSum
  have h1 := (summable_row_pow K i i' hS k (j := 1) (by norm_num)).hasSum
  have h2 := (summable_row_pow K i i' hS k (j := 2) (by norm_num)).hasSum
  have h := hE.sub ((h0.add (h1.mul_left I)).sub (h2.div_const 2))
  rw [symbol_entry]
  unfold mom
  rw [← h.tsum_eq]
  refine tsum_congr fun z => ?_
  ring

theorem remainder_bound (hS : Summable fun z => wz z * |row K i i' z|) (k : Dir → ℝ) :
    ‖K.symbolK k i i' - (mom K i i' k 0 + I * mom K i i' k 1 - mom K i i' k 2 / 2)‖ ≤
      256 * kEuc k ^ 3 * ∑' z, wz z * |row K i i' z| := by
  rw [symbol_sub_moments K i i' hS k]
  refine tsum_of_norm_bounded (hS.hasSum.mul_left (256 * kEuc k ^ 3)) fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := exp_taylor_bound (Lib.Misc.lin k z)
  have h2 := abs_xz_cube_le k z
  have hr := abs_nonneg (row K i i' z)
  calc |row K i i' z| * ‖exp (I * (Lib.Misc.lin k z : ℂ)) - (1 + I * (Lib.Misc.lin k z : ℂ) - (Lib.Misc.lin k z : ℂ) ^ 2 / 2)‖
      ≤ |row K i i' z| * (4 * (64 * kEuc k ^ 3 * wz z)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hr
    _ = 256 * kEuc k ^ 3 * (wz z * |row K i i' z|) := by ring

/-! ## Scaling -/

theorem xz_smul (t : ℝ) (k : Dir → ℝ) (z : Pt ℤ) : Lib.Misc.lin (t • k) z = t * Lib.Misc.lin k z := by
  unfold Lib.Misc.lin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem mom_smul (t : ℝ) (k : Dir → ℝ) (j : ℕ) : mom K i i' (t • k) j = (t : ℂ) ^ j * mom K i i' k j := by
  unfold mom
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [xz_smul]
  push_cast
  ring

theorem entry_le_mnorm (M : Matrix Dir Dir ℂ) : ‖M i i'‖ ≤ mnorm M := by
  unfold mnorm
  exact (norm_le_pi_norm (fun j => M i j) i').trans (norm_le_pi_norm (fun i j => M i j) i)

/-- Maxwell coefficient `0` kills the moments of order `0, 1, 2`. -/
theorem moments_zero (hS : Summable fun z => wz z * |row K i i' z|) (hM : K.HasMaxwell 0)
    (k : Dir → ℝ) : mom K i i' k 0 = 0 ∧ mom K i i' k 1 = 0 ∧ mom K i i' k 2 = 0 := by
  obtain ⟨C, hC⟩ := hM.2
  set S := ∑' z, wz z * |row K i i' z|
  have hray : ∀ t : ℝ, ‖mom K i i' k 0 + (t : ℂ) * (I * mom K i i' k 1) + (t : ℂ) ^ 2 * (-(mom K i i' k 2) / 2)‖
      ≤ ((|C| + 256 * S) * kEuc k ^ 3) * |t| ^ 3 := by
    intro t
    have h1 := remainder_bound K i i' hS (t • k)
    have h2 : ‖K.symbolK (t • k) i i'‖ ≤ C * kEuc (t • k) ^ 3 := by
      have := hC (t • k)
      rw [Complex.ofReal_zero, zero_smul, sub_zero] at this
      exact (entry_le_mnorm i i' _).trans this
    rw [mom_smul, mom_smul, mom_smul, Lib.Misc.kEuc_smul] at h1
    rw [Lib.Misc.kEuc_smul] at h2
    have e : mom K i i' k 0 + (t : ℂ) * (I * mom K i i' k 1) + (t : ℂ) ^ 2 * (-(mom K i i' k 2) / 2) =
        K.symbolK (t • k) i i' - (K.symbolK (t • k) i i' - ((t : ℂ) ^ 0 * mom K i i' k 0 +
          I * ((t : ℂ) ^ 1 * mom K i i' k 1) - (t : ℂ) ^ 2 * mom K i i' k 2 / 2)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have hS0 : 0 ≤ S := tsum_nonneg fun z => mul_nonneg (wz_nonneg z) (abs_nonneg _)
    have hk := Lib.Misc.kEuc_nonneg k
    have hC' : C * (|t| * kEuc k) ^ 3 ≤ |C| * (|t| * kEuc k) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    calc ‖K.symbolK (t • k) i i'‖ + _ ≤ C * (|t| * kEuc k) ^ 3 + 256 * (|t| * kEuc k) ^ 3 * S :=
          add_le_add h2 h1
      _ ≤ |C| * (|t| * kEuc k) ^ 3 + 256 * (|t| * kEuc k) ^ 3 * S := by linarith
      _ = ((|C| + 256 * S) * kEuc k ^ 3) * |t| ^ 3 := by ring
  obtain ⟨hA, hB, hD⟩ := ray_zero hray
  refine ⟨hA, ?_, ?_⟩
  · rcases mul_eq_zero.1 hB with h | h
    · exact absurd h I_ne_zero
    · exact h
  · have : -(mom K i i' k 2) = 0 := by
      rcases div_eq_zero_iff.1 hD with h | h
      · exact h
      · norm_num at h
    exact neg_eq_zero.1 this

/-! ## The limit -/

theorem summable_diff {a b : Pt ℤ → ℝ} (ha : Summable fun z => wz z * |a z|)
    (hb : Summable fun z => wz z * |b z|) : Summable fun z => wz z * |a z - b z| := by
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (wz_nonneg z) (abs_nonneg _)) (fun z => ?_)
    (ha.add hb)
  have := abs_sub (a z) (b z)
  have hw := wz_nonneg z
  nlinarith

theorem mom_tendsto (k : ℕ → Kern) (kinf : Kern) (hS : Summable fun z => wz z * |row kinf i i' z|)
    (hSm : ∀ m, Summable fun z => wz z * |row (k m) i i' z|)
    (hT : Tendsto (fun m => ∑' z, wz z * |row (k m) i i' z - row kinf i i' z|) atTop (𝓝 0))
    (kk : Dir → ℝ) {j : ℕ} (hj : j ≤ 3) :
    Tendsto (fun m => mom (k m) i i' kk j) atTop (𝓝 (mom kinf i i' kk j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C := (1 + 4 * kEuc kk) ^ 3
  have hC : 0 ≤ C := by have := Lib.Misc.kEuc_nonneg kk; positivity
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) (by simpa using hT.const_mul C)
  have e : mom (k m) i i' kk j - mom kinf i i' kk j =
      ∑' z, ((row (k m) i i' z - row kinf i i' z : ℝ) : ℂ) * (Lib.Misc.lin kk z : ℂ) ^ j := by
    unfold mom
    rw [← (summable_row_pow (k m) i i' (hSm m) kk hj).tsum_sub (summable_row_pow kinf i i' hS kk hj)]
    refine tsum_congr fun z => ?_
    push_cast
    ring
  rw [e]
  have hsum := summable_diff (hSm m) hS
  refine (tsum_of_norm_bounded (hsum.hasSum.mul_left C) fun z => ?_).trans le_rfl
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have := abs_xz_pow_le kk z hj
  calc |row (k m) i i' z - row kinf i i' z| * |Lib.Misc.lin kk z| ^ j
      ≤ |row (k m) i i' z - row kinf i i' z| * (C * wz z) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = C * (wz z * |row (k m) i i' z - row kinf i i' z|) := by ring

/-- **A limit of kernels with Maxwell coefficient `0`** (in the weighted row norm) has Maxwell coefficient `0`. -/
theorem hasMaxwell_zero_of_limit (k : ℕ → Kern) (kinf : Kern)
    (hS : ∀ i i', Summable fun z => wz z * |row kinf i i' z|)
    (hSm : ∀ m i i', Summable fun z => wz z * |row (k m) i i' z|)
    (hT : ∀ i i', Tendsto (fun m => ∑' z, wz z * |row (k m) i i' z - row kinf i i' z|) atTop (𝓝 0))
    (hM : ∀ m, (k m).HasMaxwell 0) : kinf.HasMaxwell 0 := by
  refine ⟨fun i i' => ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) (hS i i')
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_wz z)
  set S := ∑ i, ∑ i', ∑' z, wz z * |row kinf i i' z|
  have hSi : ∀ i i', ∑' z, wz z * |row kinf i i' z| ≤ S := by
    intro i i'
    have hnn : ∀ a b, 0 ≤ ∑' z, wz z * |row kinf a b z| :=
      fun a b => tsum_nonneg fun z => mul_nonneg (wz_nonneg z) (abs_nonneg _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, ∑' z, wz z * |row kinf a b z|)
      (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun b => ∑' z, wz z * |row kinf i b z|) (fun b _ => hnn i b)
      (Finset.mem_univ i')
  refine ⟨256 * S, fun kk => ?_⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero]
  have hk := Lib.Misc.kEuc_nonneg kk
  have hS0 : 0 ≤ S := (tsum_nonneg fun z => mul_nonneg (wz_nonneg z) (abs_nonneg _)).trans (hSi 0 0)
  unfold mnorm
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i' => ?_
  have hz : ∀ j, j ≤ 2 → mom kinf i i' kk j = 0 := by
    intro j hj
    refine tendsto_nhds_unique (mom_tendsto i i' k kinf (hS i i') (fun m => hSm m i i') (hT i i') kk
      (by omega)) ?_
    have : ∀ m, mom (k m) i i' kk j = 0 := fun m => by
      obtain ⟨h0, h1, h2⟩ := moments_zero (k m) i i' (hSm m i i') (hM m) kk
      interval_cases j <;> assumption
    simp only [this]
    exact tendsto_const_nhds
  have h := remainder_bound kinf i i' (hS i i') kk
  rw [hz 0 (by norm_num), hz 1 (by norm_num), hz 2 (by norm_num)] at h
  simp only [mul_zero, add_zero, zero_div, sub_zero] at h
  refine h.trans ?_
  have := hSi i i'
  calc 256 * kEuc kk ^ 3 * ∑' z, wz z * |row kinf i i' z| ≤ 256 * kEuc kk ^ 3 * S :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 256 * S * kEuc kk ^ 3 := by ring

end YMFlow.M2.Proofs.FlowSeries
