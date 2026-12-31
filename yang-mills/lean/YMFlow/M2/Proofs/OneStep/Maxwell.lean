module

public import YMFlow.M1.Defs.Nodes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.OneStep.OneStep05

/-!
# p.onestep, the Maxwell coefficient is bounded by a second moment

Step 2 of the proof of p.onestep bounds `λ_m = π(D²G(0))` by the size of `D²G(0)` (09:484-487). Instead of
Lemma l.quadratic (which needs the invariances of `D²G(0)`), we use that a Maxwell coefficient is read from
the symbol near `k = 0`: at `k = t e_j` the diagonal entry `(i,i)`, `i ≠ j`, of `K̂₀` is `|e^{it} - 1|² =
2 - 2cos t`, so `Σ_z K((0,i),(z,i)) cos(t z_j) = π(2 - 2 cos t) + O(t³)`. At `t = 0` the row sum vanishes, and
`|cos x - 1| ≤ x²/2` gives `|π| ≤ ½ Σ_z |K((0,i),(z,i))| z_j²`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow

/-- The momentum `t e_j`. -/
private theorem kEuc_single (j : Dir) (t : ℝ) : kEuc (Pi.single j t : Dir → ℝ) = |t| := by
  unfold kEuc
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp [Real.sqrt_sq_eq_abs]

/-- The diagonal entry `(i,i)`, `i ≠ j`, of `K̂₀(t e_j)` is `2 - 2 cos t`. -/
private theorem symbolK0_single {i j : Dir} (hij : i ≠ j) (t : ℝ) :
    symbolK0 (Pi.single j t) i i = ((2 - 2 * Real.cos t : ℝ) : ℂ) := by
  have hv : ∀ b, b ≠ j → hvec (Pi.single j t) b = 0 := by
    intro b hb
    simp [hvec, hb]
  have hs : hsq (Pi.single j t) = 2 - 2 * Real.cos t := by
    unfold hsq
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [hv b hb]; simp) (by simp)]
    have : hvec (Pi.single j t) j = Complex.exp (Complex.I * (t : ℂ)) - 1 := by simp [hvec]
    rw [this, YMFlow.Lib.OneStep.normSq_h]
  simp [symbolK0, hs, hv i hij, Matrix.vecMulVec_apply]

/-- The diagonal entry of the symbol at `t e_j`: its real part is `Σ_z K((0,i),(z,i)) cos(t z_j)`. -/
private theorem re_symbolK_single (Kk : Kern) (i j : Dir) (t : ℝ)
    (hrow : Summable fun z : Pt ℤ => |Kk (0, i) (z, i)|) :
    (Kk.symbolK (Pi.single j t) i i).re = ∑' z : Pt ℤ, Kk (0, i) (z, i) * Real.cos (t * z j) := by
  unfold Kern.symbolK
  rw [Matrix.of_apply]
  have hsum : ∀ z : Pt ℤ, (∑ a, ((Pi.single j t : Dir → ℝ) a : ℂ) * ((z a : ℤ) : ℂ)) = ((t * z j : ℝ) : ℂ) := by
    intro z
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp_rw [hsum]
  have hs : Summable fun z : Pt ℤ =>
      (Kk (0, i) (z, i) : ℂ) * Complex.exp (Complex.I * ((t * z j : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded hrow fun z => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  rw [Complex.re_tsum hs]
  congr 1
  funext z
  rw [mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **A Maxwell coefficient is at most half the second moment of a diagonal row** of the kernel. -/
theorem abs_le_of_hasMaxwell {Kk : Kern} {π : ℝ} (hM : Kk.HasMaxwell π) {i j : Dir} (hij : i ≠ j)
    (hs : Summable fun z : Pt ℤ => |Kk (0, i) (z, i)| * (z j : ℝ) ^ 2) :
    |π| ≤ (∑' z : Pt ℤ, |Kk (0, i) (z, i)| * (z j : ℝ) ^ 2) / 2 := by
  obtain ⟨hrows, C, hC⟩ := hM
  set M := ∑' z : Pt ℤ, |Kk (0, i) (z, i)| * (z j : ℝ) ^ 2
  set a : Pt ℤ → ℝ := fun z => Kk (0, i) (z, i)
  have hrow := hrows i i
  -- the basic estimate at `k = t e_j`
  have hb : ∀ t : ℝ, |(∑' z, a z * Real.cos (t * z j)) - π * (2 - 2 * Real.cos t)| ≤ C * |t| ^ 3 := by
    intro t
    have h1 := hC (Pi.single j t)
    rw [kEuc_single] at h1
    have h2 : ‖(Kk.symbolK (Pi.single j t) - (π : ℂ) • symbolK0 (Pi.single j t)) i i‖ ≤
        mnorm (Kk.symbolK (Pi.single j t) - (π : ℂ) • symbolK0 (Pi.single j t)) := by
      unfold mnorm
      refine (norm_le_pi_norm (fun j' => (Kk.symbolK (Pi.single j t) -
        (π : ℂ) • symbolK0 (Pi.single j t)) i j') i).trans ?_
      exact norm_le_pi_norm (fun i' j' => (Kk.symbolK (Pi.single j t) -
        (π : ℂ) • symbolK0 (Pi.single j t)) i' j') i
    have h3 := (Complex.abs_re_le_norm _).trans (h2.trans h1)
    rw [Matrix.sub_apply, Matrix.smul_apply, symbolK0_single hij, Complex.sub_re,
      re_symbolK_single Kk i j t hrow, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at h3
    exact h3
  have hsc : ∀ t : ℝ, Summable fun z => a z * Real.cos (t * z j) :=
    fun t => Summable.of_norm_bounded hrow fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  -- the row sum vanishes
  have h0 : ∑' z, a z = 0 := by
    have := hb 0
    simp only [zero_mul, Real.cos_zero, mul_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_self, sub_zero] at this
    exact abs_nonpos_iff.1 this
  have hrowsum : Summable a := Summable.of_norm hrow
  -- `|Σ a cos(t z_j)| ≤ t² M / 2`
  have hcos : ∀ t : ℝ, |∑' z, a z * Real.cos (t * z j)| ≤ t ^ 2 * M / 2 := by
    intro t
    have he : ∑' z, a z * Real.cos (t * z j) = ∑' z, a z * (Real.cos (t * z j) - 1) := by
      simp_rw [mul_sub, mul_one]
      rw [Summable.tsum_sub (hsc t) hrowsum, h0, sub_zero]
    rw [he]
    have hbd : ∀ z, |a z * (Real.cos (t * z j) - 1)| ≤ t ^ 2 / 2 * (|a z| * (z j : ℝ) ^ 2) := by
      intro z
      rw [abs_mul]
      have hc1 := Real.one_sub_sq_div_two_le_cos (x := t * z j)
      have hc2 := Real.cos_le_one (t * z j)
      have : |Real.cos (t * z j) - 1| ≤ (t * z j) ^ 2 / 2 := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      calc |a z| * |Real.cos (t * z j) - 1| ≤ |a z| * ((t * z j) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = t ^ 2 / 2 * (|a z| * (z j : ℝ) ^ 2) := by ring
    have hsb : Summable fun z => t ^ 2 / 2 * (|a z| * (z j : ℝ) ^ 2) := hs.mul_left _
    have habs : Summable fun z => |a z * (Real.cos (t * z j) - 1)| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd hsb
    calc |∑' z, a z * (Real.cos (t * z j) - 1)|
        ≤ ∑' z, |a z * (Real.cos (t * z j) - 1)| := by
          have := norm_tsum_le_tsum_norm (f := fun z => a z * (Real.cos (t * z j) - 1))
            (by simpa only [Real.norm_eq_abs] using habs)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' z, t ^ 2 / 2 * (|a z| * (z j : ℝ) ^ 2) := Summable.tsum_le_tsum hbd habs hsb
      _ = t ^ 2 * M / 2 := by rw [tsum_mul_left]; ring
  -- `|π| (1 - 5t²/48) ≤ M/2 + |C| t` for `0 < t ≤ 1`
  have hM0 : 0 ≤ M := tsum_nonneg fun z => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hkey : ∀ t : ℝ, 0 < t → t ≤ 1 → |π| ≤ M / 2 + |C| * t + |π| * (5 / 48) * t ^ 2 := by
    intro t ht ht1
    have h1 := hb t
    have h2 := hcos t
    have hcb := Real.cos_bound (x := t) (by rw [abs_of_pos ht]; exact ht1)
    have hlo : t ^ 2 - 5 / 48 * t ^ 4 ≤ 2 - 2 * Real.cos t := by
      have := (abs_le.1 hcb).2
      rw [abs_of_pos ht] at this
      nlinarith
    have hpi : |π| * (2 - 2 * Real.cos t) ≤ t ^ 2 * M / 2 + |C| * t ^ 3 := by
      have hnn : 0 ≤ 2 - 2 * Real.cos t := by linarith [Real.cos_le_one t]
      have e1 : |π * (2 - 2 * Real.cos t)| = |π| * (2 - 2 * Real.cos t) := by
        rw [abs_mul, abs_of_nonneg hnn]
      have hCt : C * |t| ^ 3 ≤ |C| * t ^ 3 := by
        rw [abs_of_pos ht]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      have := abs_sub_abs_le_abs_sub (π * (2 - 2 * Real.cos t)) (∑' z, a z * Real.cos (t * z j))
      rw [abs_sub_comm] at this
      linarith
    have ht2 : 0 < t ^ 2 := by positivity
    have : |π| * (t ^ 2 - 5 / 48 * t ^ 4) ≤ t ^ 2 * (M / 2 + |C| * t) := by
      nlinarith [abs_nonneg π]
    have h3 : |π| * (1 - 5 / 48 * t ^ 2) ≤ M / 2 + |C| * t := by
      have e : |π| * (t ^ 2 - 5 / 48 * t ^ 4) = t ^ 2 * (|π| * (1 - 5 / 48 * t ^ 2)) := by ring
      rw [e] at this
      exact le_of_mul_le_mul_left this ht2
    nlinarith
  -- let `t → 0`
  have hlim : Filter.Tendsto (fun t : ℝ => M / 2 + |C| * t + |π| * (5 / 48) * t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M / 2)) := by
    have hc : Continuous fun t : ℝ => M / 2 + |C| * t + |π| * (5 / 48) * t ^ 2 := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact hkey t ht.1 ht.2.le

end YMFlow.M2.Proofs.OneStep
