module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10

/-!
# Maxwell coefficient zero passes to limits (l.flowseries, helper)

For a kernel whose rows have a finite third moment, `Σ_z (1+|z|)³ |K(0,i;z,i')| < ∞`, the entry `(i,i')` of the
symbol is `T₀ + iT₁(k) - T₂(k)/2 + R(k)` with the moments `T_j(k) = Σ_z K(0,i;z,i') (k·z)^j` and
`|R(k)| ≤ 256 S₃ |k|³` (`|e^{ix} - 1 - ix + x²/2| ≤ 4|x|³`). If `K` has Maxwell coefficient `0`, the bound along the
rays `t k` gives `T₀ = T₁(k) = T₂(k) = 0` (`ray_zero`). The moments are continuous for the weighted row norm, so
they vanish for a limit, whose symbol is then `R`: its Maxwell coefficient is `0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology Complex

/-- `|z|`, the largest coordinate. -/
def rz (z : Pt ℤ) : ℝ := (pdist (0 : Pt ℤ) z : ℝ)

/-- The weight `(1 + |z|)³`. -/
def wz (z : Pt ℤ) : ℝ := (1 + rz z) ^ 3

/-- The row `z ↦ K(0,i; z,i')`. -/
def row (K : Kern) (i i' : Dir) (z : Pt ℤ) : ℝ := K ((0 : Pt ℤ), i) (z, i')

/-- The moment `Σ_z K(0,i;z,i') (k·z)^j`. -/
def mom (K : Kern) (i i' : Dir) (k : Dir → ℝ) (j : ℕ) : ℂ :=
  ∑' z, (row K i i' z : ℂ) * (Lib.Misc.lin k z : ℂ) ^ j

theorem rz_nonneg (z : Pt ℤ) : 0 ≤ rz z := Nat.cast_nonneg _

theorem one_le_wz (z : Pt ℤ) : 1 ≤ wz z := one_le_pow₀ (by linarith [rz_nonneg z])

theorem wz_nonneg (z : Pt ℤ) : 0 ≤ wz z := zero_le_one.trans (one_le_wz z)

theorem abs_coord_le (z : Pt ℤ) (a : Dir) : |(z a : ℝ)| ≤ rz z := by
  have h : CoordAbs.cabs ((0 : Pt ℤ) a - z a) ≤ pdist (0 : Pt ℤ) z :=
    Finset.le_sup (f := fun a => CoordAbs.cabs ((0 : Pt ℤ) a - z a)) (Finset.mem_univ a)
  have h2 : CoordAbs.cabs ((0 : Pt ℤ) a - z a) = Int.natAbs (z a) := by
    show Int.natAbs (0 - z a) = _
    rw [zero_sub, Int.natAbs_neg]
  rw [h2] at h
  unfold rz
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem abs_xz_le (k : Dir → ℝ) (z : Pt ℤ) : |Lib.Misc.lin k z| ≤ 4 * kEuc k * rz z := by
  unfold Lib.Misc.lin
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ a ∈ (Finset.univ : Finset Dir), |k a * (z a : ℝ)| ≤ kEuc k * rz z := fun a _ => by
    rw [abs_mul]
    exact mul_le_mul (Lib.Misc.abs_le_kEuc k a) (abs_coord_le z a) (abs_nonneg _) (Lib.Misc.kEuc_nonneg k)
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by norm_num; ring)

/-- `|k·z|^j ≤ (1 + 4|k|)³ (1+|z|)³` for `j ≤ 3`. -/
theorem abs_xz_pow_le (k : Dir → ℝ) (z : Pt ℤ) {j : ℕ} (hj : j ≤ 3) :
    |Lib.Misc.lin k z| ^ j ≤ (1 + 4 * kEuc k) ^ 3 * wz z := by
  have hb : |Lib.Misc.lin k z| ≤ (1 + 4 * kEuc k) * (1 + rz z) := by
    refine (abs_xz_le k z).trans ?_
    nlinarith [Lib.Misc.kEuc_nonneg k, rz_nonneg z]
  have h1 : 1 ≤ (1 + 4 * kEuc k) * (1 + rz z) := by
    nlinarith [Lib.Misc.kEuc_nonneg k, rz_nonneg z]
  calc |Lib.Misc.lin k z| ^ j ≤ ((1 + 4 * kEuc k) * (1 + rz z)) ^ j := pow_le_pow_left₀ (abs_nonneg _) hb j
    _ ≤ ((1 + 4 * kEuc k) * (1 + rz z)) ^ 3 := pow_le_pow_right₀ h1 hj
    _ = (1 + 4 * kEuc k) ^ 3 * wz z := by rw [mul_pow]; rfl

theorem abs_xz_cube_le (k : Dir → ℝ) (z : Pt ℤ) : |Lib.Misc.lin k z| ^ 3 ≤ 64 * kEuc k ^ 3 * wz z := by
  have h1 : |Lib.Misc.lin k z| ^ 3 ≤ (4 * kEuc k * rz z) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_xz_le k z) 3
  have h2 : rz z ^ 3 ≤ wz z := pow_le_pow_left₀ (rz_nonneg z) (by linarith) 3
  have h3 : (4 * kEuc k * rz z) ^ 3 = 64 * kEuc k ^ 3 * rz z ^ 3 := by ring
  rw [h3] at h1
  have hk := Lib.Misc.kEuc_nonneg k
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-! ## The Taylor remainder of `e^{ix}` -/

theorem exp_taylor_bound (x : ℝ) :
    ‖exp (I * x) - (1 + I * x - (x : ℂ) ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have hn : ‖I * (x : ℂ)‖ = |x| := by simp
    have h := Complex.exp_bound (x := I * x) (by rw [hn]; exact hx) (n := 3) (by norm_num)
    have hs : ∑ m ∈ Finset.range 3, (I * (x : ℂ)) ^ m / (m.factorial : ℂ) = 1 + I * x - (x : ℂ) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow]
      ring
    rw [hs, hn] at h
    refine h.trans ?_
    have : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹ ≤ 4 := by norm_num [Nat.factorial]
    have h3 : 0 ≤ |x| ^ 3 := by positivity
    nlinarith
  · have h1 : ‖exp (I * x)‖ = 1 := norm_exp_I_mul_ofReal x
    have h2 : ‖(1 : ℂ) + I * x - (x : ℂ) ^ 2 / 2‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) ?_
      · simp
      · simp [sq_abs]
    refine (norm_sub_le _ _).trans ?_
    rw [h1]
    have hx3 : |x| ≤ |x| ^ 3 := by nlinarith [abs_nonneg x]
    have hx2 : |x| ^ 2 ≤ |x| ^ 3 := by nlinarith [abs_nonneg x]
    nlinarith

/-! ## The ray lemma -/

theorem ray_zero {A B D : ℂ} {M : ℝ} (h : ∀ t : ℝ, ‖A + t * B + t ^ 2 * D‖ ≤ M * |t| ^ 3) :
    A = 0 ∧ B = 0 ∧ D = 0 := by
  have hA : A = 0 := by
    have := h 0
    simpa using this
  subst hA
  have hB : B = 0 := by
    have hlim : Tendsto (fun t : ℝ => ‖B + (t : ℂ) * D‖) (𝓝[≠] 0) (𝓝 ‖B‖) := by
      have : Continuous fun t : ℝ => ‖B + (t : ℂ) * D‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ => M * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => M * t ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖B + (t : ℂ) * D‖ ≤ M * t ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < |t| := abs_pos.2 ht
      have h1 := h t
      have e1 : (0 : ℂ) + (t : ℂ) * B + (t : ℂ) ^ 2 * D = (t : ℂ) * (B + (t : ℂ) * D) := by ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      have e2 : M * |t| ^ 3 = |t| * (M * t ^ 2) := by rw [pow_succ, ← sq_abs t]; ring
      rw [e2] at h1
      exact le_of_mul_le_mul_left h1 ht'
    have := le_of_tendsto_of_tendsto hlim hlim2 hle
    exact norm_le_zero_iff.1 this
  subst hB
  refine ⟨rfl, rfl, ?_⟩
  have hlim2 : Tendsto (fun t : ℝ => M * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => M * |t| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖D‖ ≤ M * |t| := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < |t| ^ 2 := pow_pos (abs_pos.2 ht) 2
    have h1 := h t
    have e1 : (0 : ℂ) + (t : ℂ) * 0 + (t : ℂ) ^ 2 * D = (t : ℂ) ^ 2 * D := by ring
    rw [e1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1
    have e2 : M * |t| ^ 3 = |t| ^ 2 * (M * |t|) := by ring
    rw [e2] at h1
    exact le_of_mul_le_mul_left h1 ht'
  have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim2 hle
  exact norm_le_zero_iff.1 this

end YMFlow.M2.Proofs.FlowSeries
