module

public import YMFlow.M2.Proofs.ScalingAll.One.Curl1
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Misc.Misc32
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Torus.Torus06

/-!
# Part (i) of l.scaling: bounds of `g(q) = c_p(q)·Λ(q)e_d` at the aliases

`|g(q)|² |h(q)|² ≤ (128 D |T̂(q)| |K̂(ℓq)|)²` (`|c_p| ≤ 2|h|`, `|C_m| ≤ D|h|⁻²`), and at the aliases
`k_z = (u + 2πz)/ℓ` of `u ∈ [-π,π]⁴`: `|h(u)|⁴ ≤ 64ℓ²|h(k_z)|²`, so `|g(k_z)| ≤ 1024 D E ℓ |T̂(k_z)|`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow MeasureTheory Matrix

theorem sq_shift_ge {t : ℝ} (ht : |t| ≤ Real.pi) (n : ℤ) : t ^ 2 ≤ (t + 2 * Real.pi * n) ^ 2 := by
  have hp := Real.pi_pos
  have h1 := abs_le.1 ht
  have key : (t + 2 * Real.pi * n) ^ 2 - t ^ 2 = 4 * Real.pi * (n * (t + Real.pi * n)) := by ring
  have : 0 ≤ (n : ℝ) * (t + Real.pi * n) := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hn
      have h3 : t + Real.pi * n ≤ 0 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h3
    · subst hn; simp
    · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : 0 ≤ t + Real.pi * n := by nlinarith
      exact mul_nonneg (by linarith) h3
  nlinarith

/-- `|h(k_z)|² ≥ (4/π²)|u|²/ℓ²` at every alias. -/
theorem hsq_fm_ge {ℓ : ℕ} (hℓ : Odd ℓ) {u : Dir → ℝ} (hu : u ∈ kbox) {z : Pt ℤ}
    (hz : z ∈ centredCube ℓ) : ∑ α, u α ^ 2 ≤ Real.pi ^ 2 / 4 * ((ℓ : ℝ) ^ 2 * hsq (Lib.Haar.fm (ℓ : ℝ) z u)) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have h1 := Lib.Series.sumsq_le_hsq (Lib.Haar.fineMom_mem_kbox hℓ hz hu)
  have h2 : ∑ α, u α ^ 2 ≤ (ℓ : ℝ) ^ 2 * ∑ α, Lib.Haar.fm (ℓ : ℝ) z u α ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have hu' : |u α| ≤ Real.pi := abs_le.2 ⟨hu.1 α, hu.2 α⟩
    have := sq_shift_ge hu' (z α)
    unfold Lib.Haar.fm
    rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    exact this
  calc ∑ α, u α ^ 2 ≤ (ℓ : ℝ) ^ 2 * ∑ α, Lib.Haar.fm (ℓ : ℝ) z u α ^ 2 := h2
    _ ≤ (ℓ : ℝ) ^ 2 * (Real.pi ^ 2 / 4 * hsq (Lib.Haar.fm (ℓ : ℝ) z u)) := by gcongr
    _ = _ := by ring

theorem hsq_sq_le_fm {ℓ : ℕ} (hℓ : Odd ℓ) {u : Dir → ℝ} (hu : u ∈ kbox) {z : Pt ℤ}
    (hz : z ∈ centredCube ℓ) : hsq u ^ 2 ≤ 64 * (ℓ : ℝ) ^ 2 * hsq (Lib.Haar.fm (ℓ : ℝ) z u) := by
  have h1 := hsq_fm_ge hℓ hu hz
  have h2 := Lib.Torus.hsq_le u
  have h3 := Lib.Misc.hsq_le u
  have h0 := Lib.Misc.hsq_nonneg u
  have h4 : 0 ≤ (ℓ : ℝ) ^ 2 * hsq (Lib.Haar.fm (ℓ : ℝ) z u) := by
    have := Lib.Misc.hsq_nonneg (Lib.Haar.fm (ℓ : ℝ) z u); positivity
  have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  calc hsq u ^ 2 ≤ 16 * hsq u := by nlinarith
    _ ≤ 16 * (Real.pi ^ 2 / 4 * ((ℓ : ℝ) ^ 2 * hsq (Lib.Haar.fm (ℓ : ℝ) z u))) := by nlinarith
    _ ≤ 64 * ((ℓ : ℝ) ^ 2 * hsq (Lib.Haar.fm (ℓ : ℝ) z u)) := by nlinarith
    _ = _ := by ring

theorem hsq_fm_pos {ℓ : ℕ} (hℓ : Odd ℓ) {u : Dir → ℝ} (hu : u ∈ kbox) (hu0 : u ≠ 0) {z : Pt ℤ}
    (hz : z ∈ centredCube ℓ) : 0 < hsq (Lib.Haar.fm (ℓ : ℝ) z u) := by
  have h1 := hsq_fm_ge hℓ hu hz
  have h2 := Lib.Series.sumsq_pos hu0
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have h3 := Lib.Misc.hsq_nonneg (Lib.Haar.fm (ℓ : ℝ) z u)
  by_contra h
  have : hsq (Lib.Haar.fm (ℓ : ℝ) z u) = 0 := le_antisymm (not_lt.1 h) h3
  rw [this] at h1
  simp at h1
  linarith

/-- `|g(q)|²|h(q)|² ≤ (128 D |T̂| |K̂(ℓq)|)²`. -/
theorem gcurl_sq_le {p : BlockParams} {Km Kmj : Kern} {j : ℕ} {c ν C : ℝ}
    {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB : M2.KmAll.Body c ν C Km G) (hC : 0 ≤ C) (pl : Plaq ℤ)
    (d : Dir) {q : Dir → ℝ} (hq : hsq q ≠ 0) :
    ‖gcurl p Km Kmj j pl d q‖ ^ 2 * hsq q ≤ (128 * symD C * mnorm (That p.b p.r j (realK q)) *
      mnorm (Kmj.symbolK (((p.b : ℝ) ^ j) • q))) ^ 2 := by
  have hq0 : 0 < hsq q := lt_of_le_of_ne (Lib.Misc.hsq_nonneg q) (Ne.symm hq)
  have h1 := norm_cvec_dot_le pl q (Lam p Km Kmj j q *ᵥ Pi.single d 1)
  have h2 := Lib.Misc.norm_mulVec_le_LiftAll (Lam p Km Kmj j q) (Pi.single d 1)
  have he : ‖(Pi.single d 1 : Dir → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = d
    · subst h; simp
    · simp [h]
  have h3 := Lib.Misc.mnorm_mul3_le (Km.transInv q) (That p.b p.r j (realK q))ᴴ
    (Kmj.symbolK (((p.b : ℝ) ^ j) • q))
  have h4 := body_transInv_le hB hC hq
  have h5 := Lib.Misc.mnorm_ct (That p.b p.r j (realK q))
  have hD := symD_nonneg hC
  have hT := Lib.Torus.mnorm_nonneg (That p.b p.r j (realK q))
  have hK := Lib.Torus.mnorm_nonneg (Kmj.symbolK (((p.b : ℝ) ^ j) • q))
  have hL := Lib.Torus.mnorm_nonneg (Lam p Km Kmj j q)
  have hct := Lib.Torus.mnorm_nonneg (That p.b p.r j (realK q))ᴴ
  have hCm := Lib.Torus.mnorm_nonneg (Km.transInv q)
  set X := symD C * mnorm (That p.b p.r j (realK q)) * mnorm (Kmj.symbolK (((p.b : ℝ) ^ j) • q))
  have hX : 0 ≤ X := by positivity
  have hLam : mnorm (Lam p Km Kmj j q) * hsq q ≤ 16 * X := by
    unfold Lam
    calc mnorm (Km.transInv q * (That p.b p.r j (realK q))ᴴ * Kmj.symbolK (((p.b : ℝ) ^ j) • q)) * hsq q
        ≤ 16 * mnorm (Km.transInv q) * mnorm (That p.b p.r j (realK q))ᴴ *
            mnorm (Kmj.symbolK (((p.b : ℝ) ^ j) • q)) * hsq q := by gcongr
      _ ≤ 16 * (symD C / hsq q) * mnorm (That p.b p.r j (realK q)) *
            mnorm (Kmj.symbolK (((p.b : ℝ) ^ j) • q)) * hsq q := by gcongr
      _ = 16 * X := by field_simp; ring
  have hs : Real.sqrt (hsq q) ^ 2 = hsq q := Real.sq_sqrt hq0.le
  have hg : ‖gcurl p Km Kmj j pl d q‖ ≤ 2 * Real.sqrt (hsq q) * (4 * mnorm (Lam p Km Kmj j q)) := by
    refine h1.trans ?_
    gcongr
    exact h2.trans (by nlinarith)
  have hg0 := norm_nonneg (gcurl p Km Kmj j pl d q)
  have hsq0 := Real.sqrt_nonneg (hsq q)
  calc ‖gcurl p Km Kmj j pl d q‖ ^ 2 * hsq q
      ≤ (2 * Real.sqrt (hsq q) * (4 * mnorm (Lam p Km Kmj j q))) ^ 2 * hsq q := by gcongr
    _ = 64 * (mnorm (Lam p Km Kmj j q) * hsq q) ^ 2 := by rw [mul_pow, mul_pow, hs]; ring
    _ ≤ 64 * (16 * X) ^ 2 := by gcongr
    _ = (128 * X) ^ 2 := by ring
    _ = _ := by simp only [X]; ring

end YMFlow.M2.Proofs.ScalingAll
