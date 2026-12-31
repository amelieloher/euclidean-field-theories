module

public import YMFlow.M1.Proofs.Cubes.Terms
public import YMFlow.M1.Proofs.Cubes.Count2
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Cubes: Step 1 of the proof of Statement 5.8, for an abstract family of terms

Let `S_tot(U) = Σ_i T_i(U)` (unconditionally) with terms vanishing at the flat field, depending only on
`X_i`, `C¹`, with `|X_i| ≤ 4(2 diam X_i + 1)⁴` and, for every link `e`,
`Σ_{i : e ∈ X_i} (1 + diam X_i)⁹ (‖DT_i‖ + ‖D²T_i‖) ≤ A`. Then
`|S_tot(U) - Σ_k S_tot(U_{[k]})| ≤ 130 C A · 96 L⁴/R`: the terms internal to one cube cancel; each other
term is charged to its links with the weights `(1 + depth)^{-2}`, whose sum is at most `96 L⁴/R`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem two_mul_le_side {R : ℕ} (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) : 2 * R ≤ (L : ℕ) := by
  have : 2 * R ≤ R * R := Nat.mul_le_mul_right R hR
  nlinarith

theorem cubeCount_pos {R : ℕ} (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) : 0 < cubeCount (L : ℕ) R := by
  unfold cubeCount
  have := two_mul_le_side hR hRL
  have : 1 ≤ (L : ℕ) / (2 * R) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  omega

/-- The real inequality behind the charging of one term. -/
theorem charge_real {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) {n : ℕ} (hn : (n : ℝ) ≤ 4 * (2 * d + 1) ^ 4) :
    (1 + n) * (c * 2) ≤ 1 / (1 + d) ^ 2 * ((1 + d) ^ 9 * (130 * c)) := by
  have h1 : 1 / (1 + d) ^ 2 * ((1 + d) ^ 9 * (130 * c)) = (1 + d) ^ 7 * (130 * c) := by
    field_simp
  rw [h1]
  have h2 : (1 : ℝ) ≤ 1 + d := by linarith
  have h3 : (1 + d) ^ 4 ≤ (1 + d) ^ 7 := pow_le_pow_right₀ h2 (by norm_num)
  have h4 : 1 + (n : ℝ) ≤ 65 * (1 + d) ^ 4 := by
    have : (2 * d + 1) ^ 4 ≤ 16 * (1 + d) ^ 4 := by
      have : 2 * d + 1 ≤ 2 * (1 + d) := by linarith
      calc (2 * d + 1) ^ 4 ≤ (2 * (1 + d)) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
        _ = 16 * (1 + d) ^ 4 := by ring
    have : (1 : ℝ) ≤ (1 + d) ^ 4 := one_le_pow₀ h2
    linarith
  nlinarith

/-- Step 1 for an abstract family of terms. -/
theorem additive_abstract {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (hC : 0 ≤ Clog) {R : ℕ} (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) {ι : Type}
    (T : ι → Field (Torus L) (SU N) → ℝ) (X : ι → Finset (Link (Torus L)))
    (Stot : Field (Torus L) (SU N) → ℝ) (hsum : ∀ U, HasSum (fun i => T i U) (Stot U))
    (hflat : ∀ i, T i 1 = 0) (hdep : ∀ i, DependsOn (T i) (X i : Set (Link (Torus L))))
    (hck : ∀ i, IsCk 1 (T i) (X i)) (hcard : ∀ i, (X i).card ≤ 4 * (2 * sdiam (X i) + 1) ^ 4)
    {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ e, (∑' i, if e ∈ X i then ENNReal.ofReal ((1 + (sdiam (X i) : ℝ)) ^ 9) *
      (supDeriv (T i) (X i) 1 + supDeriv (T i) (X i) 2) else 0) ≤ ENNReal.ofReal A)
    (U : Field (Torus L) (SU N)) :
    |Stot U - ∑ k : CubeIdx (L : ℕ) R, Stot (Lib.Resolvent.restrictK R k U)| ≤
      130 * Clog * A * (96 * ((L : ℕ) : ℝ) ^ 4 / R) := by
  classical
  set g : ι → ℝ := fun i => T i U - ∑ k : CubeIdx (L : ℕ) R, T i (Lib.Resolvent.restrictK R k U) with hg
  have hG : HasSum g (Stot U - ∑ k : CubeIdx (L : ℕ) R, Stot (Lib.Resolvent.restrictK R k U)) :=
    (hsum U).sub (hasSum_sum fun k _ => hsum (Lib.Resolvent.restrictK R k U))
  rw [← hG.tsum_eq]
  have habs : Summable fun i => |g i| := hG.summable.abs
  refine (show |∑' i, g i| ≤ ∑' i, |g i| by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := g) (by simpa using habs)).trans ?_
  set w : Link (Torus L) → ℝ≥0∞ := fun e => ENNReal.ofReal (weight R e) with hw
  set a : ι → ℝ≥0∞ := fun i => ENNReal.ofReal ((1 + (sdiam (X i) : ℝ)) ^ 9) *
    (supDeriv (T i) (X i) 1 + supDeriv (T i) (X i) 2) with ha
  have hpt : ∀ i, ENNReal.ofReal |g i| ≤
      ∑ e, (if e ∈ X i then w e * (a i * ENNReal.ofReal (130 * Clog)) else 0) := by
    intro i
    by_cases hgood : ∃ k : CubeIdx (L : ℕ) R, ∀ e ∈ X i, InternalK R k e
    · rw [hg]; simp only
      rw [contrib_good (hflat i) (hdep i) hgood U, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
    have hne : (X i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hgood
      have hM := cubeCount_pos (L := L) hR hRL
      exact ⟨fun _ => ⟨0, hM⟩, by simp [h]⟩
    obtain ⟨e0, he0⟩ := hne
    obtain ⟨γ0, hγ0⟩ := exists_dep_le (by omega) (X i) hgood he0
    have hc := contrib_le hlog hC (R := R) (hflat i) (hdep i) (hck i) U
    have hdl : ((dep1 (cubeCount (L : ℕ) R) R (e0.1 γ0).val : ℕ) : ℝ) ≤ (sdiam (X i) : ℝ) := by
      exact_mod_cast hγ0
    have hcard' : ((X i).card : ℝ) ≤ 4 * (2 * (sdiam (X i) : ℝ) + 1) ^ 4 := by exact_mod_cast hcard i
    set d : ℝ := (sdiam (X i) : ℝ)
    have hw0 : ENNReal.ofReal (1 / (1 + d) ^ 2) ≤ w e0 := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 / (1 + d) ^ 2 ≤ 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R (e0.1 γ0).val) ^ 2 := by
        gcongr
      exact h1.trans (Finset.single_le_sum (f := fun γ => 1 / ((1 : ℝ) +
        dep1 (cubeCount (L : ℕ) R) R (e0.1 γ).val) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ γ0))
    have hreal := charge_real (d := d) (c := Clog) (by positivity) hC
      (n := (X i).card) hcard'
    calc ENNReal.ofReal |g i| ≤ (1 + ((X i).card : ℝ≥0∞)) *
          (supDeriv (T i) (X i) 1 * ENNReal.ofReal (Clog * 2)) := hc
      _ = ENNReal.ofReal ((1 + (X i).card) * (Clog * 2)) * supDeriv (T i) (X i) 1 := by
          rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 + ((X i).card : ℝ) by positivity),
            ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _), ENNReal.ofReal_one,
            ENNReal.ofReal_natCast]
          ring
      _ ≤ ENNReal.ofReal (1 / (1 + d) ^ 2 * ((1 + d) ^ 9 * (130 * Clog))) *
            supDeriv (T i) (X i) 1 := by gcongr
      _ = ENNReal.ofReal (1 / (1 + d) ^ 2) * (ENNReal.ofReal ((1 + d) ^ 9) *
            supDeriv (T i) (X i) 1 * ENNReal.ofReal (130 * Clog)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ w e0 * (a i * ENNReal.ofReal (130 * Clog)) := by
          have : ENNReal.ofReal ((1 + d) ^ 9) * supDeriv (T i) (X i) 1 ≤ a i := by
            simp only [ha]; exact mul_le_mul_right le_self_add _
          exact mul_le_mul' hw0 (mul_le_mul_left this _)
      _ ≤ ∑ e, (if e ∈ X i then w e * (a i * ENNReal.ofReal (130 * Clog)) else 0) := by
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e =>
            if e ∈ X i then w e * (a i * ENNReal.ofReal (130 * Clog)) else 0)
            (fun _ _ => bot_le) (Finset.mem_univ e0))
          simp [he0]
  have htot : ∑' i, ENNReal.ofReal |g i| ≤
      ENNReal.ofReal (96 * ((L : ℕ) : ℝ) ^ 4 / R) * (ENNReal.ofReal A * ENNReal.ofReal (130 * Clog)) := by
    calc ∑' i, ENNReal.ofReal |g i|
        ≤ ∑' i, ∑ e, (if e ∈ X i then w e * (a i * ENNReal.ofReal (130 * Clog)) else 0) :=
          ENNReal.tsum_le_tsum hpt
      _ = ∑ e, ∑' i, (if e ∈ X i then w e * (a i * ENNReal.ofReal (130 * Clog)) else 0) :=
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ = ∑ e, w e * ((∑' i, if e ∈ X i then a i else 0) * ENNReal.ofReal (130 * Clog)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          split_ifs <;> simp
      _ ≤ ∑ e, w e * (ENNReal.ofReal A * ENNReal.ofReal (130 * Clog)) := by
          gcongr with e
          exact hrow e
      _ = (∑ e, w e) * (ENNReal.ofReal A * ENNReal.ofReal (130 * Clog)) := by rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal (96 * ((L : ℕ) : ℝ) ^ 4 / R) *
            (ENNReal.ofReal A * ENNReal.ofReal (130 * Clog)) := by
          gcongr
          rw [hw, ← ENNReal.ofReal_sum_of_nonneg fun e _ => weight_nonneg R e]
          exact ENNReal.ofReal_le_ofReal (sum_weight R hR hRL)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hrhs : 0 ≤ 130 * Clog * A * (96 * ((L : ℕ) : ℝ) ^ 4 / R) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs,
    ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) habs]
  refine htot.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end YMFlow.M1.Cubes
