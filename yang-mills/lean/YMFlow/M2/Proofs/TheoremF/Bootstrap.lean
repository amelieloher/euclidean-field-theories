module

public import YMFlow.M2.Proofs.TheoremF.Algebra
public import Mathlib.Tactic.LinearCombination

/-!
# t.expansion: inverses, square roots and the change of variable (05:198-204)

Each identity is used as in the paper: substituting the expansion of order `k` into its right side
gives the expansion of order `k + 1`.
* `1/Q = 1/a - (1/a)(Q - a)(1/Q)` (inverse, `a` the constant coefficient of `Q`);
* `√Λ - a = (Λ - a²)/(2a) - (√Λ - a)²/(2a)` (square root, `a² ` the constant coefficient of `Λ`);
* `w = Σ_i P_i x^i + O(x^{q+1})` with `x = g w` (the iteration of 05:204: `w` as a series in `g`).
-/

public section

noncomputable section

open Polynomial Filter Topology

namespace YMFlow.M2.Proofs.TheoremF

variable {E : Type*} {t : E → ℝ} {T : ℝ} {μ : E → ℕ}

theorem conv_inv {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (ha : ∀ n, δ ≤ a n)
    (hal : ∃ l, Tendsto a atTop (𝓝 l)) : ∃ l, Tendsto (fun n => (a n)⁻¹) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hal
  have : δ ≤ l := ge_of_tendsto' hl ha
  exact ⟨l⁻¹, hl.inv₀ (lt_of_lt_of_le hδ this).ne'⟩

private theorem eval0 {P : ℝ[X]} {c : ℝ} (h : P.coeff 0 = c) : eval 0 P = c := by
  rw [← coeff_zero_eq_eval_zero]; exact h

/-- **The inverse** of an expansion bounded below, with constant coefficients bounded below. -/
theorem ExpW.inv {k₀ : ℕ} {Q : E → ℝ} {P : ℕ → ℝ[X]} {a : ℕ → ℝ} {δ δ' : ℝ} (hp : Param t T)
    (hδ : 0 < δ) (hδ' : 0 < δ') (hQ : ExpW t μ k₀ Q P) (hP0 : ∀ n, (P n).coeff 0 = a n)
    (ha : ∀ n, δ ≤ a n) (hal : ∃ l, Tendsto a atTop (𝓝 l)) (hQδ : ∀ e, δ' ≤ Q e) :
    ∃ R : ℕ → ℝ[X], ExpW t μ k₀ (fun e => (Q e)⁻¹) R ∧ ∀ n, (R n).coeff 0 = (a n)⁻¹ := by
  have hai := conv_inv hδ ha hal
  have hapos : ∀ n, 0 < a n := fun n => lt_of_lt_of_le hδ (ha n)
  have hQpos : ∀ e, 0 < Q e := fun e => lt_of_lt_of_le hδ' (hQδ e)
  have hh : ExpW t μ k₀ (fun e => Q e - a (μ e)) fun n => P n - Polynomial.C (a n) :=
    hQ.sub (ExpW.seq hal)
  have hh1 : Small t 1 fun e => Q e - a (μ e) := hh.small1 (fun n => by simp [hP0]) hp
  suffices H : ∀ k, k ≤ k₀ → ∃ R : ℕ → ℝ[X],
      ExpW t μ k (fun e => (Q e)⁻¹) R ∧ ∀ n, (R n).coeff 0 = (a n)⁻¹ from H k₀ le_rfl
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun n => Polynomial.C (a n)⁻¹, ⟨ConvPoly.C hai, ?_⟩, fun n => by simp⟩
    refine hh1.of_le (c := (δ' * δ)⁻¹) (by positivity) fun e => ?_
    have hq := hQpos e
    have hA := hapos (μ e)
    simp only [eval_C]
    rw [inv_sub_inv hq.ne' hA.ne', abs_div, abs_of_pos (mul_pos hq hA), abs_sub_comm,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (mul_le_mul (hQδ e) (ha _) hδ.le hq.le)) (abs_nonneg _)
  | succ k ih =>
    obtain ⟨R, hR, hR0⟩ := ih (by omega)
    have hm := hh.mul hp hR hh1 (ExpW.eval_small hR.1 hp) (k' := k + 1) (by omega) (by omega)
    have hfin := (ExpW.seq hai).sub ((ExpW.seq hai).mul0 hp hm)
    refine ⟨_, hfin.congr_eq fun e => ?_, fun n => ?_⟩
    · have hq := (hQpos e).ne'
      have hA := (hapos (μ e)).ne'
      field_simp
      ring
    · rw [coeff_zero_eq_eval_zero]
      simp only [eval_sub, eval_mul, eval_C, eval0 (hP0 n), eval0 (hR0 n)]
      ring

/-- **The square root** of a nonnegative expansion whose constant coefficients are `a² ≥ δ² > 0`. -/
theorem ExpW.sqrt {k₀ : ℕ} {Λ : E → ℝ} {U : ℕ → ℝ[X]} {a : ℕ → ℝ} {δ : ℝ} (hp : Param t T)
    (hδ : 0 < δ) (hΛ : ExpW t μ k₀ Λ U) (hU0 : ∀ n, (U n).coeff 0 = a n ^ 2)
    (ha : ∀ n, δ ≤ a n) (hal : ∃ l, Tendsto a atTop (𝓝 l)) (hΛ0 : ∀ e, 0 ≤ Λ e) :
    ∃ S : ℕ → ℝ[X], ExpW t μ k₀ (fun e => Real.sqrt (Λ e)) S ∧ ∀ n, (S n).coeff 0 = a n := by
  have hapos : ∀ n, 0 < a n := fun n => lt_of_lt_of_le hδ (ha n)
  have h2a : ∃ l, Tendsto (fun n => (2 * a n)⁻¹) atTop (𝓝 l) :=
    conv_inv (by positivity : (0 : ℝ) < 2 * δ) (fun n => by linarith [ha n])
      (by obtain ⟨l, hl⟩ := hal; exact ⟨2 * l, hl.const_mul 2⟩)
  have ha2 : ∃ l, Tendsto (fun n => a n ^ 2) atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := hal; exact ⟨l ^ 2, hl.pow 2⟩
  have hh : ExpW t μ k₀ (fun e => Λ e - a (μ e) ^ 2) fun n => U n - Polynomial.C (a n ^ 2) :=
    hΛ.sub (ExpW.seq ha2)
  have hh1 : Small t 1 fun e => Λ e - a (μ e) ^ 2 :=
    hh.small1 (fun n => by rw [coeff_sub, coeff_C_zero, hU0, sub_self]) hp
  have hs : ∀ e, Real.sqrt (Λ e) ^ 2 = Λ e := fun e => Real.sq_sqrt (hΛ0 e)
  have hz1 : Small t 1 fun e => Real.sqrt (Λ e) - a (μ e) := by
    refine hh1.of_le (c := δ⁻¹) (by positivity) fun e => ?_
    have hsa : δ ≤ Real.sqrt (Λ e) + a (μ e) := by linarith [Real.sqrt_nonneg (Λ e), ha (μ e)]
    have key : |Real.sqrt (Λ e) - a (μ e)| * (Real.sqrt (Λ e) + a (μ e)) = |Λ e - a (μ e) ^ 2| := by
      have h' : (Real.sqrt (Λ e) - a (μ e)) * (Real.sqrt (Λ e) + a (μ e)) = Λ e - a (μ e) ^ 2 := by
        linear_combination hs e
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt (Λ e) + a (μ e)), ← abs_mul, h']
    have hm := mul_le_mul_of_nonneg_left hsa (abs_nonneg (Real.sqrt (Λ e) - a (μ e)))
    rw [le_inv_mul_iff₀ hδ]
    linarith
  suffices H : ∀ k, k ≤ k₀ → ∃ Z : ℕ → ℝ[X],
      ExpW t μ k (fun e => Real.sqrt (Λ e) - a (μ e)) Z ∧ ∀ n, (Z n).coeff 0 = 0 by
    obtain ⟨Z, hZ, hZ0⟩ := H k₀ le_rfl
    exact ⟨_, ((ExpW.seq hal).add hZ).congr_eq fun e => by ring, fun n => by simp [hZ0]⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ => 0, ⟨ConvPoly.const 0, hz1.of_eq fun e => by simp⟩, fun n => by simp⟩
  | succ k ih =>
    obtain ⟨Z, hZ, hZ0⟩ := ih (by omega)
    have hzz := hZ.mul hp hZ hz1 (ExpW.eval_small_one hZ.1 hZ0 hp) (k' := k + 1) (by omega)
      (by omega)
    have hfin := ((ExpW.seq h2a).mul0 hp (hh.mono hp (by omega : k + 1 ≤ k₀))).sub
      ((ExpW.seq h2a).mul0 hp hzz)
    refine ⟨_, hfin.congr_eq fun e => ?_, fun n => ?_⟩
    · have h2 : (2 * a (μ e))⁻¹ * (2 * a (μ e)) = 1 := inv_mul_cancel₀ (by linarith [hapos (μ e)])
      linear_combination (-(Real.sqrt (Λ e) - a (μ e))) * h2 + (2 * a (μ e))⁻¹ * hs e
    · rw [coeff_zero_eq_eval_zero]
      simp only [eval_sub, eval_mul, eval_C, eval0 (hU0 n), eval0 (hZ0 n)]
      ring

/-! ## The change of variable `x = g w` -/

variable {g w : E → ℝ} {G : ℝ}

theorem ExpW.compTerm (hp : Param g G) {k : ℕ} {Ω : ℕ → ℝ[X]} (hw : ExpW g μ k w Ω) (i : ℕ) :
    ExpW g μ (k + 1) (fun e => g e ^ i * w e ^ i) fun n => X ^ i * Ω n ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ExpW.exact (by simpa using ConvPoly.const 1) fun e => by simp
  · exact (ExpW.tpow (k + 1) i).mul hp (hw.pow hp i) (Small.pow_self hp i)
      (ExpW.eval_small (hw.1.pow i) hp) (by omega) (by omega)

theorem ExpW.compSum (hp : Param g G) {k : ℕ} {Ω : ℕ → ℝ[X]} (hw : ExpW g μ k w Ω) (D : ℕ)
    {c : ℕ → ℕ → ℝ} (hc : ∀ i ∈ Finset.range (D + 1), ∃ l, Tendsto (fun n => c n i) atTop (𝓝 l)) :
    ExpW g μ (k + 1) (fun e => ∑ i ∈ Finset.range (D + 1), c (μ e) i * (g e ^ i * w e ^ i))
      fun n => ∑ i ∈ Finset.range (D + 1), Polynomial.C (c n i) * (X ^ i * Ω n ^ i) :=
  ExpW.sum _ fun i hi => (ExpW.seq (c := fun n => c n i) (hc i hi)).mul0 hp (hw.compTerm hp i)

theorem compSum_coeff0 (D : ℕ) (c : ℕ → ℕ → ℝ) (Ω : ℕ → ℝ[X]) (n : ℕ) :
    (∑ i ∈ Finset.range (D + 1), Polynomial.C (c n i) * (X ^ i * Ω n ^ i)).coeff 0 = c n 0 := by
  rw [coeff_zero_eq_eval_zero, eval_finsetSum, Finset.sum_range_succ']
  simp

/-- **The iteration of 05:204**: an expansion of `w` in `x = g w` (constant coefficient one) gives an
expansion of `w` in `g` of the same order (constant coefficient one), when `x` and `g` are comparable. -/
theorem ExpW.recenter {x : E → ℝ} {X₀ : ℝ} (hpx : Param x X₀) (hpg : Param g G) {q : ℕ}
    {Pw : ℕ → ℝ[X]} (hxg : ∀ e, x e = g e * w e) (hx2 : ∀ e, x e ≤ 2 * g e)
    (hw : ExpW x μ q w Pw) (hw0 : ∀ n, (Pw n).coeff 0 = 1) :
    ∃ Ω : ℕ → ℝ[X], ExpW g μ q w Ω ∧ ∀ n, (Ω n).coeff 0 = 1 := by
  obtain ⟨D, hD⟩ := hw.1.1
  have hc : ∀ i ∈ Finset.range (D + 1), ∃ l, Tendsto (fun n => (Pw n).coeff i) atTop (𝓝 l) :=
    fun i _ => hw.1.2 i
  have hrem : Small g (q + 1) fun e => w e - eval (x e) (Pw (μ e)) :=
    hw.2.transfer (by norm_num) (fun e => (hpx.2 e).1) hx2
  have heval : ∀ e, eval (x e) (Pw (μ e)) =
      ∑ i ∈ Finset.range (D + 1), (Pw (μ e)).coeff i * (g e ^ i * w e ^ i) := fun e => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hD _)), hxg e]
    simp_rw [mul_pow]
  have hx1 : Small x 1 fun e => eval (x e) (Pw (μ e)) - 1 :=
    (ExpW.eval_small_one (μ := μ) (hw.1.sub (ConvPoly.const 1)) (fun n => by simp [hw0])
      hpx).of_eq fun e => by simp
  suffices H : ∀ k, k ≤ q → ∃ Ω : ℕ → ℝ[X], ExpW g μ k w Ω ∧ ∀ n, (Ω n).coeff 0 = 1 from
    H q le_rfl
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => 1, ⟨ConvPoly.const 1, ?_⟩, fun n => by simp⟩
    have a1 := hrem.mono hpg (by omega : 0 + 1 ≤ q + 1)
    have a2 := hx1.transfer (by norm_num) (fun e => (hpx.2 e).1) hx2
    exact (a1.add a2).of_eq fun e => by simp
  | succ k ih =>
    obtain ⟨Ω, hΩ, -⟩ := ih (by omega)
    have hs := hΩ.compSum hpg D (c := fun n i => (Pw n).coeff i) hc
    refine ⟨_, hs.congr ?_, fun n =>
      (compSum_coeff0 D (fun n i => (Pw n).coeff i) Ω n).trans (hw0 n)⟩
    exact (hrem.mono hpg (by omega)).of_eq fun e => by rw [heval e]

end YMFlow.M2.Proofs.TheoremF
