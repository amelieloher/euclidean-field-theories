module

public import YMFlow.M3.Proofs.Insert.Gc
public import YMFlow.Lib.Series.Series08

/-!
# l.insert, helper: the coefficients of `KH` and their moments

`K_q(f,e) = [t^q]KH(f,e) = [t^q]Φ(f,e) - Σ_x s_f(x)s_e(x)(b^q/q!)A^q`; `|K_q| ≤ 2 dom(f,e)`.
The term of `MK_coef` is `[t^j](E(φt)P(p,q)(t)KH(t)ᵀ) = Σ_l ec(φ,p,q,l)A^l K_{j-l}ᵀ`.
Moments over the links `e` of direction `i` (`d = m_f - m_e`, `f = (0,i'')`), for a polynomial `P` of degree three
(`pe`): `Σ_e K₀(f,e)P(d) = δ·Σ_{ab}a₂(a,b)M(a,b)` with `M(a,b) = -2[i = i''][a = b] + [a = i][b = i''] + [a = i''][b = i]`
(x.spin for `Φ`, the explicit sums for the `𝒟𝒟*` part), and `Σ_e K₁(f,e)(a₀ + a₁·d) = -(3/2)a₀Ω_{i''i}A`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## The terms of `MK_coef` -/

/-! ## Polynomials of degree three and their moments -/

/-- `P(v) = a₀ + Σa₁(a)v_a + Σa₂(a,b)v_av_b + Σa₃(a,b,c)v_av_bv_c`. -/
def pe (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) (v : Dir → ℝ) : ℝ :=
  a0 + ∑ a, a1 a * v a + ∑ a, ∑ b, a2 a b * (v a * v b) + ∑ a, ∑ b, ∑ c, a3 a b c * (v a * v b * v c)

theorem abs_apply_le (v : Dir → ℝ) (a : Dir) : |v a| ≤ 1 + ‖v‖ := by
  have := norm_le_pi_norm v a
  rw [Real.norm_eq_abs] at this
  linarith [norm_nonneg v]

theorem summable_mono_w {ι : Type*} {r : ι → ℝ} {d : ι → Dir → ℝ} {B : ι → ℝ}
    (hB : ∀ M : ℕ, Summable fun i => B i * (1 + ‖d i‖) ^ M) (hr : ∀ i, |r i| ≤ B i) {g : ι → ℝ} (M : ℕ)
    (hg : ∀ i, |g i| ≤ (1 + ‖d i‖) ^ M) : Summable fun i => r i * g i := by
  refine Summable.of_norm_bounded (hB M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hr i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hr i))

theorem pe_monos {ι : Type*} {r : ι → ℝ} {d : ι → Dir → ℝ} {B : ι → ℝ}
    (hB : ∀ M : ℕ, Summable fun i => B i * (1 + ‖d i‖) ^ M) (hr : ∀ i, |r i| ≤ B i) :
    Summable (fun i => r i) ∧ (∀ a, Summable fun i => r i * d i a) ∧
      (∀ a b, Summable fun i => r i * (d i a * d i b)) ∧
      ∀ a b c, Summable fun i => r i * (d i a * d i b * d i c) := by
  have hp : ∀ i, 0 ≤ 1 + ‖d i‖ := fun i => by positivity
  refine ⟨?_, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · simpa using summable_mono_w hB hr (g := fun _ => 1) 0 (fun i => by simp)
  · exact summable_mono_w hB hr 1 fun i => by rw [pow_one]; exact abs_apply_le _ a
  · exact summable_mono_w hB hr 2 fun i => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (abs_apply_le _ a) (abs_apply_le _ b) (abs_nonneg _) (hp i)
  · exact summable_mono_w hB hr 3 fun i => by
      rw [abs_mul, abs_mul, pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul (abs_apply_le _ a) (abs_apply_le _ b) (abs_nonneg _) (hp i))
        (abs_apply_le _ c) (abs_nonneg _) (mul_nonneg (hp i) (hp i))

theorem pe_mul_eq (r : ℝ) (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ)
    (v : Dir → ℝ) : r * pe a0 a1 a2 a3 v = a0 * r + ∑ a, a1 a * (r * v a) +
      ∑ a, ∑ b, a2 a b * (r * (v a * v b)) + ∑ a, ∑ b, ∑ c, a3 a b c * (r * (v a * v b * v c)) := by
  simp only [pe, mul_add, Finset.mul_sum]
  ring_nf

theorem summable_pe {ι : Type*} {r : ι → ℝ} {d : ι → Dir → ℝ} {B : ι → ℝ}
    (hB : ∀ M : ℕ, Summable fun i => B i * (1 + ‖d i‖) ^ M) (hr : ∀ i, |r i| ≤ B i) (a0 : ℝ) (a1 : Dir → ℝ)
    (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) : Summable fun i => r i * pe a0 a1 a2 a3 (d i) := by
  obtain ⟨s0, s1, s2, s3⟩ := pe_monos hB hr
  simp only [pe_mul_eq]
  exact (((s0.mul_left a0).add (summable_sum fun a _ => (s1 a).mul_left _)).add
    (summable_sum fun a _ => summable_sum fun b _ => (s2 a b).mul_left _)).add
    (summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c _ => (s3 a b c).mul_left _)

theorem tsum_pe {ι : Type*} {r : ι → ℝ} {d : ι → Dir → ℝ} {B : ι → ℝ}
    (hB : ∀ M : ℕ, Summable fun i => B i * (1 + ‖d i‖) ^ M) (hr : ∀ i, |r i| ≤ B i) (a0 : ℝ) (a1 : Dir → ℝ)
    (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) :
    ∑' i, r i * pe a0 a1 a2 a3 (d i) =
      a0 * ∑' i, r i + ∑ a, a1 a * ∑' i, r i * d i a + ∑ a, ∑ b, a2 a b * ∑' i, r i * (d i a * d i b) +
        ∑ a, ∑ b, ∑ c, a3 a b c * ∑' i, r i * (d i a * d i b * d i c) := by
  obtain ⟨s0, s1, s2, s3⟩ := pe_monos hB hr
  simp only [pe_mul_eq]
  have t1 : Summable fun i => ∑ a, a1 a * (r i * d i a) := summable_sum fun a _ => (s1 a).mul_left _
  have t2 : Summable fun i => ∑ a, ∑ b, a2 a b * (r i * (d i a * d i b)) :=
    summable_sum fun a _ => summable_sum fun b _ => (s2 a b).mul_left _
  have t3 : Summable fun i => ∑ a, ∑ b, ∑ c, a3 a b c * (r i * (d i a * d i b * d i c)) :=
    summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c _ => (s3 a b c).mul_left _
  have u0 : Summable fun i => a0 * r i := s0.mul_left a0
  have u1 := u0.add t1
  have u2 := u1.add t2
  have h1 : ∑' i, ∑ a, a1 a * (r i * d i a) = ∑ a, a1 a * ∑' i, r i * d i a := by
    rw [Summable.tsum_finsetSum fun a _ => (s1 a).mul_left _]
    exact Finset.sum_congr rfl fun a _ => tsum_mul_left
  have h2 : ∑' i, ∑ a, ∑ b, a2 a b * (r i * (d i a * d i b)) =
      ∑ a, ∑ b, a2 a b * ∑' i, r i * (d i a * d i b) := by
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => (s2 a b).mul_left _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => (s2 a b).mul_left _]
    exact Finset.sum_congr rfl fun b _ => tsum_mul_left
  have h3 : ∑' i, ∑ a, ∑ b, ∑ c, a3 a b c * (r i * (d i a * d i b * d i c)) =
      ∑ a, ∑ b, ∑ c, a3 a b c * ∑' i, r i * (d i a * d i b * d i c) := by
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => summable_sum fun c _ => (s3 a b c).mul_left _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => (s3 a b c).mul_left _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Summable.tsum_finsetSum fun c _ => (s3 a b c).mul_left _]
    exact Finset.sum_congr rfl fun c _ => tsum_mul_left
  rw [Summable.tsum_add u2 t3, Summable.tsum_add u1 t2, Summable.tsum_add u0 t1, tsum_mul_left, h1, h2, h3]

end YMFlow.M3.Proofs.Insert
