module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Square.FibreMoments
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# The conditional estimate for the weighted square

Paper, line 9010. The length factors in the conditional free comparison cancel
against the factors in the estimate of the two coefficients `σ`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

private theorem scale_sq (hr : 0 < B.r₀) (t : ℝ) (x : TorusSite B.N) (E : ℝ) :
    (E * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ 2 =
      E ^ 2 * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 18 := by
  have h : (B.len t ^ (-((3 - B.α) / 2))) ^ 2 = B.len t ^ (-(3 - B.α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (B.len_pos hr t).le]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, h, ← pow_mul]

/-- The bound of line 9010, with the exponent on each `ρ` made explicit. -/
theorem fibre_estimate (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5)
    (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)
    (hch : B.IsChainFrom 0 k φ H P) {t s : ℝ} (ht : t ∈ Icc 0 B.last) (hs : s ∈ Icc 0 B.last)
    (x y : TorusSite B.N) {E L : ℝ} (hE : 1 ≤ E) (hL : 0 ≤ L)
    (hσ : ∀ r ∈ Icc 0 B.last, 0 ≤ B.σ r ∧ B.σ r ≤ L * B.ε * B.len r ^ (3 - B.α))
    (hfree : ∀ r ∈ Icc 0 B.last, ∀ z : TorusSite B.N, ∀ Q : Ω → ℝ → B.Fld,
      (∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) →
      (Integrable (fun ω => |B.u r (B.path H ω r) z - B.u r (Q ω r) z| ^ 4) P ∧
        (∫ ω, |B.u r (B.path H ω r) z - B.u r (Q ω r) z| ^ 4 ∂P) ≤
          (E * B.ε * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ^ 9) ^ 4) ∧
      |∫ ω, B.u r (Q ω r) z ∂P| ≤ E * Real.exp (-(B.α * r)) * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ∧
      Var[fun ω => B.u r (Q ω r) z; P] ≤ E * B.len r ^ (-(3 - B.α))) :
    Integrable (fun ω => B.σ t * B.u t (B.path H ω t) x ^ 2 * (B.σ s * B.u s (B.path H ω s) y ^ 2)) P ∧
      |(∫ ω, B.σ t * B.u t (B.path H ω t) x ^ 2 * (B.σ s * B.u s (B.path H ω s) y ^ 2) ∂P) -
        B.σ t * B.σ s * (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0 +
          2 * B.op (B.symCovU t s) (x - y) ^ 2)| ≤
        5950 * L ^ 2 * E ^ 4 * B.ε ^ 2 * (B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s))) *
          B.ρ 0 k x ^ 18 * B.ρ 0 k y ^ 18 := by
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  let A (r : ℝ) (z : TorusSite B.N) := E * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ^ 9
  have hA (r : ℝ) (z : TorusSite B.N) : 0 < A r z := by
    dsimp only [A]
    exact mul_pos (mul_pos (one_pos.trans_le hE) (Real.rpow_pos_of_pos (B.len_pos hr r) _))
      (pow_pos (one_pos.trans_le (MovingWeights.one_le_rho hr 0 k z)) _)
  have hf (r : ℝ) (h : r ∈ Icc 0 B.last) (z : TorusSite B.N) (Q : Ω → ℝ → B.Fld)
      (hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) :
      Integrable (fun ω => |B.u r (B.path H ω r) z - B.u r (Q ω r) z| ^ 4) P ∧
      (∫ ω, |B.u r (B.path H ω r) z - B.u r (Q ω r) z| ^ 4 ∂P) ≤ (A r z * B.ε) ^ 4 ∧
      |∫ ω, B.u r (Q ω r) z ∂P| ≤ A r z * Real.exp (-(B.α * r)) ∧
      Var[fun ω => B.u r (Q ω r) z; P] ≤ A r z ^ 2 := by
    obtain ⟨⟨hi, hd⟩, hm, hv⟩ := hfree r h z Q hQ
    have hρ := MovingWeights.one_le_rho hr 0 k z
    have hlen := B.len_pos hr r
    refine ⟨hi, hd.trans_eq ?_, hm.trans ?_, hv.trans ?_⟩
    · dsimp only [A]; congr 1; ring
    · dsimp only [A]
      calc
        _ ≤ E * Real.exp (-(B.α * r)) * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ^ 9 := by
          exact mul_le_mul_of_nonneg_left (le_self_pow₀ hρ (by norm_num))
            (by positivity)
        _ = _ := by ring
    · change _ ≤ (E * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ^ 9) ^ 2
      rw [scale_sq hr]
      calc
        E * B.len r ^ (-(3 - B.α)) ≤ E ^ 2 * B.len r ^ (-(3 - B.α)) := by
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hE, sq_nonneg (E - 1)])
            (Real.rpow_nonneg (B.len_pos hr r).le _)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ)
  have h := fibre_fourth hε hε1 hg hr hch ht.1 hs.1 x y (hA t x) (hA s y) fun Q hQ => by
    obtain ⟨i1, d1, m1, v1⟩ := hf t ht x Q hQ
    obtain ⟨i2, d2, m2, v2⟩ := hf s hs y Q hQ
    exact ⟨i1, i2, d1, d2, m1, m2, v1, v2⟩
  have hσt := hσ t ht
  have hσs := hσ s hs
  have hσ0 := mul_nonneg hσt.1 hσs.1
  have he : (fun ω => B.σ t * B.σ s * (B.u t (B.path H ω t) x ^ 2 * B.u s (B.path H ω s) y ^ 2)) =
      fun ω => B.σ t * B.u t (B.path H ω t) x ^ 2 * (B.σ s * B.u s (B.path H ω s) y ^ 2) := by
    funext ω; ring
  have hi := h.1.const_mul (B.σ t * B.σ s)
  rw [he] at hi
  refine ⟨hi, ?_⟩
  have herror := mul_le_mul_of_nonneg_left h.2 hσ0
  rw [← abs_of_nonneg hσ0, ← abs_mul, abs_of_nonneg hσ0] at herror
  rw [mul_sub, ← integral_const_mul, he] at herror
  refine herror.trans ?_
  have hcancel (r : ℝ) (hr' : r ∈ Icc 0 B.last) (z : TorusSite B.N) :
      B.σ r * A r z ^ 2 ≤ L * B.ε * E ^ 2 * B.ρ 0 k z ^ 18 := by
    have hlen := B.len_pos hr r
    calc
      B.σ r * A r z ^ 2 ≤ L * B.ε * B.len r ^ (3 - B.α) * A r z ^ 2 :=
          mul_le_mul_of_nonneg_right (hσ r hr').2 (sq_nonneg _)
      _ = _ := by
        change _ * (E * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ^ 9) ^ 2 = _
        rw [scale_sq hr]
        calc
          _ = (L * B.ε * E ^ 2 * B.ρ 0 k z ^ 18) *
              (B.len r ^ (3 - B.α) * B.len r ^ (-(3 - B.α))) := by ring
          _ = _ := by rw [← Real.rpow_add hlen, add_neg_cancel, Real.rpow_zero, mul_one]
  calc
    _ = (5950 * (B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s)))) *
        ((B.σ t * A t x ^ 2) * (B.σ s * A s y ^ 2)) := by ring
    _ ≤ _ := by
      calc
        _ ≤ (5950 * (B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s)))) *
            ((L * B.ε * E ^ 2 * B.ρ 0 k x ^ 18) * (L * B.ε * E ^ 2 * B.ρ 0 k y ^ 18)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hcancel t ht x) (hcancel s hs y)
            (mul_nonneg hσs.1 (sq_nonneg _)) (by have := MovingWeights.one_le_rho hr 0 k x; positivity)) (by positivity)
        _ = _ := by ring

end Phi44Eps.Proofs.LowerSquare
