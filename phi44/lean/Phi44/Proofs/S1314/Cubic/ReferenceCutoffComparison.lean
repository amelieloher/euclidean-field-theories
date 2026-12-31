module

public import Phi44.Proofs.S1314.Cubic.DiscreteCutoff
public import Phi44.Proofs.S1314.Cubic.MomentumComparison
import Phi44.Proofs.S1314.Cubic.MultiplierExpansion

/-!
# Comparison on the regular momentum region

The precision expansion and the source multiplier bound give uniform
relative errors wherever the cutoff is nonzero.
-/

open Matrix Finset Set
open scoped Matrix

namespace Phi44.Proofs

/-- Uniform replacement of the actual symbol by the continuum
symbol in the cut-off, normalized finite sum. -/
public theorem cubic_reference_cutoff_comparison (hR : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, ∀ ν ∈ Icc (1 / 2 : ℝ) 2,
      ∀ t ∈ Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 → ∀ u > (0 : ℝ), ∀ umin ≤ u,
      ∀ ρ > (0 : ℝ), ∀ R > (0 : ℝ), 2 * R ≤ 1 →
      ∀ e > (0 : ℝ), e ≤ 1 / 2 →
      B * (2 * R) ^ 2 ≤ e / 4 → B * t ≤ e * ρ ^ 2 / 4 → B * (6 * R) + 8 * t ≤ e →
      (let F := cubicReferenceIntegrand b m N ν t u
       |(∑ p, ∑ q, cubicMomentumCutoff ρ R (cubicCenteredPair p q) * F p q) / (N : ℝ) ^ 8 -
          (∑ p : TorusSite N, ∑ q : TorusSite N, cubicCutoffWeight ρ R umin u ν (cubicCenteredPair p q)) / (N : ℝ) ^ 8| ≤
          136 * e * ((∑ p, ∑ q, F p q) / (N : ℝ) ^ 8)) := by
  obtain ⟨B₀, hB₀, hprec⟩ := cubic_reference_precision_expansion
  obtain ⟨c, hc, K, hK, hR⟩ := hR
  let P := max 1 (K * Real.exp (2 * c) * coerciveExpMass (c / 2)) ^ 2 *
    (K * Real.exp (2 * c) * (4 / c) * coerciveExpMass (c / 4))
  let B := max B₀ P
  have hB : 0 < B := hB₀.trans_le (le_max_left ..)
  have hP : 0 ≤ P := by unfold P coerciveExpMass; positivity
  refine ⟨B, hB, ?_⟩
  intro b _ hb ho N _ hN m ν hν t ht hm u hu umin hmin ρ hρ R hRpos hR₁ e he he₁ hReg htReg hMult F
  obtain ⟨_, _, _, _, _, _, hprof, _, hrow, _, _⟩ := (hR b hb ho).1 N hN m ν hν t ht
  have hJ (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤
        K / ((b : ℝ) ^ m) * Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m) := by
    have h := hprof 0 (Nat.zero_le m) x y
    simp only [Nat.sub_zero, div_eq_mul_inv, mul_assoc] at h ⊢
    exact (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans h)
  let χ (p q : TorusSite N) := cubicMomentumCutoff ρ R (cubicCenteredPair p q)
  let G (p q : TorusSite N) := cubicCutoffWeight ρ R umin u ν (cubicCenteredPair p q)
  have h₀ (p q : TorusSite N) : 0 ≤ F p q := by
    let S (v : TorusSite N) := (cubicReferenceSymbol (b := b) m ν t v)⁻¹
    have hS (v : TorusSite N) : 0 ≤ S v := (show 0 ≤ (1 / 72 : ℝ) *
      (cubicLegRadius v : ℝ) ^ 2 / (N : ℝ) ^ 2 by positivity).trans
        (cubic_reference_precision_lower hb ho m hν ht hm v)
    exact mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (hS p)) (inv_nonneg.mpr (hS q))) (inv_nonneg.mpr (hS (-p - q)))) (sq_nonneg _))
  have hpt (p q : TorusSite N) : |χ p q * F p q - G p q| ≤ 136 * e * F p q := by
    let x := cubicCenteredPair p q
    let r : TorusSite N := -p - q
    have hν' : 1 / 4 ≤ ν := (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hν.1
    have hG : G p q = χ p q * cubicContinuumWeight ν u x := cubic_cutoffWeight_eq hρ hRpos hmin hν' x
    by_cases hχ : χ p q = 0
    · rw [hG, hχ, zero_mul, zero_mul, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (h₀ p q)
    have hMax : cubicMomentumMax x < 2 * R :=
      lt_of_not_ge fun h => hχ (cubic_momentum_cutoff_zero hρ hRpos x (Or.inl h))
    have hMin : ρ < cubicMomentumMin x :=
      lt_of_not_ge fun h => hχ (cubic_momentum_cutoff_zero hρ hRpos x (Or.inr h))
    have hx₁ := (le_max_left ‖x.1‖ _).trans hMax.le
    have hx₂ := ((le_max_left ‖x.2‖ _).trans (le_max_right ‖x.1‖ _)).trans hMax.le
    have hx₃ := ((le_max_right ‖x.2‖ _).trans (le_max_right ‖x.1‖ _)).trans hMax.le
    have hy₁ := hMin.trans_le (min_le_left ‖x.1‖ _)
    have hy₂ := hMin.trans_le ((min_le_right ‖x.1‖ _).trans (min_le_left ‖x.2‖ _))
    have hy₃ := hMin.trans_le ((min_le_right ‖x.1‖ _).trans (min_le_right ‖x.2‖ _))
    have hthird := cubic_centered_neg_add p q (hx₁.trans hR₁) (hx₂.trans hR₁)
    let w (k : TorusSite N) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (cubicCenteredMomentum k)
    have H (k : TorusSite N) (hl : ρ < ‖w k‖) (hh : ‖w k‖ ≤ 2 * R) :
        |(cubicReferenceSymbol (b := b) m ν t k)⁻¹ - ν * ‖w k‖ ^ 2| ≤ e * (ν * ‖w k‖ ^ 2) := by
      have hw : ‖w k‖ ^ 2 = ∑ i, (cubicCenteredMomentum k i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_congr rfl fun i _ => by
          change ‖cubicCenteredMomentum k i‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs]
      have h := hprec b hb ho N m ν hν t ht k (fun i => by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (w k) i).trans (hh.trans hR₁))
      rw [← hw] at h
      have hRp := pow_le_pow_left₀ (norm_nonneg _) hh 2
      have hL := pow_le_pow_left₀ hρ.le hl.le 2
      have hc₁ := (mul_le_mul_of_nonneg_left hRp hB.le).trans hReg
      have hc₂ := htReg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL he.le) (by norm_num))
      have hc₃ := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg ‖w k‖)
      refine h.trans ((mul_le_mul_of_nonneg_right (le_max_left B₀ P) (add_nonneg (sq_nonneg _) ht.1.le)).trans ?_)
      have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν.1 (sq_nonneg ‖w k‖)) he.le
      nlinarith only [hc₂, hc₃, hv]
    have hr : ‖w r‖ = ‖x.1 + x.2‖ := by change ‖w (-p - q)‖ = _; rw [show w (-p - q) = _ from hthird, norm_neg]
    have hM := cubic_referenceMultiplier_near_one hb m hc hK.le ht.1.le hrow hJ p q r (by dsimp [r]; abel)
    have hM₀ : |‖cubicReferenceMultiplier b m N ν t (p, q, r)‖ - 1| ≤ e := by
      have he₀ := abs_norm_sub_norm_le (cubicReferenceMultiplier b m N ν t (p, q, r)) (1 : ℂ)
      rw [norm_one] at he₀
      refine he₀.trans (hM.trans ?_)
      have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have ht₀ := add_le_add (add_le_add (cubic_centered_norm_bounds p).1 (cubic_centered_norm_bounds q).1)
        (cubic_centered_norm_bounds r).1
      change _ ≤ ‖x.1‖ + ‖x.2‖ + ‖w r‖ at ht₀
      rw [hr] at ht₀
      have hMp : 2 * Real.pi * ((cubicGridRadius p : ℝ) + cubicGridRadius q + cubicGridRadius r) / N ≤ 6 * R := by
        rw [mul_add, mul_add, add_div, add_div]
        linarith only [ht₀, hx₁, hx₂, hx₃]
      change P * _ + 8 * t ≤ e
      exact (add_le_add ((mul_le_mul_of_nonneg_left hMp hP).trans
        (mul_le_mul_of_nonneg_right (le_max_right B₀ P) (by positivity))) (le_rfl (a := 8 * t))).trans hMult
    have hpos (k : TorusSite N) (hk : ρ < ‖w k‖) : 0 < ν * ‖w k‖ ^ 2 :=
      mul_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1) (pow_pos (hρ.trans hk) _)
    have he₁' := H p hy₁ hx₁
    have he₂' := H q hy₂ hx₂
    have he₃' := H r (hr.symm ▸ hy₃) (hr.symm ▸ hx₃)
    have hh := cubic_momentum_relative_error hu he.le he₁
      (hpos p hy₁) (hpos q hy₂) (hpos r (hr.symm ▸ hy₃)) he₁' he₂' he₃' hM₀
    rw [hr] at hh
    have hh' : |F p q - cubicContinuumWeight ν u x| ≤ 136 * e * F p q := by
      have hs (a b : ℝ) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
      simpa only [F, cubicReferenceIntegrand, cubicContinuumWeight, cubicGridWeight, div_eq_mul_inv,
        hs, inv_inv, mul_assoc, r, x, w, cubicCenteredPair] using hh
    rw [hG, ← mul_sub, abs_mul, abs_of_nonneg (cubic_momentum_cutoff_range ρ R x).1]
    exact (mul_le_mul_of_nonneg_left hh' (cubic_momentum_cutoff_range ρ R x).1).trans
      (mul_le_of_le_one_left (mul_nonneg (by positivity) (h₀ p q)) (cubic_momentum_cutoff_range ρ R x).2)
  change |(∑ p, ∑ q, χ p q * F p q) / _ - (∑ p, ∑ q, G p q) / _| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 8), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => hpt p q))

end Phi44.Proofs
