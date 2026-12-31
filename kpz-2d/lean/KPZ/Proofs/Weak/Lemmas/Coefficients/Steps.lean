module

public import KPZ.Defs.TrialOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KPZ.Proofs.Weak.Lemmas.Coefficients.Tools
import KPZ.Proofs.Sec06.Expansion.Successive
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate

/-! Steps 1 and 2 of the proof of paper 1, Lemma 6.5 (`KPZ.Weak.coefficientsFromPolynomials`):
successive approximants are close (on the torus, then on the plane), and the remainder after
the limits is of order `u^{k+1}`. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Weak.Coefficients

open Expansion Foundations

/-- **Step 1** on the torus. Two consecutive polynomials approximate the same quantity on
`(0, h_N]`, `h_N = e^{-cN/(k+2)}`, where every value of the coupling occurs at fixed `d`
(`weakCouplingCoordinate`), so Lagrange interpolation bounds the difference of their
coefficients (`successive_coefficients`). -/
public theorem torus_cauchy (η : Mollifier) (k : ℕ) {c C₀ uStar : ℝ} (hc : 0 < c)
    (hC₀ : 1 ≤ C₀) (huStar : 0 < uStar) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) (X : ℝ → ℝ≥0∞ → ℝ → PositionMeasures n)
      (Xf : ℕ → ℝ → ℝ≥0∞ → ℕ → PositionMeasures n),
      (∀ N : ℕ, 1 ≤ N → ∀ d : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ v : ℝ,
        WeakCoupling η uStar d v → referenceCoupling η d v * N ≤ c →
        weightedVariation 1
            (X d l v - expansionPolynomial (k + 1) (referenceCoupling η d v) (Xf N d l)) ≤
          ENNReal.ofReal (C₀ * (N : ℝ) ^ C₀ *
            (referenceCoupling η d v ^ (k + 2) + Real.exp (-(c * N))))) →
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ N : ℕ, N₀ ≤ N → ∀ a ≤ k + 1,
        weightedVariation 1 (Xf (N + 1) d l a - Xf N d l a) ≤
          ENNReal.ofReal (Cs * Real.exp (-(c / (2 * (((k + 1 : ℕ) : ℝ) + 1))) * N)) := by
  obtain ⟨uI, huI, -, inv, -, -, hinv, -, -⟩ := weakCouplingCoordinate η
  obtain ⟨Cs, hCs, Ns, hsub⟩ := successive_coefficients (k + 1) hc (by linarith : (0 : ℝ) ≤ C₀)
  obtain ⟨Nw, hNw⟩ := eventually_atTop.1 (eventually_small_step
    (div_pos hc (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)) hc (lt_min huI huStar))
  refine ⟨Cs, hCs, max 1 (max Ns Nw), le_max_left _ _, ?_⟩
  intro n X Xf ha d hd hd₁ l hl hlt N hN a haK
  apply hsub (fun L => Xf L d l) N (by omega) _ a haK
  intro u hu
  have hsmall := hNw N (by omega)
  let v := inv (u / (1 + u * (Real.log (1 / d) / (2 * Real.pi))))
  obtain ⟨hw, huv⟩ := hinv d ⟨hd, hd₁⟩ u ⟨hu.1, hu.2.trans (hsmall.1.trans (min_le_left _ _))⟩
  change referenceCoupling η d v = u at huv
  have hwu : WeakCoupling η uStar d v :=
    ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole, hw.coupling_pos,
      huv.trans_le (hu.2.trans (hsmall.1.trans (min_le_right _ _)))⟩
  refine ⟨X d l v, fun L hL => ?_⟩
  have hNL : N ≤ L ∧ L ≤ N + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    omega
  have hL1 : 1 ≤ L := by omega
  have hLr : (L : ℝ) ≤ 2 + N := by
    have : (L : ℝ) ≤ N + 1 := by exact_mod_cast hNL.2
    linarith
  have huL : referenceCoupling η d v * L ≤ c := by
    rw [huv]
    exact (mul_le_mul hu.2 hLr (Nat.cast_nonneg _) (Real.exp_pos _).le).trans hsmall.2
  have h := ha L hL1 d l hl hlt v hwu huL
  rw [huv] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (L : ℝ) ^ C₀ ≤ (1 + L) ^ C₀ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by linarith)
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith))
    (add_nonneg (pow_nonneg hu.1.le _) (Real.exp_pos _).le)

/-- **Step 3**, first part: the planar approximants are Cauchy as well. Project onto a torus of
large period, compare with the torus approximants by (c), and let the period tend to infinity. -/
public theorem plane_cauchy {n k : ℕ} {C₀ Cs c₁ : ℝ} {N₀ : ℕ} (hC₀ : 1 ≤ C₀) (hCs : 0 ≤ Cs)
    (Xf : ℕ → ℝ → ℝ≥0∞ → ℕ → PositionMeasures n) (Xinf : ℕ → ℕ → PositionMeasures n)
    (hcau : ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ N : ℕ, N₀ ≤ N →
      ∀ a ≤ k + 1, weightedVariation 1 (Xf (N + 1) d l a - Xf N d l a) ≤
        ENNReal.ofReal (Cs * Real.exp (-c₁ * N)))
    (hc : ∀ N : ℕ, 1 ≤ N → ∀ a ≤ k + 1, ∀ d : ℝ, 0 < d → d ≤ Real.exp (-(C₀ * N)) →
      ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → Real.exp (C₀ * N) ≤ l.toReal →
      weightedVariation 1 (Xf N d l a - (Xinf N a).map (projectPositions l)) ≤
        ENNReal.ofReal (C₀ * Real.exp (-(N : ℝ)))) :
    ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ a ≤ k + 1,
      weightedVariation 1 (Xinf (N + 1) a - Xinf N a) ≤
        ENNReal.ofReal (Cs * Real.exp (-c₁ * N) + 2 * C₀ * Real.exp (-(N : ℝ))) := by
  intro N hN hN1 a ha
  apply le_of_tendsto (variation_map_tendsto (Xinf (N + 1) a - Xinf N a))
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp (C₀ * ((N + 1 : ℕ) : ℝ))))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hl : 1 ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hL1
  have hlt : ENNReal.ofReal L < ⊤ := ENNReal.ofReal_lt_top
  have hlr : (ENNReal.ofReal L).toReal = L := ENNReal.toReal_ofReal (by linarith)
  have hN' : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  let d := Real.exp (-(C₀ * ((N + 1 : ℕ) : ℝ)))
  have hd : 0 < d := Real.exp_pos _
  have hd₁ : d ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith)
  have hdN : d ≤ Real.exp (-(C₀ * N)) := Real.exp_le_exp.mpr (by nlinarith)
  have hlN : Real.exp (C₀ * N) ≤ (ENNReal.ofReal L).toReal := by
    rw [hlr]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans ((le_max_right _ _).trans hL)
  have hlN1 : Real.exp (C₀ * ((N + 1 : ℕ) : ℝ)) ≤ (ENNReal.ofReal L).toReal := by
    rw [hlr]
    exact (le_max_right _ _).trans hL
  rw [map_sub_projection]
  refine (variation_triangle _ (Xf (N + 1) d (ENNReal.ofReal L) a)
    (Xf N d (ENNReal.ofReal L) a) _).trans ?_
  have h1 := hc (N + 1) (by omega) a ha d hd le_rfl _ hl hlt hlN1
  rw [variation_sub_comm] at h1
  have h2 := hcau d hd hd₁ _ hl hlt N hN a ha
  have h3 := hc N hN1 a ha d hd hdN _ hl hlt hlN
  have he : Real.exp (-(((N + 1 : ℕ) : ℝ))) ≤ Real.exp (-(N : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hN')
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  have hC0 : 0 ≤ C₀ := by linarith
  rw [← ENNReal.ofReal_add (mul_nonneg hC0 (Real.exp_pos _).le)
      (mul_nonneg hCs (Real.exp_pos _).le),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC0 (Real.exp_pos _).le)
      (mul_nonneg hCs (Real.exp_pos _).le)) (mul_nonneg hC0 (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- The remainder after replacing the approximants of length `N` by their limits. -/
public theorem remainder_split {n : ℕ} (k : ℕ) (u : ℝ) (Y : PositionMeasures n)
    (P A : ℕ → PositionMeasures n) :
    Y - expansionPolynomial k u A = (Y - expansionPolynomial (k + 1) u P) +
      expansionPolynomial k u (fun a => P a - A a) + u ^ (k + 1) • P (k + 1) := by
  simp only [expansionPolynomial, Finset.sum_range_succ _ (k + 1), smul_sub,
    Finset.sum_sub_distrib]
  abel

/-- **Step 2**: the bound on the remainder. -/
public theorem remainder_le {n : ℕ} (k : ℕ) {u ε₁ ε₂ M : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hM : 0 ≤ M) (Y : PositionMeasures n)
    (P A : ℕ → PositionMeasures n)
    (h₁ : weightedVariation 1 (Y - expansionPolynomial (k + 1) u P) ≤ ENNReal.ofReal ε₁)
    (h₂ : ∀ a ≤ k, weightedVariation 1 (P a - A a) ≤ ENNReal.ofReal ε₂)
    (h₃ : weightedVariation 1 (P (k + 1)) ≤ ENNReal.ofReal M) :
    weightedVariation 1 (Y - expansionPolynomial k u A) ≤
      ENNReal.ofReal (ε₁ + (k + 1) * ε₂ + u ^ (k + 1) * M) := by
  rw [remainder_split k u Y P A]
  have hpoly : weightedVariation 1 (expansionPolynomial k u (fun a => P a - A a)) ≤
      ENNReal.ofReal ((k + 1) * ε₂) := by
    refine (weightedVariation_sum 1 _ _).trans ?_
    calc ∑ a ∈ Finset.range (k + 1), weightedVariation 1 (u ^ a • (P a - A a))
        ≤ ∑ _a ∈ Finset.range (k + 1), ENNReal.ofReal ε₂ := by
          apply Finset.sum_le_sum
          intro a ha
          rw [weightedVariation_smul]
          have hua : ENNReal.ofReal |u ^ a| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg hu a)]
            exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ hu hu₁)
          calc ENNReal.ofReal |u ^ a| * weightedVariation 1 (P a - A a)
              ≤ 1 * ENNReal.ofReal ε₂ :=
                mul_le_mul' hua (h₂ a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
            _ = _ := one_mul _
      _ = ENNReal.ofReal ((k + 1) * ε₂) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
          push_cast
          rfl
  have hlast : weightedVariation 1 (u ^ (k + 1) • P (k + 1)) ≤
      ENNReal.ofReal (u ^ (k + 1) * M) := by
    rw [weightedVariation_smul, abs_of_nonneg (pow_nonneg hu _),
      ENNReal.ofReal_mul (pow_nonneg hu _)]
    exact mul_le_mul_of_nonneg_left h₃ zero_le
  refine (weightedVariation_add 1 _ _).trans ?_
  refine (add_le_add ((weightedVariation_add 1 _ _).trans (add_le_add h₁ hpoly)) hlast).trans ?_
  rw [← ENNReal.ofReal_add hε₁ (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]

end KPZ.Weak.Coefficients
