module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The radial cutoff and finite smooth localization of the Fourier integral
(paper lines 3219–3225). -/

namespace Phi44.Proofs

open Set Metric Finset
open scoped ContDiff

/-- A smooth radial cutoff equal to one on the unit ball and zero at radii
at least the dilation factor. -/
public theorem covariance_radial_cutoff {b : ℝ} (hb : 1 < b) :
    ∃ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, euclidNorm p ≤ 1 → χ p = 1) ∧
      (∀ p, b ≤ euclidNorm p → χ p = 0) ∧
      (∀ p q, euclidNorm p = euclidNorm q → χ p = χ q) := by
  let ψ : ContDiffBump (0 : ℝ) :=
    ⟨1, b ^ 2, zero_lt_one, (by simpa only [one_pow] using pow_lt_pow_left₀ hb zero_le_one two_ne_zero)⟩
  let χ (p : Fin 4 → ℝ) := ψ (∑ i, p i ^ 2)
  have he (p : Fin 4 → ℝ) : ∑ i, p i ^ 2 = euclidNorm p ^ 2 :=
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hn (p : Fin 4 → ℝ) : 0 ≤ euclidNorm p := Real.sqrt_nonneg _
  have hs : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ => ∑ i, p i ^ 2) := by
    fun_prop
  refine ⟨χ, ψ.contDiff.comp hs, fun p => ⟨ψ.nonneg, ψ.le_one⟩, ?_, ?_, ?_⟩
  · intro p hp
    apply ψ.one_of_mem_closedBall
    change dist (∑ i, p i ^ 2) 0 ≤ 1
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)), he]
    simpa only [one_pow] using pow_le_pow_left₀ (hn _) hp 2
  · intro p hp
    apply ψ.zero_of_le_dist
    change b ^ 2 ≤ dist (∑ i, p i ^ 2) 0
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)), he]
    exact pow_le_pow_left₀ (zero_lt_one.trans hb).le hp 2
  · intro p q hpq
    change ψ (∑ i, p i ^ 2) = ψ (∑ i, q i ^ 2)
    rw [he, he, hpq]

/-- Ball cutoffs for momenta equipped with the product norm, obtained by
multiplying the real-coordinate bumps. -/
public theorem covariance_momentum_partition {K : Set (Fin 4 → ℝ)} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset K, ∃ χ : K → (Fin 4 → ℝ) → ℝ,
      (∀ x, ContDiff ℝ ∞ (χ x)) ∧ (∀ x p, 0 ≤ χ x p) ∧
      (∀ x, tsupport (χ x) ⊆ closedBall (x : Fin 4 → ℝ) r) ∧
      ∀ p ∈ K, ∑ x ∈ S, χ x p = 1 := by
  classical
  let ψ (x : K) (j : Fin 4) : ContDiffBump ((x : Fin 4 → ℝ) j) :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u (x : K) (p : Fin 4 → ℝ) := ∏ j, ψ x j (p j)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun x : K => ball (x : Fin 4 → ℝ) (r / 2))
    (fun _ => isOpen_ball) (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (half_pos hr)⟩)
  let A (p : Fin 4 → ℝ) := ∑ x ∈ S, u x p
  let α : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let D (p : Fin 4 → ℝ) := A p + α (A p)
  let χ (x : K) (p : Fin 4 → ℝ) := u x p / D p
  have hu (x : K) (p : Fin 4 → ℝ) : 0 ≤ u x p := prod_nonneg fun j _ => (ψ x j).nonneg
  have hA₀ (p : Fin 4 → ℝ) : 0 ≤ A p := sum_nonneg fun x _ => hu x p
  have hD (p : Fin 4 → ℝ) : 0 < D p := by
    by_cases h : A p = 0
    · have hα : α (A p) = 1 := α.one_of_mem_closedBall (by
        rw [h]; exact mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
      change 0 < A p + α (A p)
      rw [hα, h, zero_add]
      exact zero_lt_one
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hA₀ p) (Ne.symm h)) α.nonneg
  have hus (x : K) : ContDiff ℝ ∞ (u x) := contDiff_prod fun j _ =>
    (ψ x j).contDiff.comp ((ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff)
  have hAs : ContDiff ℝ ∞ A := ContDiff.sum fun x _ => hus x
  have hDs : ContDiff ℝ ∞ D := hAs.add (α.contDiff.comp hAs)
  refine ⟨S, χ, fun x => (hus x).div hDs (fun p => (hD p).ne'),
    fun x p => div_nonneg (hu x p) (hD p).le, ?_, ?_⟩
  · intro x
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    apply mem_closedBall.mpr
    apply (dist_pi_le_iff hr.le).mpr
    intro j
    by_contra! h
    have hz : ψ x j (p j) = 0 := (ψ x j).zero_of_le_dist h.le
    have hu' : u x p = 0 := prod_eq_zero (mem_univ j) hz
    exact hp (by change u x p / D p = 0; rw [hu', zero_div])
  · intro p hp
    obtain ⟨x, hx, hpball⟩ := mem_iUnion₂.mp (hS hp)
    have hψ : u x p = 1 := prod_eq_one fun j _ => (ψ x j).one_of_mem_closedBall
      (mem_closedBall.mpr ((dist_le_pi_dist p x j).trans (mem_ball.mp hpball).le))
    have hA : 1 ≤ A p := hψ ▸ single_le_sum (f := fun x => u x p) (fun x _ => hu x p) hx
    have hα : α (A p) = 0 := α.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hA₀ p)])
    have hDp : D p = A p := add_eq_left.mpr hα
    change (∑ x ∈ S, u x p / D p) = 1
    simp only [div_eq_mul_inv, ← sum_mul]
    change A p * (D p)⁻¹ = 1
    rw [hDp, mul_inv_cancel₀ (zero_lt_one.trans_le hA).ne']

end Phi44.Proofs
