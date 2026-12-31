module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S7.Capacity.Paths

/-!
# One-link reference estimates

Specialization of the profile at adjacent levels and summation of its unit differences.
-/

open Matrix Finset

namespace Phi44.Proofs.JContract

private theorem cast_unit {n n' : ℕ} (h : n = n') (x : TorusSite n) (k : Fin 4) :
    siteCast h (x + unitSite k) = siteCast h x + unitSite k := by
  subst n'
  rfl

private theorem cast_scale {b N s : ℕ} (h : b = s) (x : TorusSite (b * N)) (y : TorusSite N) :
    torusDist (siteCast (congrArg (· * N) h) x) (scaleSite s y) =
      torusDist x (scaleSite b y) := by
  subst s
  rfl

/-- Adjacent-level entry, unit difference, row sum, and diagonal covariance estimates. -/
public theorem linkProfile (h : GaussianReference.Stmt) (hcomp : ReferenceChain.compose.Stmt) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (ν t : ℝ),
      ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
      (refCov b m (b * N) ν t).PosDef ∧
      (∀ x y, |refJ b m N ν t x y| ≤ (C / b) * Real.exp (-(c / b) * torusDist x (scaleSite b y))) ∧
      (∀ x y k, |refJ b m N ν t (x + unitSite k) y - refJ b m N ν t x y| ≤
        (C / (b : ℝ)^2) * Real.exp (-(c / b) * torusDist x (scaleSite b y))) ∧
      (∀ x, ∑ y, |refJ b m N ν t x y| ≤ C / b) ∧
      ∀ x, refGamma b m N ν t x x ≤ C := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  refine ⟨c, hc, C, hC, ?_⟩
  intro b _ hb ho N _ hN m ν t hν ht
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₂ : 0 < (b : ℝ)^2 := by positivity
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht₁ : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans ((inv_le_one₀ hb₂).mpr (one_le_pow₀ hb₁))⟩
  have ht₂ : (b : ℝ)^2 * t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hb₂ ht.1, by
      have hh := mul_le_mul_of_nonneg_left ht.2 hb₂.le
      rwa [mul_inv_cancel₀ hb₂.ne'] at hh⟩
  have hν₀ : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  obtain ⟨hFine, hGamma⟩ := h b hb ho
  have hCoarse := hFine N hN (m + 1) ν hν ((b : ℝ)^2 * t) ht₂
  have hLink := (hcomp b ho N ν t hν₀ ht.1).2.2 m
  have hP (x : TorusSite (b * N)) (y : TorusSite N) :=
    hCoarse.2.2.2.2.2.2.1 m (Nat.le_succ m)
      (siteCast (by simp) x) y
  have hrate (x : TorusSite (b * N)) (y : TorusSite N) :
      C * ((b : ℝ) ^ (m + 1 - m))⁻¹ *
        Real.exp (-c * torusDist (siteCast (by simp) x) (scaleSite (b ^ (m + 1 - m)) y) /
          (b : ℝ) ^ (m + 1 - m)) =
      (C / b) * Real.exp (-(c / b) * torusDist x (scaleSite b y)) := by
    rw [cast_scale (s := b ^ (m + 1 - m)) (by simp), show m + 1 - m = 1 by omega, pow_one, div_eq_mul_inv C]
    congr 2
    ring
  refine ⟨(hFine (b * N) (hN.mul_left b) m ν hν t ht₁).1, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hh := hP x y
    rw [hrate] at hh
    rw [hLink]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hh)
  · intro x y k
    have hh := hP x y
    rw [hrate] at hh
    rw [hLink, hLink, cast_unit]
    have hs := single_le_sum (f := fun j : Fin 4 =>
      |condMean b m (m + 1) N ν ((b : ℝ)^2 * t) (siteCast (by simp) x + unitSite j) y -
        condMean b m (m + 1) N ν ((b : ℝ)^2 * t) (siteCast (by simp) x) y|)
      (fun j _ => abs_nonneg _) (mem_univ k)
    have hsum : (b : ℝ) * (∑ j : Fin 4,
      |condMean b m (m + 1) N ν ((b : ℝ)^2 * t) (siteCast (by simp) x + unitSite j) y -
        condMean b m (m + 1) N ν ((b : ℝ)^2 * t) (siteCast (by simp) x) y|) ≤
          C / b * Real.exp (-(c / b) * torusDist x (scaleSite b y)) := by
      simp only [show m + 1 - m = 1 by omega, pow_one] at hh
      exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hh
    have hsingle := (mul_le_mul_of_nonneg_left hs hb₀.le).trans hsum
    rw [mul_comm (b : ℝ)] at hsingle
    have hh := (le_div_iff₀ hb₀).mpr hsingle
    refine hh.trans_eq ?_
    field_simp
  · intro x
    have hr := hCoarse.2.2.2.2.2.2.2.2.2.2 (by omega) x
    rwa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hb₂.ne'] at hr
  · intro x
    simpa only [distSelf, mul_zero, zero_div, Real.exp_zero, mul_one] using
      (le_abs_self _).trans (hGamma N hN m ν hν t ht₁ x x)

end Phi44.Proofs.JContract
