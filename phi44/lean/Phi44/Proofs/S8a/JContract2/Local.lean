module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S8a.JContract.Profile
import Phi44.Proofs.S7.Capacity.Paths
import Phi44.Proofs.S7.Ref.TorusDistance

/-!
# Local estimates for a two-index contraction

The subtraction at the first index, from paper line 1983, and the direct
exponential estimate from line 1995.
-/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs.JContract2

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem row_total
    (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hF : MatrixTranslationInvariant F) (h0 : matrixTotal F = 0)
    (u : TorusSite (b * N)) : ∑ v, F u v = 0 := by
  rw [← Fintype.sum_equiv (Equiv.addRight u) (fun v => F u (v + u)) (F u) (fun _ => rfl)]
  calc
    _ = matrixTotal F := by
      apply sum_congr rfl
      intro v _
      simpa only [zero_add] using hF u 0 v
    _ = 0 := h0

private theorem gradient_difference
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {s H : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H)
    (hgrad : ∀ u y k, |J (u + unitSite k) y - J u y| ≤
      H * Real.exp (-s * torusDist u (scaleSite b y)))
    (u v : TorusSite (b * N)) (y : TorusSite N) :
    |J v y - J u y| ≤ (2 * torusDist u v * H) *
      Real.exp (2 * s * torusDist u v) * Real.exp (-s * torusDist u (scaleSite b y)) := by
  let E := Real.exp (2 * s * torusDist u v) * Real.exp (-s * torusDist u (scaleSite b y))
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hstep (w) (hw : torusDist1 u w ≤ torusDist1 u v) (k) :
      |J (w + unitSite k) y - J w y| ≤ H * E := by
    refine (hgrad w y k).trans (mul_le_mul_of_nonneg_left ?_ hH)
    rw [show E = _ from (Real.exp_add _ _).symm, Real.exp_le_exp]
    have hd := (torusDist_le_dist1 u w).trans
      ((Nat.cast_le.mpr hw).trans (torusDist1_le_two_dist u v))
    have ht := capacity_dist_triangle u w (scaleSite b y)
    linarith only [mul_le_mul_of_nonneg_left hd hs, mul_le_mul_of_nonneg_left ht hs]
  have hp := capacity_abs_sub_torus_path (fun w => J w y) u v hstep
  exact (hp.trans (mul_le_mul_of_nonneg_right (torusDist1_le_two_dist u v)
    (mul_nonneg hH he))).trans_eq (by dsimp only [E]; ring)

private theorem sandwich_subtract
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hF : MatrixTranslationInvariant F) (h0 : matrixTotal F = 0)
    (x y : TorusSite N) :
    (Jᵀ * F * J) x y =
      ∑ u, J u x * ∑ v, F u v * (J v y - J u y) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  apply sum_congr rfl
  intro u _
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  congr 1
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, row_total F hF h0 u, zero_mul, sub_zero]

private theorem weighted_difference
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {s r H : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hsr : 4 * s ≤ r) (hH : 0 ≤ H)
    (hgrad : ∀ u y k, |J (u + unitSite k) y - J u y| ≤
      H * Real.exp (-s * torusDist u (scaleSite b y)))
    (u v : TorusSite (b * N)) (y : TorusSite N) :
    |J v y - J u y| ≤ Real.exp (r * torusDist u v) *
      (4 / r * H * Real.exp (-s * torusDist u (scaleSite b y))) := by
  refine (gradient_difference J hs hH hgrad u v y).trans ?_
  let d := torusDist u v
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hx : 2 * d ≤ (4 / r) * Real.exp ((r / 2) * d) := by
    have hh := Real.add_one_le_exp ((r / 2) * d)
    calc
      2 * d ≤ (4 / r) * ((r / 2) * d) := by field_simp; ring_nf; exact le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)
  have he : Real.exp ((r / 2) * d) * Real.exp (2 * s * d) ≤ Real.exp (r * d) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hsr hd]
  change 2 * d * H * Real.exp (2 * s * d) * _ ≤ _
  calc
    _ ≤ (4 / r) * Real.exp ((r / 2) * d) * H * Real.exp (2 * s * d) * _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx hH) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = (4 / r * H * Real.exp (-s * torusDist u (scaleSite b y))) *
        (Real.exp ((r / 2) * d) * Real.exp (2 * s * d)) := by ring
    _ ≤ _ := by
      rw [mul_comm (Real.exp (r * d))]
      exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem weighted_entry
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {s r M : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M)
    (hJ : ∀ u y, |J u y| ≤ M * Real.exp (-s * torusDist u (scaleSite b y)))
    (u v : TorusSite (b * N)) (y : TorusSite N) :
    |J v y| ≤ Real.exp (r * torusDist u v) *
      (M * Real.exp (-s * torusDist u (scaleSite b y))) := by
  refine (hJ _ _).trans ?_
  rw [← mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Real.exp_le_exp]
  have ht := capacity_dist_triangle u v (scaleSite b y)
  linarith only [mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_right hsr (show 0 ≤ torusDist u v from Real.sqrt_nonneg _)]

private theorem contraction_entry
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (L : TorusSite (b * N) → TorusSite (b * N) → TorusSite N → ℝ)
    {s r M B K ε : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hJ : ∀ u y, |J u y| ≤ M * Real.exp (-s * torusDist u (scaleSite b y)))
    (hL : ∀ u v y, |L u v y| ≤ Real.exp (r * torusDist u v) *
      (B * Real.exp (-s * torusDist u (scaleSite b y))))
    (hF : ∀ u, ∑ v, Real.exp (r * torusDist u v) * |F u v| ≤ ε)
    (hmass : ∀ y : TorusSite N, ∑ u : TorusSite (b * N),
      Real.exp (-(s / 2) * torusDist u (scaleSite b y)) ≤ K * (b : ℝ)^4)
    (x y : TorusSite N) :
    |∑ u, J u x * ∑ v, F u v * L u v y| ≤
      (M * B * K * (b : ℝ)^4 * ε) * Real.exp (-(s * b / 4) * torusDist x y) := by
  have hε : 0 ≤ ε := (sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hF 0)
  have hinner (u : TorusSite (b * N)) : |∑ v, F u v * L u v y| ≤
      (B * Real.exp (-s * torusDist u (scaleSite b y))) * ε := by
    calc
      _ ≤ ∑ v, |F u v * L u v y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ v, (B * Real.exp (-s * torusDist u (scaleSite b y))) *
          (Real.exp (r * torusDist u v) * |F u v|) := by
        apply sum_le_sum
        intro v _
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hL u v y) (abs_nonneg _)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hF u) (mul_nonneg hB (Real.exp_pos _).le)
  have hdecay (u : TorusSite (b * N)) :
      Real.exp (-s * torusDist u (scaleSite b x)) *
        Real.exp (-s * torusDist u (scaleSite b y)) ≤
      Real.exp (-(s * b / 4) * torusDist x y) *
        Real.exp (-(s / 2) * torusDist u (scaleSite b x)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have ht := capacity_dist_triangle (scaleSite b x) u (scaleSite b y)
    rw [torusDist_comm (scaleSite b x) u] at ht
    have hd := (JContract.distScaleLower (b := b) x y).trans ht
    linarith only [mul_le_mul_of_nonneg_left hd hs,
      mul_nonneg hs (show 0 ≤ torusDist u (scaleSite b y) from Real.sqrt_nonneg _)]
  calc
    _ ≤ ∑ u, |J u x * ∑ v, F u v * L u v y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, (M * B * ε) * (Real.exp (-(s * b / 4) * torusDist x y) *
        Real.exp (-(s / 2) * torusDist u (scaleSite b x))) := by
      apply sum_le_sum
      intro u _
      rw [abs_mul]
      refine (mul_le_mul (hJ _ _) (hinner _) (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = (M * B * ε) * (Real.exp (-s * torusDist u (scaleSite b x)) *
            Real.exp (-s * torusDist u (scaleSite b y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdecay _) (by positivity)
    _ = ((M * B * ε) * Real.exp (-(s * b / 4) * torusDist x y)) *
        ∑ u, Real.exp (-(s / 2) * torusDist u (scaleSite b x)) := by
      simp only [← mul_assoc, ← mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hmass x)
      (by positivity)).trans_eq (by ring)

/-- Exponential entry bounds with and without the subtraction at the first index. -/
public theorem local_bounds (h1 : GaussianReference.Stmt) (h5 : ReferenceChain.compose.Stmt) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ r > (0 : ℝ),
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → 4 * (c / b) ≤ r →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m ν t, ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
        t ∈ Set.Ioc (0 : ℝ) ((b : ℝ)^2)⁻¹ →
        ∀ (ε : ℝ) (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ),
          (∀ u, ∑ v, Real.exp (r * torusDist u v) * |F u v| ≤ ε) →
          let J := refJ b m N ν t
          (∀ x y, |(Jᵀ * F * J) x y| ≤
            K * (b : ℝ)^2 * ε * Real.exp (-(c / 4) * torusDist x y)) ∧
          (MatrixTranslationInvariant F → matrixTotal F = 0 → ∀ x y, |(Jᵀ * F * J) x y| ≤
            (4 * K / r) * b * ε * Real.exp (-(c / 4) * torusDist x y)) := by
  obtain ⟨c, hc, A, hA, hp⟩ := JContract.linkProfile h1 h5
  obtain ⟨K, hK, hm⟩ := JContract.fineMass (show 0 < c / 2 by positivity)
  refine ⟨c, hc, A^2 * K, by positivity, ?_⟩
  intro r hr b _ hb ho hsr N _ hN m ν t hν ht ε F hF J
  obtain ⟨_, hJ, hgrad, _, _⟩ := hp b hb ho N hN m ν t hν ht
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hs : 0 ≤ c / (b : ℝ) := by positivity
  have hm' (y : TorusSite N) : (∑ u : TorusSite (b * N),
      Real.exp (-(c / b / 2) * torusDist u (scaleSite b y))) ≤ K * (b : ℝ)^4 := by
    simpa only [show c / b / 2 = c / 2 / b by ring] using hm b N y
  have hrate : c / (b : ℝ) * b / 4 = c / 4 := by rw [div_mul_cancel₀ _ hb₀.ne']
  constructor
  · intro x y
    have h := contraction_entry J F (fun _ v y => J v y) hs
      (show 0 ≤ A / (b : ℝ) by positivity) (show 0 ≤ A / (b : ℝ) by positivity)
      hJ (weighted_entry J hs (by linarith only [hsr, hs]) (by positivity) hJ) hF hm' x y
    rw [hrate] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    refine h.trans_eq ?_
    field_simp
  · intro htrans hzero x y
    rw [sandwich_subtract J F htrans hzero]
    have h := contraction_entry J F (fun u v y => J v y - J u y) hs
      (show 0 ≤ A / (b : ℝ) by positivity) (show 0 ≤ 4 / r * (A / (b : ℝ)^2) by positivity)
      hJ (weighted_difference J hs hr hsr (by positivity) hgrad) hF hm' x y
    rw [hrate] at h
    refine h.trans_eq ?_
    field_simp

end Phi44.Proofs.JContract2
