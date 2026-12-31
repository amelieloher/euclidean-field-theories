module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import Mathlib.Algebra.Order.Chebyshev

/-! The rotation frame and boundary degree estimate in L7431–L7435. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.WaveMoved

open Bg

/-- The real rotation frame is contractive also on complex vectors. -/
theorem complex_frame_bound {n : ℕ} (q : Sph n) (v : EuclideanSpace ℂ (Fin n)) :
    ∑ τ : RotPlane n, ‖∑ i, (planeGenerator τ q i : ℂ) * v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h (a : Fin n → ℝ) :
      ∑ τ : RotPlane n, (∑ i, planeGenerator τ q i * a i) ^ 2 =
        ∑ i, a i ^ 2 - (∑ i, q.val i * a i) ^ 2 := by
    let A : Amb n := WithLp.toLp 2 a
    have hdot (b : Amb n) : inner ℝ b A = ∑ i, b i * a i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, A]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have he := congrArg (fun b : Amb n => inner ℝ b A)
      ((SphereCalculus.proof.{0} n q).1 A)
    rw [sum_inner, spinProj, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2] at he
    simp only [real_inner_smul_left] at he
    simp only [hdot, ← pow_two, A, Real.norm_eq_abs, sq_abs] at he
    exact he
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [Finset.sum_add_distrib]
  simp only [← pow_two, h, PiLp.norm_sq_eq_of_L2, Complex.sq_norm, Complex.normSq_apply]
  rw [Finset.sum_add_distrib]
  simp only [pow_two]
  linarith [sq_nonneg (∑ i, q.val i * (v i).re), sq_nonneg (∑ i, q.val i * (v i).im)]


/-- The four oriented nearest-neighbour offsets, used at either end of a crossing bond. -/
@[expose] def neighbour {t w : ℕ} (y : Site t w) (k : Fin 2 × Bool) : Site t w :=
  if k.2 then y + step t w k.1 else y - step t w k.1

theorem neighbour_injective {t w : ℕ} (k : Fin 2 × Bool) :
    Function.Injective (fun y : Site t w => neighbour y k) := by
  intro x y h
  cases h' : k.2 <;> simp [neighbour, h'] at h <;> exact h

theorem neighbour_dist {t w : ℕ} (y : Site t w) (k : Fin 2 × Bool) :
    siteDist (neighbour y k) y ≤ 1 := by
  cases h : k.2
  · have hs := PathGeometry.dist_step_le (y - step t w k.1, k.1)
    simpa [neighbour, h] using hs
  · simp only [neighbour, h]
    rw [PathGeometry.dist_comm]
    exact PathGeometry.dist_step_le (y, k.1)

/-- For the sum of the incident vectors over the interior, the two degree bounds cost
a factor sixteen. This permits repeated offsets on degenerate periods as well. -/
theorem boundary_frame_bound {n t w : ℕ} (I N : Finset (Site t w))
    (hN : ∀ y ∈ N, y ∉ I) (q : Config (Site t w) n)
    (v : Site t w → EuclideanSpace ℂ (Fin n)) :
    ∑ y ∈ N, ∑ τ : RotPlane n,
        ‖∑ i, (planeGenerator τ (q y) i : ℂ) *
          (∑ k : Fin 2 × Bool, if neighbour y k ∈ I then v (neighbour y k) else 0) i‖ ^ 2 ≤
      16 * ∑ x ∈ I, ‖rangeInner I x • v x‖ ^ 2 := by
  classical
  let a (y : Site t w) (k : Fin 2 × Bool) :=
    if neighbour y k ∈ I then v (neighbour y k) else 0
  have ha (y : Site t w) : ‖∑ k, a y k‖ ^ 2 ≤ 4 * ∑ k, ‖a y k‖ ^ 2 := by
    calc
      _ ≤ (∑ k, ‖a y k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun k => ‖a y k‖))
  have hk (k : Fin 2 × Bool) :
      ∑ y ∈ N, ‖a y k‖ ^ 2 ≤ ∑ x ∈ I, ‖rangeInner I x • v x‖ ^ 2 := by
    let J := N.filter (fun y => neighbour y k ∈ I)
    have hJI : J.image (fun y => neighbour y k) ⊆ I := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    have hInner (y : Site t w) (hy : y ∈ J) : rangeInner I (neighbour y k) = 1 := by
      obtain ⟨hyN, hyI⟩ := Finset.mem_filter.mp hy
      have hdist : siteDist (neighbour y k) y = 1 := by
        have hle := neighbour_dist y k
        have hne : siteDist (neighbour y k) y ≠ 0 := by
          intro hh
          exact hN y hyN ((PathGeometry.dist_zero_iff _ _).mp hh ▸ hyI)
        omega
      exact ite_eq_left ⟨hyI, y, hN y hyN, hdist⟩
    calc
      _ = ∑ y ∈ J, ‖v (neighbour y k)‖ ^ 2 := by
        dsimp only [J]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : neighbour y k ∈ I <;> simp [a, hy]
      _ = ∑ x ∈ J.image (fun y => neighbour y k), ‖rangeInner I x • v x‖ ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => neighbour_injective k h)]
        apply Finset.sum_congr rfl
        intro y hy
        rw [hInner y hy, one_smul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hJI (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ y ∈ N, ‖∑ k, a y k‖ ^ 2 :=
      Finset.sum_le_sum fun y _ => complex_frame_bound (q y) _
    _ ≤ ∑ y ∈ N, 4 * ∑ k, ‖a y k‖ ^ 2 := Finset.sum_le_sum fun y _ => ha y
    _ = 4 * ∑ k : Fin 2 × Bool, ∑ y ∈ N, ‖a y k‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ _k : Fin 2 × Bool, ∑ x ∈ I, ‖rangeInner I x • v x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by norm_num)
    _ = _ := by norm_num; ring

end SigmaModel.WaveMoved
