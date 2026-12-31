module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S7.Capacity.Weighted

/-!
# Contraction of exponential envelopes

Finite sums separate the contracted indices before the sum over block centers.
-/

open Matrix MeasureTheory Finset

namespace Phi44.Proofs.JContract

open scoped Matrix

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Exponential distance kernel. -/
@[expose] public noncomputable def decay {n : ℕ} (a : ℝ) (x y : TorusSite n) :=
  Real.exp (-a * torusDist x y)

public theorem decay_pos {n : ℕ} (a : ℝ) (x y : TorusSite n) : 0 < decay a x y :=
  Real.exp_pos _

public theorem decay_mono {n : ℕ} {a s : ℝ} (h : a ≤ s) (x y : TorusSite n) :
    decay s x y ≤ decay a x y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.sqrt_nonneg _))

private theorem decay_triangle (s : ℝ) (hs : 0 ≤ s) (x u y : TorusSite (b * N)) :
    decay s x u * decay s u y ≤ decay s x y := by
  rw [decay, decay, decay, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [mul_add] using mul_le_mul_of_nonpos_left (capacity_dist_triangle x u y) (neg_nonpos.mpr hs)

public theorem entrySum (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {r a s M L : ℝ} (hs : 0 ≤ s)
    (hJ : ∀ u y, |J u y| ≤ M * decay a u (scaleSite b y))
    (hMass : ∀ (x : TorusSite (b * N)) (y : TorusSite N), ∑ u : TorusSite (b * N), decay (r - s) x u * decay (a - s) u (scaleSite b y) ≤ L)
    (hM : 0 ≤ M) (x : TorusSite (b * N)) (y : TorusSite N) :
    ∑ u, decay r x u * |J u y| ≤ (M * L) * decay s x (scaleSite b y) := by
  have he {n : ℕ} (v w : TorusSite n) (p : ℝ) :
      decay p v w = decay s v w * decay (p - s) v w := by
    simp only [decay, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑ u, M * (decay s x (scaleSite b y) *
        (decay (r - s) x u * decay (a - s) u (scaleSite b y))) := by
      apply sum_le_sum
      intro u _
      refine (mul_le_mul_of_nonneg_left (hJ u y) (decay_pos ..).le).trans ?_
      rw [he x u r, he u (scaleSite b y) a]
      calc
        _ = M * ((decay s x u * decay s u (scaleSite b y)) *
            (decay (r - s) x u * decay (a - s) u (scaleSite b y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (decay_triangle s hs x u (scaleSite b y))
            (mul_pos (decay_pos ..) (decay_pos ..)).le) hM
    _ = M * (decay s x (scaleSite b y) *
        ∑ u, decay (r - s) x u * decay (a - s) u (scaleSite b y)) := by simp only [mul_sum]
    _ ≤ _ := by
      calc
        _ ≤ M * (decay s x (scaleSite b y) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMass x y) (decay_pos ..).le) hM
        _ = _ := by ring

/-- Finite expansion of an envelope and all its contracted legs. -/
public theorem envelopeSum {k : ℕ} (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (r : ℝ) (ys : Fin k → TorusSite N) (W : TorusSite (b * N) → ℝ) :
    (∑ xs : Fin k → TorusSite (b * N),
      (∑ x, (∏ i, decay r x (xs i)) * W x) * ∏ i, |J (xs i) (ys i)|) =
      ∑ x, (∏ i, ∑ u, decay r x u * |J u (ys i)|) * W x := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum, sum_mul]
  exact sum_congr rfl fun xs _ => by rw [prod_mul_distrib]; ring

/-- Integration of a dominated finite contraction, with integrability of each entry. -/
public theorem integrateEnvelope {k : ℕ} (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (r a ε : ℝ) (μ : Measure (TorusField (b * N)))
    (F : TorusField (b * N) → (Fin k → TorusSite (b * N)) → ℝ)
    (hF : ∀ xs, Measurable fun φ => F φ xs)
    (hbound : ∀ φ xs, |F φ xs| ≤ ε * envGrowth r 1 xs (a • φ))
    (hi : ∀ u, Integrable (fun φ => Real.exp |(a • φ) u|) μ)
    (ys : Fin k → TorusSite N) :
    Integrable (fun φ => contract (fun _ => J) (F φ) ys) μ ∧
    |∫ φ, contract (fun _ => J) (F φ) ys ∂μ| ≤
      ε * ∑ x, (∏ i, ∑ u, decay r x u * |J u (ys i)|) *
        ∑ u, decay r x u * ∫ φ, Real.exp |(a • φ) u| ∂μ := by
  classical
  let W (x : TorusSite (b * N)) (φ : TorusField (b * N)) :=
    ∑ u, decay r x u * Real.exp |(a • φ) u|
  have hW (x) : Integrable (W x) μ :=
    integrable_finsetSum _ fun u _ => (hi u).const_mul _
  have henv (φ : TorusField (b * N)) (xs : Fin k → TorusSite (b * N)) :
      envGrowth r 1 xs (a • φ) = ∑ x, (∏ i, decay r x (xs i)) * W x φ := by
    simp only [envGrowth, Pi.one_apply, one_mul, W, decay, Real.exp_add, ← Real.exp_sum,
      ← mul_sum]
  let R (xs : Fin k → TorusSite (b * N)) (φ : TorusField (b * N)) :=
    ε * ∑ x, (∏ i, decay r x (xs i)) * W x φ
  have hR (xs) : Integrable (R xs) μ :=
    (integrable_finsetSum _ fun x _ => (hW x).const_mul _).const_mul _
  have hFabs (xs) : Integrable (fun φ => F φ xs) μ :=
    (hR xs).mono' (hF xs).aestronglyMeasurable (Filter.Eventually.of_forall fun φ => by
      simpa only [henv, Real.norm_eq_abs, R] using hbound φ xs)
  refine ⟨integrable_finsetSum _ fun xs _ => (hFabs xs).mul_const _, ?_⟩
  have hab (xs) : |∫ φ, F φ xs ∂μ| ≤ ∫ φ, R xs φ ∂μ := by
    exact abs_integral_le_integral_abs.trans
      (integral_mono (hFabs xs).abs (hR xs) fun φ => by simpa only [henv] using hbound φ xs)
  have he (xs) : (∫ φ, R xs φ ∂μ) =
      ε * ∑ x, (∏ i, decay r x (xs i)) * ∑ u, decay r x u * ∫ φ, Real.exp |(a • φ) u| ∂μ := by
    unfold R
    rw [integral_const_mul, integral_finsetSum _ (fun x _ => (hW x).const_mul _)]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [integral_const_mul]
    dsimp only [W]
    rw [integral_finsetSum _ (fun u _ => (hi u).const_mul _)]
    simp only [integral_const_mul]
  unfold contract
  rw [integral_finsetSum _ (fun xs _ => (hFabs xs).mul_const _)]
  simp only [integral_mul_const]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ xs : Fin k → TorusSite (b * N), (∫ φ, R xs φ ∂μ) * ∏ i, |J (xs i) (ys i)| := by
      apply sum_le_sum
      intro xs _
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_right (hab xs) (prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      simp only [he, mul_assoc, ← mul_sum]
      congr 1
      exact envelopeSum J r ys _

/-- The non-growing bound has the same contracted legs. -/
public theorem contractEnvelope {k : ℕ} (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (r ε : ℝ) (F : (Fin k → TorusSite (b * N)) → ℝ)
    (hbound : ∀ xs, |F xs| ≤ ε * env r 1 xs) (ys : Fin k → TorusSite N) :
    |contract (fun _ => J) F ys| ≤ ε * ∑ x, ∏ i, ∑ u, decay r x u * |J u (ys i)| := by
  unfold contract
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ xs : Fin k → TorusSite (b * N), (ε * ∑ x, (∏ i, decay r x (xs i)) * 1) * ∏ i, |J (xs i) (ys i)| := by
      apply sum_le_sum
      intro xs _
      rw [abs_mul, Finset.abs_prod]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => abs_nonneg _)
      simpa only [env, Pi.one_apply, one_mul, mul_one, decay, ← Real.exp_sum, ← mul_sum] using hbound xs
    _ = _ := by
      simp only [mul_assoc, ← mul_sum]
      congr 1
      simpa only [mul_one] using envelopeSum J r ys (fun _ => 1)

end Phi44.Proofs.JContract
