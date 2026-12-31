module

public import Phi44.Proofs.S8a.Wick.Hermite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Addition and product expectations of the Wick powers used in line 1921. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44.Proofs.StepWick

/-- At the two vertices of Lemma 8.7 no degree exceeds four. -/
public theorem hermite_shift (a b x y : ℝ) (n : ℕ) (hn : n ≤ 4) :
    hermite (a + b) n (x + y) =
      ∑ j ∈ range 5, (n.choose j : ℝ) * hermite a (n - j) x * hermite b j y := by
  interval_cases n <;>
    norm_num [Finset.sum_range_succ, Nat.choose, hermite] <;> ring

/-- Contract the common Gaussian lines between two shifted Wick powers. -/
@[expose] public noncomputable def contracted (n m : ℕ) (a b c x y : ℝ) : ℝ :=
  ∑ j ∈ range 5, (n.choose j : ℝ) * (m.choose j : ℝ) * (j.factorial : ℝ) * c ^ j *
    hermite a (n - j) x * hermite b (m - j) y

variable {I : Type*} [Fintype I] [DecidableEq I]

public theorem integral_hermite_shift_mul (C : Matrix I I ℝ) (hC : C.PosDef)
    (u v : I → ℝ) (n m : ℕ) (hn : n ≤ 4) (hm : m ≤ 4) (a b x y : ℝ) :
    (∫ z, hermite (a + pairing C u u) n (x + row u z) *
      hermite (b + pairing C v v) m (y + row v z) ∂centered C) =
      contracted n m a b (pairing C u v) x y := by
  let μ := centered C
  let U := fun k z => hermite (pairing C u u) k (row u z)
  let V := fun k z => hermite (pairing C v v) k (row v z)
  let A := fun j => (n.choose j : ℝ) * hermite a (n - j) x
  let B := fun j => (m.choose j : ℝ) * hermite b (m - j) y
  have hi (j k : ℕ) : Integrable (fun z => (A j * B k) * (U j z * V k z)) μ :=
    ((hermite_memLp (fun p hp => IsGaussian.memLp_dual μ (row u) p hp) _ j 2 (by simp)).integrable_mul
      (hermite_memLp (fun p hp => IsGaussian.memLp_dual μ (row v) p hp) _ k 2 (by simp))).const_mul _
  have he (z : I → ℝ) :
      hermite (a + pairing C u u) n (x + row u z) *
        hermite (b + pairing C v v) m (y + row v z) =
      ∑ j ∈ range 5, ∑ k ∈ range 5, (A j * B k) * (U j z * V k z) := by
    rw [hermite_shift _ _ _ _ n hn, hermite_shift _ _ _ _ m hm, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by dsimp [A, B, U, V]; ring
  simp only [he]
  change (∫ z, ∑ j ∈ range 5, ∑ k ∈ range 5, (A j * B k) * (U j z * V k z) ∂μ) = _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hi j k)]
  have hs (j : ℕ) : (∫ z, ∑ k ∈ range 5, (A j * B k) * (U j z * V k z) ∂μ) =
      ∑ k ∈ range 5, (A j * B k) * (∫ z, U j z * V k z ∂μ) := by
    rw [integral_finsetSum _ (fun k _ => hi j k)]
    simp only [integral_const_mul]
  simp only [hs]
  unfold contracted
  refine sum_congr rfl fun j hj => ?_
  have hinner (k : ℕ) : (∫ z, U j z * V k z ∂μ) =
      if j = k then (j.factorial : ℝ) * pairing C u v ^ j else 0 :=
    hermite_inner C hC u v j k
  simp only [hinner]
  rw [sum_eq_single_of_mem j hj (fun k _ hk => by simp [Ne.symm hk])]
  simp only [ite_true, A, B]
  ring

public theorem integral_hermite_shift (C : Matrix I I ℝ) (hC : C.PosDef)
    (u : I → ℝ) (n : ℕ) (hn : n ≤ 4) (a x : ℝ) :
    (∫ z, hermite (a + pairing C u u) n (x + row u z) ∂centered C) = hermite a n x := by
  have h := integral_hermite_shift_mul C hC u u n 0 hn (by decide) a 0 x 0
  simp only [hermite, mul_one] at h
  rw [h, contracted, sum_eq_single_of_mem 0 (by decide)]
  · simp [hermite]
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), Nat.cast_zero, mul_zero, zero_mul,
      zero_mul, zero_mul, zero_mul]

end Phi44.Proofs.StepWick
