module

public import SigmaModel.Proofs.Drift.FiniteSide.Average

/-!
# Two displacement letters in `DriftFiniteSide`

For the degree-two terms at L2666, expanding the two differences gives
the polarization of the squared torus displacement in L334–L337.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The coefficients of the angle difference from `o` to `o + r`. -/
@[expose] noncomputable def relativeBasis (o r x : G) : ℝ :=
  (Pi.single (o + r) 1 : G → ℝ) x - (Pi.single o 1 : G → ℝ) x

private theorem relativeBasis_sum (f : G → ℝ) (o r : G) :
    ∑ x, relativeBasis o r x * f x = f (o + r) - f o := by
  simp [relativeBasis, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]

theorem relativeBasis_pair (d2 : G → ℝ) (o r s : G) :
    (∑ x, ∑ y, d2 (y - x) * (relativeBasis o r x * relativeBasis o s y)) =
      d2 (s - r) - d2 (-r) - (d2 s - d2 0) := by
  have h (x : G) :
      (∑ y, d2 (y - x) * (relativeBasis o r x * relativeBasis o s y)) =
        relativeBasis o r x * (d2 (o + s - x) - d2 (o - x)) := by
    simp_rw [show ∀ y, d2 (y - x) * (relativeBasis o r x * relativeBasis o s y) =
      relativeBasis o r x * (relativeBasis o s y * d2 (y - x)) from fun y => by ring]
    rw [← Finset.mul_sum, relativeBasis_sum]
  simp_rw [h]
  rw [relativeBasis_sum]
  congr 2
  · congr 1
    abel
  · congr 1
    abel
  · congr 1
    abel
  · congr 1
    abel

theorem relativeBasis_response (d2 : G → ℝ) (hzero : d2 0 = 0)
    (hsym : ∀ x, d2 (-x) = d2 x) (o r s : G) :
    averageResponse d2 (fun x y =>
      relativeBasis o r x * relativeBasis o s y + relativeBasis o s x * relativeBasis o r y) =
      (d2 r + d2 s - d2 (s - r)) / (2 * Fintype.card G) := by
  unfold averageResponse
  simp only [mul_add, Finset.sum_add_distrib, relativeBasis_pair, hzero, sub_zero, hsym,
    show d2 (r - s) = d2 (s - r) by rw [← neg_sub s r, hsym]]
  ring

end SigmaModel.DriftFiniteSide
