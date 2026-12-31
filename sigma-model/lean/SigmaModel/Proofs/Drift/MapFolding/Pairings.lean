module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Connected
import SigmaModel.Proofs.Bg.Gauss2.Wick.Pairings

/-!
# Joining pairs in `DriftMapFolding`

L2300 and L2435. A connected pairing of two groups has a joining
pair. In the sextic derivative of the two quartics there can be only
one pair because only two of the eight labels can be Gaussian labels.
-/

public section

namespace SigmaModel.DriftMapFold

open Bg Finset MeasureTheory

/-- Expand a variance before applying the two-group Wick formula to each
centred monomial product. -/
theorem variance_sum {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (c : A → ℝ) (p : A → Ω → ℝ) (hp : ∀ a, Integrable (p a) μ)
    (hprod : ∀ a b, Integrable (fun x =>
      (p a x - ∫ y, p a y ∂μ) * (p b x - ∫ y, p b y ∂μ)) μ) :
    let f (x : Ω) := ∑ a, c a * p a x
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) =
      ∑ a, ∑ b, (c a * c b) * ∫ x, (p a x - ∫ y, p a y ∂μ) * (p b x - ∫ y, p b y ∂μ) ∂μ :=
  by
    classical
    intro f
    let q (a : A) (x : Ω) := p a x - ∫ y, p a y ∂μ
    have hmean : (∫ y, f y ∂μ) = ∑ a, c a * ∫ y, p a y ∂μ := by
      unfold f
      rw [integral_finsetSum _ (fun a _ => (hp a).const_mul (c a))]
      simp only [integral_const_mul]
    have hcenter (x : Ω) : f x - ∫ y, f y ∂μ = ∑ a, c a * q a x := by
      rw [hmean]
      simp only [f, q, mul_sub, Finset.sum_sub_distrib]
    let product (a b : A) (x : Ω) := (c a * c b) * (q a x * q b x)
    have hmul (a b : A) : Integrable (product a b) μ := (hprod a b).const_mul (c a * c b)
    have hsq (x : Ω) : (∑ a, c a * q a x) ^ 2 = ∑ a, ∑ b, product a b x := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold product
      ring
    simp only [hcenter, hsq]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hmul a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hmul a b)]
    simp only [product, q, integral_const_mul]

end SigmaModel.DriftMapFold
