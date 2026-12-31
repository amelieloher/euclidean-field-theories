module

public import Phi44.Proofs.S12.Metric.MeanBilinear
public import Phi44.Proofs.S12.Metric.MeanDecay
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# Entry control from the propagated form bound

The Laplacian is bounded by 16 on the four-dimensional nearest
neighbor torus. The quadratic-form upper bound in (e.Qhyp), together
with positivity, therefore gives the uniform entry estimate used in
paper lines 3939 and 4015.
-/

open Matrix Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The energy of the negative four-dimensional lattice Laplacian
is at most sixteen times the squared Euclidean norm. -/
public theorem metric_laplacian_upper (v : TorusField N) :
    v ⬝ᵥ (-laplacian N *ᵥ v) ≤ 16 * ∑ x, v x ^ 2 := by
  rw [convex_laplacian_energy]
  have h (k : Fin 4) : (∑ x, (v (x + unitSite k) - v x) ^ 2) ≤ 4 * ∑ x, v x ^ 2 := by
    have hs : (∑ x, v (x + unitSite k) ^ 2) = ∑ x, v x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => v x ^ 2)
    calc
      _ ≤ ∑ x, 2 * (v (x + unitSite k) ^ 2 + v x ^ 2) :=
        sum_le_sum fun x _ => by nlinarith only [sq_nonneg (v (x + unitSite k) + v x)]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hs]; ring
  calc
    _ ≤ ∑ _ : Fin 4, 4 * ∑ x, v x ^ 2 := sum_le_sum fun k _ => h k
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- An admissible upper form comparison controls every entry, through
the quadratic-to-bilinear estimate. -/
public theorem metric_mean_form_entry (P : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hSymm : P.IsSymm) (hPos : FormLE 0 P)
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hP : FormLE P (A • (1 + b • (-laplacian N))))
    (x y : TorusSite N) :
    |P x y| ≤ A * (1 + 16 * b) := by
  have hh (v : TorusField N) : |v ⬝ᵥ (P *ᵥ v)| ≤ (A * (1 + 16 * b)) * ∑ a, v a ^ 2 := by
    have hz := hPos v
    rw [zero_mulVec, dotProduct_zero] at hz
    rw [abs_of_nonneg hz]
    have hu := hP v
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul] at hu
    have hv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp only [dotProduct, sq]
    rw [hv] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (∑ x, v x ^ 2))
      (mul_le_mul_of_nonneg_left (metric_laplacian_upper v) hb)) hA).trans_eq (by ring))
  have h := metric_bilinear_of_quadratic P hSymm (show 0 ≤ A * (1 + 16 * b) by positivity) hh
    (Pi.single x 1) (Pi.single y 1)
  have he (z : TorusSite N) : (∑ a, ((Pi.single z (1 : ℝ) : TorusField N) a) ^ 2) = 1 := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro a _ ha
      simp only [Pi.single_apply, ite_eq_right ha, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · simp
  simpa only [he, Real.sqrt_one, mul_one, single_dotProduct, Matrix.mulVec,
    dotProduct_single_one, one_mul] using h

/-- The stronger preliminary decay from (3939) interpolates with the
uniform form bound to recover the induction rate and prefactor. -/
public theorem metric_mean_form_decay (P : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hSymm : P.IsSymm) (hPos : FormLE 0 P)
    {A b B C r : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hP : FormLE P (A • (1 + b • (-laplacian N))))
    (hBC : B * (A * (1 + 16 * b)) ≤ C)
    (hD : ∀ x y, |P x y| ≤ B * C * exp (-(r / 2) * torusDist x y)) :
    ∀ x y, |P x y| ≤ C * exp (-(r / 4) * torusDist x y) :=
  fun x y => metric_mean_decay_interpolate hC hBC (hD x y)
    (metric_mean_form_entry P hSymm hPos hA hb hP x y)

end Phi44.Proofs
