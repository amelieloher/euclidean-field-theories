module

public import SigmaModel.Statements.Drift.Map

/-!
# Inverse kernels acting on real Bloch waves

The alias trial in L2317–L2320 and the prediction in L2334 are bounded
functions at real momenta. Absolute row sums justify the inverse identity.
-/

public section

namespace SigmaModel.DriftSchur

variable {ι : Type}

private theorem bounded_mul_summable {a u : ι → ℂ} {M : ℝ}
    (ha : Summable (fun x => ‖a x‖)) (hu : ∀ x, ‖u x‖ ≤ M) :
    Summable (fun x => ‖a x * u x‖) :=
  (ha.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)

theorem inverseActsOnBounded [DecidableEq ι] (C K : ι → ι → ℂ) (D : ℝ)
    (hsC : ∀ x, Summable (fun y => ‖C x y‖)) (hsK : ∀ x, Summable (fun y => ‖K x y‖))
    (hD : ∀ x, (∑' y, ‖K x y‖) ≤ D)
    (hCK : ∀ x z, (∑' y, C x y * K y z) = if x = z then 1 else 0)
    (u : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (hu : ∀ x, ‖u x‖ ≤ M) (x : ι) :
    (∑' y, C x y * ∑' z, K y z * u z) = u x := by
  let f (y z : ι) := C x y * (K y z * u z)
  have hsF (y : ι) : Summable (fun z => ‖f y z‖) := by
    simp only [f, norm_mul (C x y)]
    exact (bounded_mul_summable (hsK y) hu).mul_left _
  have hF : Summable (fun t : ι × ι => ‖f t.1 t.2‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hsF, ?_⟩
    refine ((hsC x).mul_right (D * M)).of_nonneg_of_le
      (fun y => tsum_nonneg fun _ => norm_nonneg _) fun y => ?_
    simp only [f, norm_mul (C x y), tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := bounded_mul_summable (hsK y) hu
    calc
      _ ≤ ∑' z, ‖K y z‖ * M := h.tsum_le_tsum
        (fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu z) (norm_nonneg _))
        ((hsK y).mul_right M)
      _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hD y) hM
  have hF' : Summable (fun t : ι × ι => f t.1 t.2) := hF.of_norm
  have hcomm : (∑' y, ∑' z, f y z) = (∑' z, ∑' y, f y z) :=
    (Summable.tsum_comm (f := f) hF').symm
  have hleft : (∑' y, C x y * ∑' z, K y z * u z) = ∑' y, ∑' z, f y z :=
    tsum_congr fun _ => tsum_mul_left.symm
  have hright (z : ι) : (∑' y, f y z) = (if x = z then 1 else 0) * u z := by
    simp only [f, ← mul_assoc, tsum_mul_right, hCK]
  rw [hleft, hcomm, tsum_congr hright]
  rw [tsum_eq_single x]
  · simp
  · intro z hz
    simp [Ne.symm hz]

end SigmaModel.DriftSchur
