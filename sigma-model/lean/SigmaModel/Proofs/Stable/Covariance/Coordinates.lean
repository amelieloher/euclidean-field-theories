module

public import SigmaModel.Defs.Spins

/-!
# Spin-coordinate bounds for covariance comparison

For `RotorMonomialCovariance` and `RotorPolynomialReduction`, L6549–L6555.
-/

public section

namespace SigmaModel.RotorCovariance

theorem continuous_coordinate {V : Type*} {n : ℕ} (x : V) (i : Fin n) :
    Continuous (fun q : Config V n => (q x : Amb n) i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
    (continuous_subtype_val.comp (continuous_apply x))

theorem norm_coordinate_le_one {V : Type*} {n : ℕ} (q : Config V n) (x : V) (i : Fin n) :
    ‖(q x : Amb n) i‖ ≤ 1 :=
  (PiLp.norm_apply_le (q x : Amb n) i).trans_eq (mem_sphere_zero_iff_norm.mp (q x).property)

end SigmaModel.RotorCovariance
