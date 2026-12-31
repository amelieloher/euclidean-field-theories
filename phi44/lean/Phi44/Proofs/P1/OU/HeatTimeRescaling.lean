module

public import Phi44.Proofs.P1.OU.SlowHeatGenerator

/-!
# Physical and observation time for the heat pieces

Changing to physical time divides the heat rate by the time scale.
The temporal derivative and the classical generator then give the
rescaled drift in paper lines 4993–4997.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- Passing between physical and observation time keeps the heat
coefficient unchanged. -/
public theorem ou_heat_piece_rescale_time (t : ℕ → ℝ) (K : ℕ)
    {A : ℝ} (hA : A ≠ 0) (d : ℝ) (c : ℕ → ℂ) (k : ℕ) (s : ℝ) :
    ouHeatPiece (fun j => A * t j) K (d / A) c k (A * s) = ouHeatPiece t K d c k s := by
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  field_simp

omit [NeZero L] in
/-- The state observable is identical at corresponding times. -/
public theorem ou_torus_heat_observable_rescale_time
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) {A : ℝ} (hA : A ≠ 0)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F : TorusSite L → TorusField L → ℂ) (k : ℕ) (s : ℝ) (z : TorusField L) :
    ouTorusHeatObservable J K (fun j => A * t j) (fun j => d j / A) c F k (A * s, z) =
      ouTorusHeatObservable J K t d c F k (s, z) := by
  exact Finset.sum_congr rfl fun j _ => by rw [ou_heat_piece_rescale_time t K hA]

omit [NeZero L] in
/-- Multiplying the physical temporal derivative by the time scale
recovers the derivative in observation time. -/
public theorem ou_torus_heat_derivative_rescale_time
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) {A : ℝ} (hA : A ≠ 0)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F : TorusSite L → TorusField L → ℂ) (k : ℕ) (s : ℝ) (z : TorusField L) :
    (A : ℂ) * deriv (fun u =>
      ouTorusHeatObservable J K (fun j => A * t j) (fun j => d j / A) c F k (u, z)) (A * s) =
      deriv (fun u => ouTorusHeatObservable J K t d c F k (u, z)) s := by
  rw [ou_torus_heat_observable_time_deriv, ou_torus_heat_observable_time_deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ou_heat_piece_rescale_time t K hA]
  push_cast
  have ha : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  field_simp

/-- A physical time drift integral equals the integral of the rescaled
drift in observation time. -/
public theorem ou_torus_heat_drift_rescale_time
    {Ω : Type*} (X : ℝ → Ω → TorusField L) (w : Ω) (H : TorusField L → ℝ)
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) {A : ℝ} (hA : A ≠ 0)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F : TorusSite L → TorusField L → ℂ) (k : ℕ) :
    let S := ouTorusHeatObservable J K t d c F k
    let V := ouTorusHeatObservable J K (fun j => A * t j) (fun j => d j / A) c F k
    (∫ u in A * t k..A * t (k + 1),
      (deriv (fun s => V (s, X u w)) u + generator H (fun z => V (u, z)) (X u w)).re) =
    ∫ u in t k..t (k + 1),
      (deriv (fun s => S (s, X (A * u) w)) u +
        (A : ℂ) * generator H (fun z => S (u, z)) (X (A * u) w)).re := by
  intro S V
  let f := fun u => (deriv (fun s => V (s, X u w)) u + generator H (fun z => V (u, z)) (X u w)).re
  change (∫ u in A * t k..A * t (k + 1), f u) = _
  rw [← intervalIntegral.smul_integral_comp_mul_left f A, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  have he : (fun z => V (A * u, z)) = fun z => S (u, z) :=
    funext (ou_torus_heat_observable_rescale_time J K t hA d c F k u)
  have hd := ou_torus_heat_derivative_rescale_time J K t hA d c F k u (X (A * u) w)
  change A * (deriv (fun s => V (s, X (A * u) w)) (A * u) +
    generator H (fun z => V (A * u, z)) (X (A * u) w)).re =
    (deriv (fun s => S (s, X (A * u) w)) u +
      (A : ℂ) * generator H (fun z => S (u, z)) (X (A * u) w)).re
  change (A : ℂ) * deriv (fun s => V (s, X (A * u) w)) (A * u) =
    deriv (fun s => S (s, X (A * u) w)) u at hd
  rw [he, ← hd, ← mul_add, Complex.re_ofReal_mul]

/-- A physical bracket integral equals the integral of the scaled
gradient square in observation time. -/
public theorem ou_torus_heat_bracket_rescale_time
    {Ω : Type*} (X : ℝ → Ω → TorusField L) (w : Ω)
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) {A : ℝ} (hA : A ≠ 0)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F : TorusSite L → TorusField L → ℂ) (k : ℕ) :
    let S := ouTorusHeatObservable J K t d c F k
    let V := ouTorusHeatObservable J K (fun j => A * t j) (fun j => d j / A) c F k
    (∫ u in A * t k..A * t (k + 1), ∑ i, (partialAt (fun z => V (u, z)) i (X u w)).re ^ 2) =
      ∫ u in t k..t (k + 1), A * ∑ i, (partialAt (fun z => S (u, z)) i (X (A * u) w)).re ^ 2 := by
  intro S V
  let f := fun u => ∑ i, (partialAt (fun z => V (u, z)) i (X u w)).re ^ 2
  change (∫ u in A * t k..A * t (k + 1), f u) = _
  rw [← intervalIntegral.smul_integral_comp_mul_left f A, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  have he : (fun z => V (A * u, z)) = fun z => S (u, z) :=
    funext (ou_torus_heat_observable_rescale_time J K t hA d c F k u)
  change A * (∑ i, (partialAt (fun z => V (A * u, z)) i (X (A * u) w)).re ^ 2) = _
  rw [he]

end Phi44.Proofs
