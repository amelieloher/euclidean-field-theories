module

public import Phi44.Proofs.P1.OU.TorusHeatRemainder
import Phi44.Proofs.S12.OneForm.Smooth

/-!
# Generator and gradients of a heat superposition

At fixed time the generator and spatial gradient act mode by mode.
The temporal derivative instead differentiates the heat coefficient.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_heat_partial_sum (J : Finset (TorusSite L)) (c : TorusSite L → ℂ)
    (F : TorusSite L → TorusField L → ℂ) (hF : ∀ j ∈ J, Differentiable ℝ (F j))
    (i : TorusSite L) (y : TorusField L) :
    partialAt (fun z => ∑ j ∈ J, c j * F j z) i y = ∑ j ∈ J, c j * partialAt (F j) i y := by
  have hh := (HasFDerivAt.fun_sum (u := J) fun j hj =>
    ((hF j hj y).hasFDerivAt.const_mul (c j))).fderiv
  unfold partialAt
  rw [hh, sum_apply]
  simp only [smul_apply, smul_eq_mul]

/-- At each time the classical gradient of the heat superposition is
the corresponding superposition of the spatial mode gradients. -/
public theorem ou_torus_heat_partial_sum
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, Differentiable ℝ (F j)) (k : ℕ) (u : ℝ) (i : TorusSite L) (y : TorusField L) :
    partialAt (fun z => ouTorusHeatObservable J K t d c F k (u, z)) i y =
      ∑ j ∈ J, ouHeatPiece t K (d j) (fun n => c n j) k u * partialAt (F j) i y :=
  ou_heat_partial_sum J (fun j => ouHeatPiece t K (d j) (fun n => c n j) k u) F hF i y

/-- At each time the generator of the heat superposition is the
corresponding superposition of the individual generators. -/
public theorem ou_torus_heat_generator_sum
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j)) (H : TorusField L → ℝ)
    (k : ℕ) (u : ℝ) (y : TorusField L) :
    generator H (fun z => ouTorusHeatObservable J K t d c F k (u, z)) y =
      ∑ j ∈ J, ouHeatPiece t K (d j) (fun n => c n j) k u * generator H (F j) y := by
  let a := fun j => ouHeatPiece t K (d j) (fun n => c n j) k u
  have hp (i : TorusSite L) : partialAt (fun z => ouTorusHeatObservable J K t d c F k (u, z)) i =
      fun z => ∑ j ∈ J, a j * partialAt (F j) i z :=
    funext fun z => ou_torus_heat_partial_sum J K t d c F
      (fun j hj => (hF j hj).differentiable (by simp)) k u i z
  have hpp (i : TorusSite L) :
      partialAt (partialAt (fun z => ouTorusHeatObservable J K t d c F k (u, z)) i) i y =
        ∑ j ∈ J, a j * partialAt (partialAt (F j) i) i y := by
    rw [hp]
    exact ou_heat_partial_sum J a (fun j => partialAt (F j) i)
      (fun j hj => (OneForm.smoothPartial (hF j hj) i).differentiable (by simp)) i y
  unfold generator
  simp_rw [hpp, hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Phi44.Proofs
