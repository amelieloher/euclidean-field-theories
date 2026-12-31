module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import Mathlib.Tactic.Ring

/-! The gradient-square energy in phi44.tex, lines 76–79 and 2701–2703,
written in single-site and bond form. -/

public noncomputable section

open scoped Classical

namespace Phi44.Proofs.GPPSExpand

open GPPS

/-- The sum of products on interior nearest-neighbour bonds, each counted once. -/
@[expose] def internalCross (U : Finset Site) (φ : Field) : ℝ :=
  ∑ x ∈ U, ∑ k : Fin 4, if x + unitVec k ∈ U then φ x * φ (x + unitVec k) else 0

/-- The exterior half-squares of bonds meeting the volume. -/
@[expose] def exteriorConstant (U : Finset Site) (η : Field) : ℝ :=
  ∑ x ∈ U, ∑ k : Fin 4,
    ((if x + unitVec k ∈ U then 0 else η (x + unitVec k) ^ 2 / 2) +
      (if x - unitVec k ∈ U then 0 else η (x - unitVec k) ^ 2 / 2))

private theorem sum_shift_inside (U : Finset Site) (v : Site) (f : Site → ℝ) :
    (∑ x ∈ U, if x + v ∈ U then f (x + v) else 0) =
      ∑ x ∈ U, if x - v ∈ U then f x else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => x + v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hx, hxv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxv, by simpa only [add_sub_cancel_right] using hx⟩
  · intro x _ y _ h
    exact add_right_cancel h
  · intro y hy
    obtain ⟨hy, hyv⟩ := Finset.mem_filter.mp hy
    exact ⟨y - v, Finset.mem_filter.mpr ⟨hyv, by simpa only [sub_add_cancel] using hy⟩,
      sub_add_cancel _ _⟩

private theorem gradient_terms (U : Finset Site) (η φ : Field)
    (hφ : ∀ x ∉ U, φ x = η x) (x : Site) (k : Fin 4) :
    let y := x + unitVec k
    let z := x - unitVec k
    latticeGrad k φ x ^ 2 / 2 + (if z ∈ U then 0 else latticeGrad k φ z ^ 2 / 2) =
      φ x ^ 2 - (if y ∈ U then φ x * φ y else 0) -
        ((if y ∈ U then 0 else η y) + (if z ∈ U then 0 else η z)) * φ x +
        ((if y ∈ U then 0 else η y ^ 2 / 2) + (if z ∈ U then 0 else η z ^ 2 / 2)) +
        (if y ∈ U then φ y ^ 2 / 2 else 0) - (if z ∈ U then φ x ^ 2 / 2 else 0) := by
  dsimp only
  rw [latticeGrad, latticeGrad, sub_add_cancel]
  by_cases hy : x + unitVec k ∈ U <;> by_cases hz : x - unitVec k ∈ U <;>
    simp [hy, hz, hφ] <;> ring

/-- Each ordinary vertex receives eight half-squares. Exterior spins contribute to
the linear field and a constant independent of the interior spins. -/
theorem localEnergy_decomposition (g lam h : ℝ) (U : Finset Site) (η : Field) (ζ : U → ℝ) :
    let φ := glue U ζ η
    localEnergy g lam h U φ =
      (∑ x ∈ U, (g / 4 * φ x ^ 4 + ((8 + lam) / 2) * φ x ^ 2 -
        latticeGhostField U η h x * φ x)) - internalCross U φ + exteriorConstant U η := by
  classical
  let φ := glue U ζ η
  change localEnergy g lam h U φ = _
  let f (x : Site) (k : Fin 4) := if x + unitVec k ∈ U then φ (x + unitVec k) ^ 2 / 2 else 0
  let q (x : Site) (k : Fin 4) := if x - unitVec k ∈ U then φ x ^ 2 / 2 else 0
  have hc : (∑ x ∈ U, ∑ k : Fin 4, f x k) = ∑ x ∈ U, ∑ k : Fin 4, q x k := by
    rw [Finset.sum_comm, Finset.sum_comm (s := U)]
    exact Finset.sum_congr rfl fun k _ => sum_shift_inside U (unitVec k) (fun x => φ x ^ 2 / 2)
  have he (x : Site) : (∑ k : Fin 4, (latticeGrad k φ x ^ 2 / 2 +
      if x - unitVec k ∈ U then 0 else latticeGrad k φ (x - unitVec k) ^ 2 / 2)) +
        lam / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - h * φ x =
      (g / 4 * φ x ^ 4 + ((8 + lam) / 2) * φ x ^ 2 - latticeGhostField U η h x * φ x) -
        (∑ k : Fin 4, if x + unitVec k ∈ U then φ x * φ (x + unitVec k) else 0) +
        (∑ k : Fin 4, ((if x + unitVec k ∈ U then 0 else η (x + unitVec k) ^ 2 / 2) +
          (if x - unitVec k ∈ U then 0 else η (x - unitVec k) ^ 2 / 2))) +
        (∑ k : Fin 4, f x k) - ∑ k : Fin 4, q x k := by
    have hφ (z) (hz : z ∉ U) : φ z = η z := by
      simp only [φ, glue, hz, dite_false]
    have hb (k) := gradient_terms U η φ hφ x k
    dsimp only at hb
    simp_rw [hb]
    simp only [f, q, latticeGhostField, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    ring
  unfold localEnergy
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, internalCross, exteriorConstant] at hc ⊢
  rw [hc]
  ring

end Phi44.Proofs.GPPSExpand
