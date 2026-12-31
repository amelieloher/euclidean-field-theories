module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Scalar coordinates of particle space

The form in Step 3 of the proof of Lemma 8.4 uses Lebesgue measure and the
sum of squares over the (2n) scalar coordinates. Passing to scalar coordinates
preserves the measure and identifies the individual directions of differentiation.
-/

open MeasureTheory

namespace KPZ.Foundations.FormBound

private def coordIndex (n : ℕ) : (Σ _ : Fin n, Fin 2) ≃ Fin (n * 2) :=
  (Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans finProdFinEquiv

/-- Identify the particle coordinates with a single real coordinate space. -/
public noncomputable def flatten (n : ℕ) :
    (Fin n → Plane) ≃L[ℝ] (Fin (n * 2) → ℝ) :=
  (((LinearEquiv.piCongrRight fun _ : Fin n => WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.piCurry ℝ (fun (_ : Fin n) (_ : Fin 2) => ℝ)).symm).trans
    (LinearEquiv.piCongrLeft ℝ (fun _ : Fin (n * 2) => ℝ) (coordIndex n))).toContinuousLinearEquiv

/-- Evaluation in the scalar coordinate indexed by a particle and a planar coordinate. -/
public theorem flatten_apply {n : ℕ} (x : Fin n → Plane) (i : Fin n) (j : Fin 2) :
    flatten n x (finProdFinEquiv (i, j)) = x i j := by
  have he : finProdFinEquiv (i, j) = coordIndex n ⟨i, j⟩ := rfl
  rw [he]
  simp [flatten, LinearEquiv.piCongrLeft, LinearEquiv.piCongrRight, Sigma.uncurry]

/-- A coordinate direction in particle space becomes the matching scalar coordinate vector. -/
public theorem flatten_single {n : ℕ} (i : Fin n) (j : Fin 2) :
    flatten n (Pi.single i (EuclideanSpace.single j (1 : ℝ))) =
      Pi.single (finProdFinEquiv (i, j)) (1 : ℝ) := by
  ext k
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [flatten_apply]
  by_cases ha : i = a
  · subst a
    simp [Pi.single_apply, Prod.ext_iff, eq_comm]
  · simp [Prod.ext_iff, Ne.symm ha]

private theorem curry_preserving (n : ℕ) :
    MeasurePreserving (fun (z : Sigma (fun _ : Fin n => Fin 2) → ℝ) (i : Fin n) (j : Fin 2) => z ⟨i, j⟩)
      volume volume := by
  let e := MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin 2) => ℝ)
  have he : MeasurePreserving e.symm (volume : Measure (Fin n → Fin 2 → ℝ)) volume := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [MeasurableEquiv.map_apply e.symm]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i j => h ⟨i, j⟩, fun h a => h a.1 a.2⟩
    rw [hpre]
    change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))))
      (Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩)) = _
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma' (fun i j => volume (s ⟨i, j⟩))).symm
  exact he.symm

/-- The scalar coordinates preserve product Lebesgue measure. -/
public theorem flatten_preserving (n : ℕ) : MeasurePreserving (flatten n) volume volume := by
  have hp := volume_preserving_pi (fun _ : Fin n =>
    (PiLp.volume_preserving_toLp (Fin 2)).symm (MeasurableEquiv.toLp 2 _))
  have hc := (curry_preserving n).symm (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin 2) => ℝ))
  have hr := volume_measurePreserving_piCongrLeft (fun _ : Fin (n * 2) => ℝ) (coordIndex n)
  exact hr.comp (hc.comp hp)

end KPZ.Foundations.FormBound
