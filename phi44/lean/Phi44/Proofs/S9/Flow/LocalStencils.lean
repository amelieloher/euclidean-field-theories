module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.S7.Reference
public import Phi44.Proofs.S7.Capacity.BlockChart
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import all Phi44.Proofs.S7.RefZ4Limit.Geometry

/-!
# Finite stencils for the level law

The smoothing and block-average operators commute with periodic
extension of a torus field. On the lattice they have finite stencils
independent of depth, as required in the local limit at line 2940.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

private def unit (k : Fin 4) : Site := Pi.single k 1

private theorem residue_unit (N : ℕ) (k : Fin 4) :
    (fun j => ((unit k j : ℤ) : ZMod N)) = unitSite k := by
  funext j
  by_cases h : j = k
  · subst j
    simp [unit, unitSite, Pi.single]
  · simp [unit, unitSite, Pi.single, h]

private theorem residue_add (N : ℕ) (x y : Site) :
    (fun j => ((↑((x + y) j) : ZMod N))) =
      (fun j => (x j : ZMod N)) + fun j => (y j : ZMod N) :=
  funext fun _ => Int.cast_add _ _

private theorem residue_sub (N : ℕ) (x y : Site) :
    (fun j => ((↑((x - y) j) : ZMod N))) =
      (fun j => (x j : ZMod N)) - fun j => (y j : ZMod N) :=
  funext fun _ => Int.cast_sub _ _

/-- Smoothing an infinite field uses the site and its nearest neighbours. -/
@[expose] public noncomputable def criticalFlow_smoothStencil (φ : Field) (x : Site) : ℝ :=
  φ x + 64⁻¹ * ∑ k, (φ (x + Pi.single k 1) + φ (x - Pi.single k 1) - 2 * φ x)

/-- Periodizing the smoothed torus field gives the lattice stencil. -/
public theorem criticalFlow_periodize_smooth {N : ℕ} [NeZero N] (φ : TorusField N) (x : Site) :
    periodize N (smoothing N *ᵥ φ) x = criticalFlow_smoothStencil (periodize N φ) x := by
  let j : TorusSite N := fun k => (x k : ZMod N)
  change (smoothing N *ᵥ φ) j = _
  rw [smoothing, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, laplacian_mulVec_apply]
  have h₁ (k : Fin 4) : periodize N φ (x + unit k) = φ (j + unitSite k) := by
    rw [periodize, residue_add, residue_unit]
  have h₂ (k : Fin 4) : periodize N φ (x - unit k) = φ (j - unitSite k) := by
    rw [periodize, residue_sub, residue_unit]
  unfold criticalFlow_smoothStencil
  change _ = φ j + 64⁻¹ * ∑ k, (periodize N φ (x + unit k) + periodize N φ (x - unit k) - 2 * φ j)
  simp only [h₁, h₂]

/-- The block observation on an infinite field uses one centered cube. -/
@[expose] public noncomputable def criticalFlow_blockStencil (b : ℕ) (φ : Field) (x : Site) : ℝ :=
  ((b : ℝ) ^ 3)⁻¹ * ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => range b),
    φ ((b : ℤ) • x + capacityChartOffset b p)

private theorem siteCast_residue {M N : ℕ} (h : M = N) (x : Site) :
    siteCast h (fun k => (x k : ZMod M)) = (fun k => (x k : ZMod N)) := by
  subst N
  rfl

/-- An odd centered torus block average has the same stencil at every side. -/
public theorem criticalFlow_periodize_block {b N M : ℕ} [NeZero b] [NeZero N] [NeZero M]
    (hb : Odd b) (h : b * N = M) (φ : TorusField M) (x : Site) :
    periodize N (blockAvg b N *ᵥ (φ ∘ siteCast h)) x =
      criticalFlow_blockStencil b (periodize M φ) x := by
  classical
  let y : TorusSite N := fun k => (x k : ZMod N)
  let f (z : TorusSite (b * N)) := φ (siteCast h z)
  have he (p : Fin 4 → ℕ) : f (capacityChartPoint y p) =
      periodize M φ ((b : ℤ) • x + capacityChartOffset b p) := by
    have hc : capacityChartPoint y p = refZ4Reduce (b * N) ((b : ℤ) • x + capacityChartOffset b p) := by
      unfold capacityChartPoint capacityOffsetSite
      rw [show y = refZ4Reduce N x from rfl, refZ4_scaleSite_reduce]
      exact (residue_add _ _ _).symm
    rw [hc]
    exact congrArg φ (siteCast_residue h _)
  change (blockAvg b N *ᵥ f) y = _
  rw [Matrix.mulVec, dotProduct, blockAvg]
  simp only [Matrix.of_apply, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [← capacity_sum_block_chart hb y f]
  simp only [he, criticalFlow_blockStencil]

/-- Weighted observations of finitely many block averages pull back
to finitely supported linear tests of the preceding field. -/
public theorem criticalFlow_blockStencil_test (b : ℕ) (s : Finset Site) (a : Site → ℝ) :
    ∃ (t : Finset Site) (d : Site → ℝ), ∀ φ : Field,
      (∑ i ∈ s, a i * criticalFlow_blockStencil b φ i) = ∑ j ∈ t, d j * φ j := by
  classical
  let c := Fintype.piFinset (fun _ : Fin 4 => range b)
  let loc (i : Site) (p : Fin 4 → ℕ) := (b : ℤ) • i + capacityChartOffset b p
  let t := (s ×ˢ c).image fun p => loc p.1 p.2
  let d (j : Site) := ∑ i ∈ s, ∑ p ∈ c, if loc i p = j then a i * ((b : ℝ) ^ 3)⁻¹ else 0
  refine ⟨t, d, fun φ => ?_⟩
  simp only [criticalFlow_blockStencil, d, loc, c, ← mul_assoc, Finset.mul_sum, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm (s := t) (t := s)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm (s := t) (t := c)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_ite_eq]
  exact (ite_eq_left (Finset.mem_image.mpr ⟨(i, p), Finset.mem_product.mpr ⟨hi, hp⟩, rfl⟩)).symm

end Phi44.Proofs
