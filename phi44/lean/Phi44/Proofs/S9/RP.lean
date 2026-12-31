module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.RP.Kernel
import Phi44.Proofs.S9.RP.Split

/-! Reflection positivity through bonds on the even torus
(paper lines 2712 and 3153). -/

open MeasureTheory
open scoped BigOperators

namespace Phi44.Proofs

private theorem torus_second_moment_integrable (h : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) {N : ℕ} [NeZero N] (mass : ℝ) (x y : TorusSite N) :
    Integrable (fun φ => φ x * φ y) (torusGibbs N mass g) := by
  have he : dataTorusGibbs N g (SiteData.uniform mass 0) = torusGibbs N mass g := by
    rw [← torusGibbsField_zero, dataTorusGibbs, torusGibbsField]
    simp_rw [dataTorusEnergy_uniform]
  rw [← he]
  let xs : Fin 2 → TorusSite N := ![x, y]
  simpa [Fin.prod_univ_two, xs] using
    (h g hg).2.1 N (SiteData.uniform mass 0) |>.2 2 xs

private theorem sum_supported_in_half {N : ℕ} [NeZero N] {k : Fin 4}
    (v : TorusField N) (hv : ∀ x, v x ≠ 0 → RP.pos k x) (f : TorusField N) :
    ∑ x, v x * f x = ∑ x : RP.Plus N k, v x * f x := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (RP.pos k) (fun x => v x * f x)]
  have he (x : {x : TorusSite N // ¬ RP.pos k x}) : v x = 0 := by
    by_contra hn
    exact x.prop (hv x hn)
  simp [he]

/-- Reflection through the bonds has a nonnegative cross form for linear tests
supported on one half of the torus. -/
public theorem torusBondReflectionPositive_of (h : Phi44.DataGibbsIsProbability.Stmt) :
    Phi44.TorusBondReflectionPositive.Stmt := by
  intro g hg N _ hN mass k v hv
  classical
  have hD : HasGibbsDensity (gibbsEnergy N mass g) := ((h g hg).2.2 N mass 0).2
  let F : TorusField N → ℝ := fun φ => ∑ x, v x * φ x
  let Fref : TorusField N → ℝ := fun φ => ∑ x, v x * φ (RP.reflect k x)
  let Q : TorusField N → ℝ := fun φ => F φ * Fref φ
  change HasGibbsDensity (gibbsEnergy N mass g) ∧ Integrable Q (torusGibbs N mass g) ∧
    0 ≤ ∫ φ, Q φ ∂torusGibbs N mass g
  have hQ : Integrable Q (torusGibbs N mass g) := by
    unfold Q F Fref
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_
    have he := (torus_second_moment_integrable h hg mass x (RP.reflect k y)).const_mul (v x * v y)
    convert he using 1
    ext φ
    ring
  refine ⟨hD, hQ, ?_⟩
  let R : TorusField N → ℝ := fun φ => Real.exp (-gibbsEnergy N mass g φ) * Q φ
  have hR : Integrable R :=
    (integrable_tilted_iff (f := fun φ => -gibbsEnergy N mass g φ) hD.1 Q).mp hQ
  let H : RP.HalfField N k → ℝ := fun u => ∑ x : RP.Plus N k, v x * u x
  let A : RP.HalfField N k → ℝ := fun u => H u * Real.exp (-RP.halfEnergy mass g u)
  have hA : Continuous A := by
    have hH : Continuous H := continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_apply x)
    exact hH.mul (RP.continuous_halfEnergy mass g).neg.rexp
  have hv' (x : TorusSite N) (hx : v x ≠ 0) : RP.pos k x := hv x hx
  have hF (p : RP.HalfField N k × RP.HalfField N k) : F (RP.assemble hN k p) = H p.1 := by
    dsimp [F, H]
    rw [sum_supported_in_half v hv']
    exact Finset.sum_congr rfl fun x _ => congrArg (v x * ·) (RP.assemble_pos hN p x)
  have hFref (p : RP.HalfField N k × RP.HalfField N k) :
      Fref (RP.assemble hN k p) = H p.2 := by
    change (∑ x, v x * (RP.assemble hN k p) (RP.reflect k x)) = _
    rw [sum_supported_in_half v hv']
    exact Finset.sum_congr rfl fun x _ => congrArg (v x * ·) (RP.assemble_reflect_pos hN p x)
  have hr (p : RP.HalfField N k × RP.HalfField N k) :
      R (RP.assemble hN k p) = A p.1 * A p.2 *
        Real.exp (∑ j : RP.BondIndex N k, RP.crossCoord j p.1 * RP.crossCoord j p.2) := by
    unfold R Q A
    rw [RP.energy_split, hF, hFref, neg_sub, sub_eq_add_neg, neg_add, Real.exp_add, Real.exp_add]
    ring
  have hmp := RP.assemble_preserving hN k
  have hK := hmp.integrable_comp_of_integrable hR
  change Integrable (fun p => R (RP.assemble hN k p)) _ at hK
  simp_rw [hr] at hK
  have hsign : 0 ≤ ∫ φ, R φ := by
    rw [← hmp.integral_comp' R]
    simp_rw [hr]
    exact RP.expKernel_nonneg A RP.crossCoord hA RP.continuous_crossCoord hK
  rw [torusGibbs, integral_tilted]
  change 0 ≤ ∫ φ, (Real.exp (-gibbsEnergy N mass g φ) /
    (∫ ψ, Real.exp (-gibbsEnergy N mass g ψ))) * Q φ
  have hn (φ : TorusField N) :
      (Real.exp (-gibbsEnergy N mass g φ) / (∫ ψ, Real.exp (-gibbsEnergy N mass g ψ))) * Q φ =
        (∫ ψ, Real.exp (-gibbsEnergy N mass g ψ))⁻¹ * R φ := by
    unfold R
    ring
  simp_rw [hn]
  rw [integral_const_mul]
  exact mul_nonneg (inv_nonneg.mpr hD.2.le) hsign

end Phi44.Proofs
