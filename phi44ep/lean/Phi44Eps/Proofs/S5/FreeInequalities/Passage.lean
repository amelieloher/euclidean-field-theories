module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume

/-!
# From finite ferromagnets to the free state

Paper `paper/phi44eps.tex`, line 983 ("the results of Sections 5.2 and 5.3 hold for it"). Every term of Lemmas 5.1, 5.2 and Theorem 5.4 is a polynomial in the moments. Here
the terms are written with `spinMoment`, the moments of the free laws in finite sets are those of a finite ferromagnet, and they converge to those of the free state.

* `integrable_prod`, `covariance_prod`, `integral_prod_mul_prod`, `integral_mul_prod`, `pairMoment_eq`: the terms as moments.
* `eventually_mem`, `exists_retract`, `spinMoment_boxLaw`: the free law in a finite set that contains the sites.
* `tendsto_spinMoment`, `tendsto_pairMoment`, `tendsto_signedCumulant`: the limits along all finite sets.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FreeInequalities

section Law

variable {X ι κ : Type*} {μ : Measure (X → ℝ)}

/-! ### Moments of families with any index type -/

private theorem prod_eq_fin (s : Finset ι) (x : ι → X) (φ : X → ℝ) : ∏ i ∈ s, φ (x i) = ∏ j : Fin #s, φ (x (s.equivFin.symm j)) := by
  rw [← prod_coe_sort s fun i => φ (x i)]
  exact (s.equivFin.symm.prod_comp fun i : s => φ (x i)).symm

theorem spinMoment_eq_fin (μ : Measure (X → ℝ)) (s : Finset ι) (x : ι → X) :
    spinMoment μ s x = spinMoment μ univ fun j : Fin #s => x (s.equivFin.symm j) := by
  simp only [spinMoment, prod_eq_fin s x]

theorem integrable_prod (hμ : HasExpMoments μ) (s : Finset ι) (x : ι → X) : Integrable (fun φ : X → ℝ => ∏ i ∈ s, φ (x i)) μ := by
  simp only [prod_eq_fin s x]
  exact Convergence.integrable_monomial hμ _

theorem integral_prod_mul_prod (μ : Measure (X → ℝ)) (s : Finset ι) (t : Finset κ) (x : ι → X) (y : κ → X) :
    ∫ φ, (∏ i ∈ s, φ (x i)) * ∏ j ∈ t, φ (y j) ∂μ = spinMoment μ (s.disjSum t) (Sum.elim x y) := by
  simp only [spinMoment, prod_disjSum, Sum.elim_inl, Sum.elim_inr]

theorem integral_mul_prod (μ : Measure (X → ℝ)) (z : X) (t : Finset κ) (y : κ → X) :
    ∫ φ, φ z * ∏ j ∈ t, φ (y j) ∂μ = spinMoment μ ((univ : Finset Unit).disjSum t) (Sum.elim (fun _ => z) y) := by
  rw [← integral_prod_mul_prod]
  simp only [univ_unique, prod_singleton]

theorem pairMoment_eq (μ : Measure (X → ℝ)) (x y : X) : pairMoment μ x y = spinMoment μ univ ![x, y] := by
  simp [spinMoment, pairMoment, Fin.prod_univ_two]

theorem memLp_prod (hμ : HasExpMoments μ) (s : Finset ι) (x : ι → X) : MemLp (fun φ : X → ℝ => ∏ i ∈ s, φ (x i)) 2 μ := by
  refine (memLp_two_iff_integrable_sq (integrable_prod hμ s x).aestronglyMeasurable).2 ?_
  have h := integrable_prod hμ (s.disjSum s) (Sum.elim x x)
  simpa only [prod_disjSum, Sum.elim_inl, Sum.elim_inr, ← pow_two] using h

theorem covariance_prod (hμ : HasExpMoments μ) (s : Finset ι) (t : Finset κ) (x : ι → X) (y : κ → X) :
    cov[fun φ => ∏ i ∈ s, φ (x i), fun φ => ∏ j ∈ t, φ (y j); μ] =
      spinMoment μ (s.disjSum t) (Sum.elim x y) - spinMoment μ s x * spinMoment μ t y := by
  have := hμ.1
  rw [covariance_eq_sub (memLp_prod hμ s x) (memLp_prod hμ t y), ← integral_prod_mul_prod]
  rfl

end Law

/-! ### The free law in a finite set that contains the sites -/

/-- A finite family of sites is contained in every large finite set. -/
theorem eventually_mem {ι : Type*} [Finite ι] (x : ι → Site) : ∀ᶠ Λ : Finset Site in atTop, ∀ i, x i ∈ Λ :=
  eventually_all.2 fun i => (eventually_ge_atTop {x i}).mono fun _ h => h (mem_singleton_self _)

/-- For a nonempty finite set `Λ` a map to `Λ` that does not move the sites of `Λ`. -/
theorem exists_retract {Λ : Finset Site} {y : Site} (hy : y ∈ Λ) : ∃ r : Site → Λ, ∀ x ∈ Λ, (r x : Site) = x := by
  classical
  exact ⟨fun x => if hx : x ∈ Λ then ⟨x, hx⟩ else ⟨y, hy⟩, fun x hx => by simp [hx]⟩

theorem extendZero_eq {Λ : Finset Site} {r : Site → Λ} (hr : ∀ x ∈ Λ, (r x : Site) = x) {x : Site} (hx : x ∈ Λ) (φ : Λ → ℝ) :
    extendZero Λ φ x = φ (r x) := by
  have h : r x = ⟨x, hx⟩ := Subtype.ext (hr x hx)
  rw [h]
  simp only [extendZero, hx, dite_true]

/-- The moments of the free law in `Λ` at sites of `Λ` are those of the finite ferromagnet. -/
theorem spinMoment_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {r : Site → Λ} (hr : ∀ x ∈ Λ, (r x : Site) = x) {ι : Type*}
    {x : ι → Site} (hx : ∀ i, x i ∈ Λ) (s : Finset ι) :
    spinMoment (boxLaw g b J Λ 0) s x = spinMoment (ferroLaw g b (kernelMatrix J Λ) 0) s (r ∘ x) := by
  rw [spinMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [extendZero_eq hr (hx _)]
  rfl

theorem pairMoment_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {r : Site → Λ} (hr : ∀ x ∈ Λ, (r x : Site) = x) {x y : Site}
    (hx : x ∈ Λ) (hy : y ∈ Λ) : pairMoment (boxLaw g b J Λ 0) x y = pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) (r x) (r y) := by
  rw [pairMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [extendZero_eq hr hx, extendZero_eq hr hy]
  rfl

theorem signedCumulant_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {r : Site → Λ} (hr : ∀ x ∈ Λ, (r x : Site) = x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Site} (hx : ∀ i, x i ∈ Λ) :
    signedCumulant (boxLaw g b J Λ 0) x = signedCumulant (ferroLaw g b (kernelMatrix J Λ) 0) (r ∘ x) := by
  unfold signedCumulant jointCumulant
  refine congrArg _ (sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_))
  exact spinMoment_boxLaw g b J hr hx Q

/-! ### Limits along all finite sets -/

section Limits

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

theorem tendsto_spinMoment (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {ι : Type*} (s : Finset ι) (x : ι → Site) :
    Tendsto (fun Λ : Finset Site => spinMoment (boxLaw g b J Λ 0) s x) atTop (𝓝 (spinMoment (freeState g b J 0) s x)) := by
  simp only [spinMoment_eq_fin _ s x]
  exact (FreeState.freeState_limit hgb hJ (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl).2.2.2 _ _

theorem tendsto_pairMoment (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x y : Site) :
    Tendsto (fun Λ : Finset Site => pairMoment (boxLaw g b J Λ 0) x y) atTop (𝓝 (pairMoment (freeState g b J 0) x y)) := by
  simp only [pairMoment_eq]
  exact tendsto_spinMoment hgb hJ _ _

theorem tendsto_signedCumulant (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Site) :
    Tendsto (fun Λ : Finset Site => signedCumulant (boxLaw g b J Λ 0) x) atTop (𝓝 (signedCumulant (freeState g b J 0) x)) := by
  unfold signedCumulant jointCumulant
  refine (tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun Q _ => ?_).const_mul _).const_mul _
  exact tendsto_spinMoment hgb hJ Q x

/-- The two-point function of a free law is at most that of the free state. -/
theorem pairMoment_boxLaw_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (x y : Site) :
    pairMoment (boxLaw g b J Λ 0) x y ≤ pairMoment (freeState g b J 0) x y := by
  simp only [pairMoment_eq]
  exact ((freeStateLimit g b J hgb hJ).2.2.2.1 2 _).2 Λ

end Limits

end Phi44Eps.Proofs.FreeInequalities
