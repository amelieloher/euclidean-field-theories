module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments

/-!
# The free state in a uniform field `h ≥ 0`

Paper `paper/phi44eps.tex`, lines 958, 983 and 4637. The free state is the limit of the free laws along all finite sets, with all moments. In a finite set the inequalities
of Griffiths hold in the field `h ≥ 0`; a covariance of products of spins is a polynomial in the moments, so they pass to the limit.

* `spinMoment_boxLaw_field`: the moments of the free law in `Λ` at sites of `Λ`;
* `tendsto_spinMoment_field`: their limits;
* `uniformFieldLaw`: the target.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformField

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-- The moments of the free law in `Λ` with a source, at sites of `Λ`, are those of the finite ferromagnet. -/
theorem spinMoment_boxLaw_field (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) {Λ : Finset Site} {r : Site → Λ} (hr : ∀ x ∈ Λ, (r x : Site) = x)
    {ι : Type*} {x : ι → Site} (hx : ∀ i, x i ∈ Λ) (s : Finset ι) :
    spinMoment (boxLaw g b J Λ h) s x = spinMoment (ferroLaw g b (kernelMatrix J Λ) fun y => h y) s (r ∘ x) := by
  rw [spinMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [FreeInequalities.extendZero_eq hr (hx _)]
  rfl

/-- The moments of the free laws in a uniform field `h ≥ 0` converge to those of the free state. -/
theorem tendsto_spinMoment_field (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : ℝ} (hh : 0 ≤ h) {ι : Type*} (s : Finset ι)
    (x : ι → Site) :
    Tendsto (fun Λ : Finset Site => spinMoment (boxLaw g b J Λ fun _ => h) s x) atTop (𝓝 (spinMoment (freeState g b J fun _ => h) s x)) := by
  simp only [FreeInequalities.spinMoment_eq_fin _ s x]
  exact (FreeState.freeState_limit hgb hJ (h := fun _ => h) (H := h) (fun _ => hh) fun _ => le_rfl).2.2.2 _ _

/-- The inequalities of Griffiths for the free state in a uniform field `h ≥ 0`. -/
theorem griffithsInequalities_freeState (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : ℝ} (hh : 0 ≤ h) :
    GriffithsInequalities (freeState g b J fun _ => h) := by
  intro m n x y
  have hexp := (FreeState.freeState_limit hgb hJ (h := fun _ => h) (H := h) (fun _ => hh) fun _ => le_rfl).2.1
  have key : ∀ᶠ Λ : Finset Site in atTop, 0 ≤ spinMoment (boxLaw g b J Λ fun _ => h) univ x ∧
      0 ≤ spinMoment (boxLaw g b J Λ fun _ => h) (univ.disjSum univ) (Sum.elim x y) -
        spinMoment (boxLaw g b J Λ fun _ => h) univ x * spinMoment (boxLaw g b J Λ fun _ => h) univ y := by
    filter_upwards [FreeInequalities.eventually_mem (Sum.elim x y), eventually_ge_atTop {(0 : Site)}] with Λ hΛ h0
    obtain ⟨r, hr⟩ := FreeInequalities.exists_retract (h0 (mem_singleton_self _))
    rw [spinMoment_boxLaw_field g b J _ hr hΛ, spinMoment_boxLaw_field g b J _ hr (x := x) fun i => hΛ (.inl i),
      spinMoment_boxLaw_field g b J _ hr (x := y) fun j => hΛ (.inr j)]
    have hG := griffithsInequalities_ferroLaw hgb.1 b (isFerromagnetic_kernelMatrix hJ Λ) (h := fun _ => h) (fun _ => hh) m n (r ∘ x) (r ∘ y)
    refine ⟨hG.1, ?_⟩
    have h2 := FreeInequalities.covariance_prod (hasExpMoments_ferroLaw hgb.1 b (kernelMatrix J Λ) fun _ => h) univ univ (r ∘ x) (r ∘ y)
    rw [Sum.comp_elim, ← h2]
    exact hG.2
  have hx := tendsto_spinMoment_field hgb hJ hh univ x
  refine ⟨ge_of_tendsto hx (key.mono fun _ h => h.1), ?_⟩
  rw [FreeInequalities.covariance_prod hexp]
  exact ge_of_tendsto ((tendsto_spinMoment_field hgb hJ hh _ _).sub (hx.mul (tendsto_spinMoment_field hgb hJ hh univ y))) (key.mono fun _ h => h.2)

end UniformField

/-- **The free state in a uniform field** (lines 958, 983 and 4637): it exists, it is translation invariant, and it satisfies the inequalities of Griffiths. -/
theorem uniformFieldLaw : Phi44Eps.UniformFieldLaw.Stmt := by
  intro ε hε0 hε1 g lam hgb D hD h hh
  have hJ := Pressure.isInteractionKernel_of_isCutoff ⟨hε0, hε1⟩ lam hD
  have hex : LatticeLawExists ε g lam D fun _ => h := freeStateExistence g (-lam) _ hgb.1 hgb.2 hJ.1 hJ.2.1 hJ.2.2 h hh
  exact ⟨hex, UniformField.griffithsInequalities_freeState hgb hJ hh, (freeStateInvariant.1 g (-lam) _ h hgb hJ hh hex).1⟩

end Phi44Eps.Proofs
