module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.Defs.Measure
public import YMFlow.Defs.Symmetry

/-!
# SmoothEnergy: the translations composed with permutations act transitively on links

For the symmetry `Θ = (σ, no reflection, s)`: `U^Θ(f) = U(φ f)` with the injective link map `φ`; the
gradient of an invariant function is transported, `∇Υ(U)_{φ e} = ∇Υ(U^Θ)_e`, and the integral of
`|∇Υ_e|²` against an invariant law is the same for every link (`lintegral_grad_eq`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The symmetry with permutation `σ`, no reflection and shift `s`. -/
def symOf (σ : Equiv.Perm Dir) (s : Pt (Torus L)) : Sym (Torus L) := ⟨σ, fun _ => false, s⟩

/-- The link map of `symOf σ s`. -/
def linkMap (σ : Equiv.Perm Dir) (s : Pt (Torus L)) (e : Link (Torus L)) : Link (Torus L) :=
  ((fun k => e.1 (σ.symm k) + s k), σ e.2)

theorem pull_symOf {G : Type} [Group G] (σ : Equiv.Perm Dir) (s : Pt (Torus L)) (V : Field (Torus L) G)
    (f : Link (Torus L)) : (symOf σ s).pull V f = V (linkMap σ s f) := by
  have h : ∀ x : Pt (Torus L), (symOf σ s).apply x = fun k => x (σ.symm k) + s k := by
    intro x; funext k; simp [Sym.apply, Sym.sgn, symOf]
  have hf : ∀ j, (symOf σ s).flip j = false := fun _ => rfl
  have hp : (symOf σ s).perm = σ := rfl
  simp [Sym.pull, Sym.applyLink, linkMap, h, hf, hp]

theorem linkMap_injective (σ : Equiv.Perm Dir) (s : Pt (Torus L)) :
    Function.Injective (linkMap σ s) := by
  intro f f' h
  simp only [linkMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (funext fun k => ?_) (σ.injective h2)
  have := congrFun h1 (σ k)
  simpa using this

theorem exists_linkMap (e e' : Link (Torus L)) :
    ∃ (σ : Equiv.Perm Dir) (s : Pt (Torus L)), linkMap σ s e = e' := by
  refine ⟨Equiv.swap e.2 e'.2, fun k => e'.1 k - e.1 ((Equiv.swap e.2 e'.2).symm k), ?_⟩
  refine Prod.ext (funext fun k => by simp [linkMap]) ?_
  simp [linkMap]

/-- The measurable equivalence `U ↦ U^Θ`. -/
noncomputable def pullEquiv (σ : Equiv.Perm Dir) (s : Pt (Torus L)) :
    Field (Torus L) (SU N) ≃ᵐ Field (Torus L) (SU N) :=
  let φ : Link (Torus L) ≃ Link (Torus L) :=
    Equiv.ofBijective (linkMap σ s) (Finite.injective_iff_bijective.1 (linkMap_injective σ s))
  { toFun := fun V f => V (φ f)
    invFun := fun V f => V (φ.symm f)
    left_inv := fun V => by funext f; simp
    right_inv := fun V => by funext f; simp
    measurable_toFun := measurable_pi_iff.2 fun f => measurable_pi_apply _
    measurable_invFun := measurable_pi_iff.2 fun f => measurable_pi_apply _ }

theorem pullEquiv_apply (σ : Equiv.Perm Dir) (s : Pt (Torus L)) (V : Field (Torus L) (SU N)) :
    pullEquiv σ s V = (symOf σ s).pull V := by
  funext f
  rw [pull_symOf]
  rfl

theorem pull_expMul (σ : Equiv.Perm Dir) (s : Pt (Torus L)) (e : Link (Torus L)) (X : Lie N)
    (U : Field (Torus L) (SU N)) :
    (symOf σ s).pull (expMul (atLink (linkMap σ s e) X) U) =
      expMul (atLink e X) ((symOf σ s).pull U) := by
  funext f
  rw [pull_symOf]
  simp only [expMul, pull_symOf, atLink]
  by_cases hf : f = e
  · subst hf; simp
  · have : linkMap σ s f ≠ linkMap σ s e := fun h => hf (linkMap_injective σ s h)
    simp [hf, this]

theorem lieGrad_pull (σ : Equiv.Perm Dir) (s : Pt (Torus L)) {Υ : Field (Torus L) (SU N) → ℝ}
    (hΥ : ∀ U, Υ ((symOf σ s).pull U) = Υ U) (e : Link (Torus L)) (U : Field (Torus L) (SU N)) :
    lieGrad Υ U (linkMap σ s e) = lieGrad Υ ((symOf σ s).pull U) e := by
  unfold lieGrad
  congr 2
  funext X
  rw [← hΥ (expMul (atLink (linkMap σ s e) X) U), pull_expMul]

/-- The integral of `|∇Υ_e|²` against an invariant law is the same at every link. -/
theorem lintegral_grad_eq {μ : Measure (Field (Torus L) (SU N))} {Υ : Field (Torus L) (SU N) → ℝ}
    (hΥ : ∀ Θ : Sym (Torus L), ∀ U, Υ (Θ.pull U) = Υ U)
    (hμ : ∀ Θ : Sym (Torus L), μ.map (fun V => Θ.pull V) = μ) (e e' : Link (Torus L)) :
    ∫⁻ U, ENNReal.ofReal (‖lieGrad Υ U e‖ ^ 2) ∂μ = ∫⁻ U, ENNReal.ofReal (‖lieGrad Υ U e'‖ ^ 2) ∂μ := by
  obtain ⟨σ, s, h⟩ := exists_linkMap e e'
  subst h
  have h1 := MeasureTheory.lintegral_map_equiv (μ := μ)
    (fun U => ENNReal.ofReal (‖lieGrad Υ U e‖ ^ 2)) (pullEquiv σ s)
  have h2 : μ.map (pullEquiv σ s) = μ := by
    have := hμ (symOf σ s)
    rw [← this]
    congr 1
    funext V
    exact pullEquiv_apply σ s V
  rw [h2] at h1
  rw [h1]
  refine lintegral_congr fun U => ?_
  rw [pullEquiv_apply, lieGrad_pull σ s (fun V => hΥ _ V) e U]

theorem sum_lintegral_le {ι : Type} (t : Finset ι) {α : Type} [MeasurableSpace α] (μ : Measure α)
    (g : ι → α → ℝ≥0∞) : ∑ i ∈ t, ∫⁻ a, g i a ∂μ ≤ ∫⁻ a, ∑ i ∈ t, g i a ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add (g i) _)

end YMFlow.M1.SmoothEnergy
