module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Proofs.S12.Testing.Pairing
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Phi44.Proofs.S8b.Exports.PredictionKernels
import Phi44.Proofs.S8b.Exports.PredictionStepPairing
import Phi44.Proofs.S12.Testing.Calculus

/-! The two conditional gradients and their paired lift, paper line 4351. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.S12Testing

private def siteEquiv {N L : ℕ} (h : N = L) : TorusSite N ≃ TorusSite L :=
  Equiv.cast (congrArg TorusSite h)

private theorem siteEquiv_apply {N L : ℕ} (h : N = L) (x : TorusSite N) :
    siteEquiv h x = castSite h x := by
  subst L
  rfl

private theorem cast_site_roundtrip {N L : ℕ} (h : N = L) (x : TorusSite L) :
    castSite h (castSite h.symm x) = x := by
  subst L
  rfl

private theorem cast_weakGrad (C : ObservationChain) {e d : ℕ} (he : e = d)
    (F : TorusField (C.extSide d) → ℂ) (V : TorusField (C.extSide d) → TorusSite (C.extSide d) → ℂ) :
    IsWeakGrad (C.extLaw e) (fun φ => F (castField (congrArg C.extSide he) φ))
      (fun φ x => V (castField (congrArg C.extSide he) φ) (castSite (congrArg C.extSide he) x)) ↔
      IsWeakGrad (C.extLaw d) F V := by
  subst e
  rfl

private theorem cast_memLp (C : ObservationChain) {i j : ℕ} (e : i = j)
    (F : TorusField (C.extSide j) → ℂ) :
    MemLp (fun φ => F (castField (congrArg C.extSide e) φ)) 2 (C.extLaw i) ↔
      MemLp F 2 (C.extLaw j) := by
  subst i
  rfl

private theorem cast_classicalGrad {N L : ℕ} [NeZero N] [NeZero L] (h : N = L)
    (F : TorusField L → ℂ) (φ : TorusField N) (x : TorusSite N) :
    classicalGrad (fun ψ => F (castField h ψ)) φ x =
      classicalGrad F (castField h φ) (castSite h x) := by
  subst L
  rfl

/-- The forward transfer of the gradient, before dividing by the scale. -/
@[expose] public noncomputable def liftVector (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M)
    (v : TorusField (C.side j) → TorusSite (C.side j) → ℂ) :
    TorusField (C.side 0) → TorusSite (C.side 0) → ℂ :=
  fun φ x => ∑ y, (C.spinBlockSum j hj y x : ℂ) * forwardFromLevel C j hj (fun ψ => v ψ y) φ

/-- The weak derivative of the forward expectation in the spin variables. -/
public theorem forward_weakGrad (hL : LiftGradient.Weak.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ {f : TorusField (C.side j) → ℂ} {v : TorusField (C.side j) → TorusSite (C.side j) → ℂ},
      IsWeakGrad (C.extLaw (j + 1)) f v →
      IsWeakGrad (C.extLaw 0) (forwardFromLevel C j hj f)
        (((((b : ℝ) ^ j)⁻¹ : ℝ) : ℂ) • liftVector C j hj v) := by
  intro C f v hf
  let e := C.extSide_spins j
  have he : 0 + (j + 1) ≤ M + 1 := by omega
  let f' (φ : TorusField (C.extSide (0 + (j + 1)))) := f (castField e φ)
  let v' (φ : TorusField (C.extSide (0 + (j + 1)))) (y : TorusSite (C.extSide (0 + (j + 1)))) :=
    v (castField e φ) (castSite e y)
  have hf' : IsWeakGrad (C.extLaw (0 + (j + 1))) f' v' :=
    (cast_weakGrad C (Nat.zero_add (j + 1)) f v).mpr hf
  have h := hL b Q M mass g hg 0 (j + 1) he f' v' hf'
  change IsWeakGrad (C.extLaw 0) (C.condExpDown 0 (j + 1) he f')
    (fun φ x => ((C.extEll 0 / C.extEll (0 + (j + 1)) : ℝ) : ℂ) *
      ∑ y, (C.blockSum 0 (j + 1) he y x : ℂ) *
        C.condExpDown 0 (j + 1) he (fun ψ => v' ψ y) φ) at h
  have hEq : (((((b : ℝ) ^ j)⁻¹ : ℝ) : ℂ) • liftVector C j hj v) =
      fun φ x => ((C.extEll 0 / C.extEll (0 + (j + 1)) : ℝ) : ℂ) *
        ∑ y, (C.blockSum 0 (j + 1) he y x : ℂ) *
          C.condExpDown 0 (j + 1) he (fun ψ => v' ψ y) φ := by
    funext φ x
    change ((((b : ℝ) ^ j)⁻¹ : ℝ) : ℂ) *
      (∑ y, (C.spinBlockSum j hj y x : ℂ) *
        C.condExpDown 0 (j + 1) he (fun ψ => v (castField e ψ) y) φ) = _
    have hell : C.extEll 0 / C.extEll (0 + (j + 1)) = ((b : ℝ) ^ j)⁻¹ := by
      rw [Nat.zero_add]
      change 1 / (b : ℝ) ^ j = _
      rw [one_div]
    rw [hell]
    congr 1
    refine Fintype.sum_equiv (siteEquiv e.symm) _ _ fun y => ?_
    simp only [siteEquiv_apply, v', cast_site_roundtrip]
    rfl
  rw [hEq]
  exact h

/-- The reverse chain rule supplies the classical gradient as a weak gradient. -/
public theorem backward_weakGrad {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ}
    (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ {F : TorusField (C.side 0) → ℂ}
      {V : TorusField (C.extSide (0 + (j + 1))) → TorusSite (C.extSide (0 + (j + 1))) → ℂ},
      IsWeakGrad (C.extLaw (0 + (j + 1))) (C.condExpUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F) V →
      (∀ φ y, classicalGrad (C.condExpUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F) φ y = V φ y) →
      IsWeakGrad (C.extLaw (j + 1)) (C.spinsTo j hj F) (classicalGrad (C.spinsTo j hj F)) := by
  intro C F V hV hEq
  let e := C.extSide_spins j
  let E := C.condExpUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F
  have he := (cast_weakGrad C (Nat.zero_add (j + 1)).symm E V).mpr hV
  change IsWeakGrad (C.extLaw (j + 1)) (C.spinsTo j hj F)
    (fun φ y => V (castField e.symm φ) (castSite e.symm y)) at he
  convert he using 1
  funext φ y
  exact (cast_classicalGrad e.symm E φ y).trans (hEq _ _)

private theorem forward_memLp (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ f : TorusField (C.side j) → ℂ, MemLp f 2 (C.extLaw (j + 1)) →
      MemLp (forwardFromLevel C j hj f) 2 (C.extLaw 0) := by
  intro C f hf
  exact (exports_condExpDown_memLp hD hC b Q M mass g hg 0 (j + 1) (by omega) _
    ((cast_memLp C (Nat.zero_add (j + 1)) f).mpr hf)).1

/-- Push a spin gradient to the retained level, then pair it with the level gradient. -/
@[expose] public noncomputable def pushedGradient (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M)
    (G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) :
    TorusField (C.side j) → TorusSite (C.side j) → ℂ :=
  C.spinsToField j hj fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x

public theorem pushed_memLp (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ {G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ},
      (∀ x, MemLp (fun φ => G φ x) 2 (C.extLaw 0)) →
      ∀ y, MemLp (fun ψ => pushedGradient C j hj G ψ y) 2 (C.extLaw (j + 1)) := by
  intro C G hG y
  exact spinsTo_memLp hD hC hg j hj (memLp_finsetSum _ fun x _ => (hG x).const_mul _)

public theorem lifted_pairing (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ {G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ}
      {v : TorusField (C.side j) → TorusSite (C.side j) → ℂ},
      (∀ x, MemLp (fun φ => G φ x) 2 (C.extLaw 0)) →
      (∀ y, MemLp (fun ψ => v ψ y) 2 (C.extLaw (j + 1))) →
      l2InnerField (C.extLaw (j + 1)) v (pushedGradient C j hj G) =
        l2InnerField (C.extLaw 0) (liftVector C j hj v) G := by
  intro C G v hG hv
  let μ := C.extLaw 0
  let μj := gibbsLaw (C.H j)
  let g (y : TorusSite (C.side j)) (φ : TorusField (C.side 0)) :=
    ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x
  let u (y : TorusSite (C.side j)) := forwardFromLevel C j hj (fun ψ => v ψ y)
  have hg' (y) : MemLp (g y) 2 μ :=
    memLp_finsetSum _ fun x _ => (hG x).const_mul _
  have hu (y) : MemLp (u y) 2 μ := forward_memLp hD hC hg j hj _ (hv y)
  change l2InnerField μj v (pushedGradient C j hj G) = l2InnerField μ (liftVector C j hj v) G
  unfold l2InnerField
  rw [integral_finsetSum]
  · have hh (y : TorusSite (C.side j)) :
        (∫ ψ, conj (v ψ y) * pushedGradient C j hj G ψ y ∂μj) =
        ∫ φ, conj (u y φ) * g y φ ∂μ :=
      spinsTo_pairing hD hC hg j hj (hg' y) (hv y)
    simp only [hh]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      refine ae_of_all _ fun φ => ?_
      change ∑ y, conj (u y φ) * (∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x) =
        ∑ x, conj (∑ y, (C.spinBlockSum j hj y x : ℂ) * u y φ) * G φ x
      simp only [Finset.mul_sum, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · exact fun y _ => (hu y).star.integrable_mul (hg' y)
  · exact fun y _ => (hv y).star.integrable_mul (pushed_memLp hD hC hg j hj hG y)

end Phi44.Proofs.S12Testing
