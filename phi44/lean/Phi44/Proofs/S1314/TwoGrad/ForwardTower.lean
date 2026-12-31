module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Forward
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.Tower
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Forward conditioning through an intermediate observation

The forward tower rule at line 5311 follows by taking adjoints
of the pointwise backward tower rule, on the true level laws.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.TwoGrad

private theorem cast_level_preserving (C : ObservationChain) {n m : ℕ} (h : n = m) :
    MeasurePreserving (castField (congrArg C.extSide h)) (C.extLaw n) (C.extLaw m) := by
  subst m
  exact MeasurePreserving.id _

private theorem cast_level_inverse (C : ObservationChain) {n m : ℕ} (h : n = m)
    (x : TorusField (C.extSide m)) :
    castField (congrArg C.extSide h) (castField (congrArg C.extSide h.symm) x) = x := by
  subst m
  rfl

/-- Two forward expectations compose on square integrable data. -/
public theorem condExpDown_split_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d q : ℕ) (h : e + d + q ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ v : TorusField (C.extSide (e + d + q)) → ℂ, MemLp v 2 (C.extLaw (e + d + q)) →
      C.condExpDown e (d + q) (by change e + (d + q) ≤ M + 1; omega)
        (fun ψ => v (castField (congrArg C.extSide (Nat.add_assoc e d q).symm) ψ))
        =ᵐ[C.extLaw e] C.condExpDown e d (by change e + d ≤ M + 1; omega) (C.condExpDown (e + d) q h v) := by
  intro C v hv
  let A := castField (congrArg C.extSide (Nat.add_assoc e d q).symm)
  let v' := fun ψ => v (A ψ)
  have hA := cast_level_preserving C (Nat.add_assoc e d q).symm
  have hv' : MemLp v' 2 (C.extLaw (e + (d + q))) := hv.comp_measurePreserving hA
  have hm : C.M = M := rfl
  let p := C.condExpDown e (d + q) (by rw [hm]; omega) v'
  let u := C.condExpDown (e + d) q h v
  let r := C.condExpDown e d (by rw [hm]; omega) u
  have hp : MemLp p 2 (C.extLaw e) :=
    (condExpDown_memLp hD hCons b Q M mass g hg e (d + q) (by omega) v' hv').1
  have hu : MemLp u 2 (C.extLaw (e + d)) :=
    (condExpDown_memLp hD hCons b Q M mass g hg (e + d) q h v hv).1
  have hr : MemLp r 2 (C.extLaw e) :=
    (condExpDown_memLp hD hCons b Q M mass g hg e d (by omega) u hu).1
  have hpair (f : TorusField (C.extSide e) → ℂ) (hf : MemLp f 2 (C.extLaw e)) :
      l2Inner (C.extLaw e) f p = l2Inner (C.extLaw e) f r := by
    let B := castField (congrArg C.extSide (Nat.add_assoc e d q))
    let F := C.condExpUp e (d + q) (by change e + (d + q) ≤ M + 1; omega) f
    let G := C.condExpUp e d (by change e + d ≤ M + 1; omega) f
    have hB := cast_level_preserving C (Nat.add_assoc e d q)
    have hF : MemLp F 2 (C.extLaw (e + (d + q))) :=
      (condExpUp_memLp hD hCons b Q M mass g hg e (d + q) (by omega) f hf).1
    have hG : MemLp G 2 (C.extLaw (e + d)) :=
      (condExpUp_memLp hD hCons b Q M mass g hg e d (by omega) f hf).1
    calc
      _ = l2Inner (C.extLaw (e + (d + q))) F v' :=
        chain_pairing hD hCons b Q M mass g hg e (d + q) (by omega) _ _ hf hv'
      _ = ∫ y, conj (F (B y)) * v' (B y) ∂C.extLaw (e + d + q) := by
        rw [← hB.map_eq]
        exact integral_map hB.measurable.aemeasurable
          (hB.map_eq.symm ▸ (OneForm.integrableInner hF hv').aestronglyMeasurable)
      _ = l2Inner (C.extLaw (e + d + q)) (C.condExpUp (e + d) q h G) v := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          have ht := condExpUp_split C e d q h f y
          change conj (F (B y)) * v (A (B y)) = _
          exact congrArg₂ (fun (x : ℂ) z => conj x * v z)
            (show F (B y) = C.condExpUp (e + d) q h G y from ht)
            (cast_level_inverse C (Nat.add_assoc e d q).symm y)
      _ = l2Inner (C.extLaw (e + d)) G u :=
        (chain_pairing hD hCons b Q M mass g hg (e + d) q h G v hG hv).symm
      _ = _ := (chain_pairing hD hCons b Q M mass g hg e d (by omega) f u hf hu).symm
  have hn := hpair (p - r) (hp.sub hr)
  rw [scalar_pairing_eq (hp.sub hr) hp, scalar_pairing_eq (hp.sub hr) hr,
    MemLp.toLp_sub hp hr] at hn
  have hi : ⟪hp.toLp p - hr.toLp r, hp.toLp p - hr.toLp r⟫_ℂ = 0 := by
    rw [inner_sub_right, hn, sub_self]
  have hzero := inner_self_eq_zero.mp hi
  have hLp := sub_eq_zero.mp hzero
  change p =ᵐ[C.extLaw e] r
  have hcoe : (⇑(hp.toLp p) : TorusField (C.extSide e) → ℂ) = ⇑(hr.toLp r) :=
    congrArg (fun x : Lp ℂ 2 (C.extLaw e) => (x : TorusField (C.extSide e) → ℂ)) hLp
  exact hp.coeFn_toLp.symm.trans (hcoe.eventuallyEq.trans hr.coeFn_toLp)

end Phi44.Proofs.TwoGrad
