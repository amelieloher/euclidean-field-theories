module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Forward
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ConditionalPairing
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Pairing a gradient with a lifted test

The pairing of Step 3 and the final identity of Step 7
both move the reverse conditional expectation to the
test and transpose the block matrix.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

/-- Transpose the transfer matrix and lift the test in the
pairing, in the orientation of lines 5273 and 5323. -/
public theorem transposed_conditional_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (A : TorusSite (C.extSide (e + d)) → TorusSite (C.extSide e) → ℝ)
      (u : TorusField (C.extSide e) → TorusSite (C.extSide e) → ℂ)
      (v : TorusField (C.extSide (e + d)) → TorusSite (C.extSide (e + d)) → ℂ),
      (∀ i, MemLp (fun φ => u φ i) 2 (C.extLaw e)) →
      (∀ j, MemLp (fun φ => v φ j) 2 (C.extLaw (e + d))) →
      l2InnerField (C.extLaw (e + d)) v
          (fun ψ j => C.condExpUp e d he (fun φ => ∑ i, (A j i : ℂ) * u φ i) ψ) =
        l2InnerField (C.extLaw e)
          (fun φ i => ∑ j, (A j i : ℂ) * C.condExpDown e d he (fun ψ => v ψ j) φ) u := by
  intro C A u v hu hv
  have hh := congrArg (conj : ℂ → ℂ)
    ((conditional_pairing_with_matrix hD hCons b Q M mass g hg e d he A u v hu hv).symm)
  exact (spin_pair_swap _ _).trans (hh.trans (spin_pair_swap _ _).symm)

private theorem pairing_cast_level {I : Type*} [Fintype I] (C : ObservationChain) {e e' : ℕ} (h : e = e')
    (u v : TorusField (C.extSide e) → I → ℂ) :
    l2InnerField (C.extLaw e') (fun φ => u (castField (congrArg C.extSide h.symm) φ))
      (fun φ => v (castField (congrArg C.extSide h.symm) φ)) = l2InnerField (C.extLaw e) u v := by
  subst e'
  rfl

/-- For the spin block sum, the test gradient paired at level
(j) can be lifted to the spins. This is equation (5193). -/
public theorem spin_transposed_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let h : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
    ∀ (u : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (v : TorusField (C.side j) → TorusSite (C.side j) → ℂ),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw 0)) →
      (∀ y, MemLp (fun φ => v φ y) 2 (C.extLaw (j + 1))) →
      l2InnerField (C.extLaw (j + 1)) v
          (C.spinsToField j hj (fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * u φ x)) =
        l2InnerField (C.extLaw 0)
          (fun φ x => ∑ y, (C.spinBlockSum j hj y x : ℂ) *
            C.condExpDown 0 (j + 1) h (fun ψ => v (castField (C.extSide_spins j) ψ) y) φ) u := by
  intro C h u v hu hv
  let e := C.extSide_spins j
  let B := C.blockSum 0 (j + 1) h
  let v' (φ : TorusField (C.extSide (0 + (j + 1)))) (y : TorusSite (C.extSide (0 + (j + 1)))) :=
    v (castField e φ) (castSite e y)
  let V := fun φ y => C.condExpUp 0 (j + 1) h (fun ψ => ∑ x, (B y x : ℂ) * u ψ x) φ
  have ht {n n' : ℕ} (h : n = n') (f : TorusField (C.extSide n') → ℂ)
      (hF : MemLp f 2 (C.extLaw n')) :
      MemLp (fun φ => f (castField (congrArg C.extSide h) φ)) 2 (C.extLaw n) := by
    subst n'
    exact hF
  have hv' (y) : MemLp (fun φ => v' φ y) 2 (C.extLaw (0 + (j + 1))) :=
    ht (Nat.zero_add (j + 1)) (fun φ => v φ (castSite e y)) (hv _)
  have hc {L L' : ℕ} (h : L = L') (x : TorusSite L') :
      castSite h (castSite h.symm x) = x := by subst L'; rfl
  have hf {L L' : ℕ} (h : L = L') (x : TorusField L') :
      castField h (castField h.symm x) = x := by subst L'; rfl
  have hs {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L') (f : TorusSite L' → ℂ) :
      ∑ x : TorusSite L, f (castSite h x) = ∑ x, f x := by subst L'; rfl
  have hs' {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L') (f : TorusSite L → ℂ) :
      ∑ x : TorusSite L', f (castSite h.symm x) = ∑ x, f x := hs h.symm f
  calc
    _ = l2InnerField (C.extLaw (0 + (j + 1))) v' V := by
      calc
        _ = l2InnerField (C.extLaw (j + 1))
            (fun φ y => v' (castField e.symm φ) (castSite e.symm y))
            (fun φ y => V (castField e.symm φ) (castSite e.symm y)) := by
          apply integral_congr_ae
          apply ae_of_all
          intro φ
          apply Finset.sum_congr rfl
          intro y _
          exact congrArg (fun z : ℂ => conj z * V (castField e.symm φ) (castSite e.symm y))
            (congrArg₂ v (hf e φ).symm (hc e y).symm)
        _ = l2InnerField (C.extLaw (0 + (j + 1)))
            (fun φ y => v' φ (castSite e.symm y)) (fun φ y => V φ (castSite e.symm y)) :=
          pairing_cast_level C (Nat.zero_add (j + 1))
            (fun φ y => v' φ (castSite e.symm y)) (fun φ y => V φ (castSite e.symm y))
        _ = _ := integral_congr_ae (ae_of_all _ fun φ =>
          hs' e (fun y => conj (v' φ y) * V φ y))
    _ = l2InnerField (C.extLaw 0) (fun φ x =>
          ∑ y, (B y x : ℂ) * C.condExpDown 0 (j + 1) h (fun ψ => v' ψ y) φ) u :=
      transposed_conditional_pairing hD hCons b Q M mass g hg 0 (j + 1) h (fun y x => B y x) u v' hu hv'
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro φ
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      have hsum := hs' e (fun y => (B y x : ℂ) * C.condExpDown 0 (j + 1) h (fun ψ => v' ψ y) φ)
      simp only [v', hc e] at hsum
      exact hsum.symm

end Phi44.Proofs.TwoGrad
