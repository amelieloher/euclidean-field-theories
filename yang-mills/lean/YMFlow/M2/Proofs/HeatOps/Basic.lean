module

public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Series.Series02

/-!
# x.heatops, basic tools: the anchored sums, diameters, products of sums
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem tsum_sub_eq_anch {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (Φ : (Fin d → X × LieIdx N) → ℝ≥0∞) (x : X) (j : Fin d) :
    ∑' u : {u : Fin d → X × LieIdx N // (u j).1 = x},
      ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (u.1 k).1))) * Φ u.1 = Lib.Series.anch pos r Φ x j := by
  rw [← (Lib.Series.slotPairEquiv (N := N) x j).symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun es => ?_
  rw [tsum_fintype, Finset.mul_sum]
  rfl

/-- The anchored sum of a sum, as one sum. -/
theorem anch_tsum_eq {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ} {T : Type}
    (Ψ : (Fin d → X × LieIdx N) → T → ℝ≥0∞) (x : X) (i : Fin d) :
    Lib.Series.anch pos r (fun u => ∑' t, Ψ u t) x i = ∑' q : ({es : Fin d → X // es i = x} × (Fin d → LieIdx N)) × T,
      ENNReal.ofReal (Real.exp (r * posDiam pos q.1.1.1)) * Ψ (fun k => (q.1.1.1 k, q.1.2 k)) q.2 := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine tsum_congr fun es => ?_
  rw [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← ENNReal.tsum_mul_left]

/-- The sum over all tuples, by the link at the slot `j`. -/
theorem tsum_fiber {X : Type} {d : ℕ} (f : (Fin d → X × LieIdx N) → ℝ≥0∞) (j : Fin d) :
    ∑' u, f u = ∑' y : X, ∑' u : {u : Fin d → X × LieIdx N // (u j).1 = y}, f u.1 := by
  rw [← (Equiv.sigmaFiberEquiv fun u : Fin d → X × LieIdx N => (u j).1).tsum_eq, ENNReal.tsum_sigma']
  rfl

theorem summable_comp_of_kernANorm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {r : ℝ}
    (hr : 0 ≤ r) {d : ℕ} {F : (Fin d → X × LieIdx N) → ℝ} (hF : kernANorm pos r F ≠ ⊤) (x : X) (j : Fin d)
    {ι : Type} (φ : ι → (Fin d → X × LieIdx N)) (hφ : Injective φ) (hj : ∀ i, (φ i j).1 = x) :
    Summable fun i => F (φ i) :=
  Lib.Series.summable_of_enorm (ne_top_of_le_ne_top hF ((Lib.Series.tsum_le_anch pos hr (fun u => ‖F u‖ₑ) x j φ hφ hj).trans
    (Lib.Series.anch_le_kernANorm pos r F x j)))

/-! ## Diameters -/

theorem posDiam_comp_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {d d' : ℕ} (es : Fin d → X)
    (f : Fin d' → Fin d) : posDiam pos (es ∘ f) ≤ posDiam pos es :=
  Lib.Poly.posDiam_le pos _ fun a b => Lib.LatticeSym.pdist_le_posDiam pos es (f a) (f b)

theorem posDiam_comp_perm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {d : ℕ} (es : Fin d → X)
    (σ : Equiv.Perm (Fin d)) : posDiam pos (es ∘ σ) = posDiam pos es := by
  refine le_antisymm (posDiam_comp_le pos es σ) ?_
  have h := posDiam_comp_le pos (es ∘ σ) σ.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h

/-! ## The laws of the distance -/

/-! ## Products of sums -/

end YMFlow.M2.Proofs.HeatOps
