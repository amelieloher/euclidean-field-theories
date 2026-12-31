module

public import Phi44Eps.Statements.S10.LatticeOperations
public import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Mathlib.Tactic.Abel

/-!
# Lattice configurations modulo translations: the changes of the index

A configuration modulo translations is its representative with the first point `0` (`pinSite`). The weights of the operations in Section 7 of the paper (lines 1801–1815, 1856–1872) are sums over
one or two sites; the operations on measures give sums over other pinned families. `operation_eq` compares the two for a bijection of the indices, and this file constructs the bijections.
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LatticeOps

/-! ### Rescaled sites -/

public theorem scaledSite_add (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  ext k
  simp [scaledSite, siteToSpace, mul_add]

public theorem scaledSite_sub (R : ℝ) (x y : Site) : scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  ext k
  simp [scaledSite, siteToSpace, mul_sub]

public theorem scaledSite_zero (R : ℝ) : scaledSite R 0 = 0 := by
  ext k
  simp [scaledSite, siteToSpace]

public theorem scaledSite_injective {R : ℝ} (hR : 0 < R) : Function.Injective (scaledSite R) := by
  intro x y h
  funext k
  have h1 := congrArg (fun z : Space => z k) h
  simpa [scaledSite, siteToSpace, hR.ne'] using h1

/-! ### Pinned families -/

variable {m : ℕ}

/-- The representative with the first point `0`. -/
@[expose] public def pinSite (x : Fin (m + 1) → Site) : PinnedFamily Site (m + 1) :=
  ⟨fun i => x i - x 0, fun i hi => by
    have h : i = 0 := Fin.ext hi
    subst h
    exact sub_self _⟩

public theorem pinSite_apply (x : Fin (m + 1) → Site) (i : Fin (m + 1)) : (pinSite x).1 i = x i - x 0 := rfl

public theorem pinned_zero (x : PinnedFamily Site (m + 1)) : x.1 0 = 0 := x.2 0 rfl

public theorem pinSite_eq {x : Fin (m + 1) → Site} {y : PinnedFamily Site (m + 1)} (c : Site) (h : ∀ i, x i = y.1 i + c) : pinSite x = y := by
  refine Subtype.ext (funext fun i => ?_)
  rw [pinSite_apply, h, h, pinned_zero, zero_add, add_sub_cancel_right]

public theorem shift_pinSite {w : (Fin (m + 1) → Site) → ℝ} (hw : ∀ x (c : Site), w (fun i => x i + c) = w x) (x : Fin (m + 1) → Site) : w (pinSite x).1 = w x := by
  rw [← hw _ (x 0)]
  simp only [pinSite_apply, sub_add_cancel]

public theorem measurable_pinConfig : Measurable (pinConfig : (Fin (m + 1) → Space) → _) := by
  unfold pinConfig
  fun_prop

public theorem pinConfig_scaled (R : ℝ) (x : Fin (m + 1) → Site) : pinConfig (fun i => scaledSite R (x i)) = fun i => scaledSite R ((pinSite x).1 i) := by
  funext i
  simp only [pinConfig, pinSite_apply, scaledSite_sub]

/-- The comparison of a sum over sites in the weights with a sum over the index `κ` of the atoms. -/
public theorem operation_eq {σ κ : Type*} (R : ℝ) (W : (Fin (m + 1) → Site) → σ → ℝ)
    (hinv : ∀ c : Site, ∃ τ : σ ≃ σ, ∀ x s, W (fun i => x i + c) (τ s) = W x s) {v : κ → ℝ} (hv : Summable fun k => |v k|) (P : κ → Fin (m + 1) → Space)
    (e : κ ≃ PinnedFamily Site (m + 1) × σ) (h : ∀ k, v k = W (e k).1.1 (e k).2) (hP : ∀ k, P k = fun i => scaledSite R ((e k).1.1 i)) :
    IsShapeWeight (fun x => ∑' s, W x s) ∧ latticeMeasure R (fun x => ∑' s, W x s) = atoms v P := by
  obtain ⟨h1, h2⟩ := atoms_fiber (W := fun x : PinnedFamily Site (m + 1) => W x.1) hv (fun x i => scaledSite R (x.1 i)) P e h hP
  refine ⟨⟨fun x c => ?_, h1⟩, h2⟩
  obtain ⟨τ, hτ⟩ := hinv c
  dsimp only
  rw [← τ.tsum_eq]
  exact tsum_congr fun s => hτ x s

end Phi44Eps.Proofs.LatticeOps
