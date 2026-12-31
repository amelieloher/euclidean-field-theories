module

public import SigmaModel.Defs.Obs.Torus
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Reindexing of square-period fibres and finite partitions, P2:L3238. -/

public section

namespace SigmaModel.PredMatrices

/-- Parametrization of all lifts of a residue by integer translations. -/
@[expose] noncomputable def squareFibre (R : ℕ) [NeZero R] (x : Lattice) (r : Site R R)
    (hx : (Periods.square R R).proj x = r) :
    Lattice ≃ {v : Lattice // (Periods.square R R).proj v = r} :=
  Equiv.ofBijective (fun z => ⟨x + R • z, by
    rw [map_add, map_nsmul]
    change (Periods.square R R).proj x + R •
      ((z 0 : ZMod R), (z 1 : ZMod R)) = _
    rw [hx]
    simp [Prod.smul_def]⟩) (by
    constructor
    · intro z w h
      have hz := congrArg Subtype.val h
      have hR : (R : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne R
      funext j
      have hj := congrFun hz j
      change x j + (R : ℤ) * z j = x j + (R : ℤ) * w j at hj
      exact mul_left_cancel₀ hR (add_left_cancel hj)
    · intro v
      have h (j : Fin 2) : (R : ℤ) ∣ (v.val j - x j) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sub]
        have hv := v.property.trans hx.symm
        change ((v.val 0 : ZMod R), (v.val 1 : ZMod R)) =
          ((x 0 : ZMod R), (x 1 : ZMod R)) at hv
        fin_cases j
        · change (v.val 0 : ZMod R) - (x 0 : ZMod R) = 0
          exact sub_eq_zero.mpr (congrArg Prod.fst hv)
        · change (v.val 1 : ZMod R) - (x 1 : ZMod R) = 0
          exact sub_eq_zero.mpr (congrArg Prod.snd hv)
      choose z hz using h
      refine ⟨z, Subtype.ext ?_⟩
      funext j
      change x j + (R : ℤ) * z j = v.val j
      linarith [hz j])

@[simp] theorem squareFibre_val (R : ℕ) [NeZero R] (x : Lattice) (r : Site R R)
    (hx : (Periods.square R R).proj x = r) (z : Lattice) :
    (squareFibre R x r hx z).val = x + R • z := rfl

/-- A finite partition of a real series with summable fibres can be summed by fibres. -/
theorem hasSum_of_finite_fibres {X Y : Type*} [Fintype Y] (p : X → Y)
    (f : X → ℝ) (s : Y → ℝ)
    (hs : ∀ y, HasSum (fun x : {x : X // p x = y} => f x.val) (s y)) :
    HasSum f (∑ y, s y) := by
  let e := Equiv.sigmaFiberEquiv p
  have hn : Summable (fun a : Sigma fun y : Y => {x : X // p x = y} => |f (e a)|) := by
    apply (summable_sigma_of_nonneg fun _ => abs_nonneg _).mpr
    exact ⟨fun y => (hs y).summable.abs, Summable.of_finite⟩
  have h := HasSum.sigma_of_hasSum (hasSum_fintype s) hs hn.of_abs
  exact e.hasSum_iff.mp h

end SigmaModel.PredMatrices
