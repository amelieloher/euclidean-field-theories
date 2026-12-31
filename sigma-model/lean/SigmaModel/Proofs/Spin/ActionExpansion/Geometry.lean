module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Support geometry for SpinActionExpansion

L3477 places a coarse argument at its block origin for the exponential
coefficient weight. A translated local support has uniformly bounded overlap.
-/

public section

open scoped Matrix

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem dist_le_lift {G : Type} [AddCommGroup G] (T : Periods G) {x y : G} {z : Lattice}
    (hz : T.proj z = y - x) : T.dist x y ≤ euclNorm z := by
  unfold Periods.dist
  let v : {v : Lattice // T.proj v = y - x} := ⟨z, hz⟩
  refine ciInf_le ⟨0, ?_⟩ v
  rintro _ ⟨v, rfl⟩
  exact Real.sqrt_nonneg _

theorem dist_le_offset_sub {G : Type} [AddCommGroup G] (T : Periods G) (x : G)
    (a b : Lattice) :
    T.dist (x + T.proj a) (x + T.proj b) ≤ euclNorm (b - a) := by
  apply dist_le_lift
  rw [map_sub, add_sub_add_left_eq_sub]

/-- The fine site representing a coarse index in the action coefficient weight. -/
@[expose] def projectedBlockOrigin {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (g : StepGrid) (T : Periods G) (U : Periods H) (y : H) : G :=
  T.proj (g.mat *ᵥ U.lift y)

theorem projectedBlockOrigin_injective {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g : StepGrid} {T : Periods G} {U : Periods H} (hg : g.IsLawful)
    (hTU : T.IsCoarse g U) : Function.Injective (projectedBlockOrigin g T U) := by
  intro y z he
  have hp : T.proj (g.mat *ᵥ (U.lift y - U.lift z)) = 0 := by
    rw [Matrix.mulVec_sub, map_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨v, hv, hv'⟩ := (hTU _).mp hp
  have hi (w : Lattice) : g.index (g.mat *ᵥ w) = w := by
    simpa [hg.origin] using hg.index_add (0 : Lattice) w
  have h : U.lift y - U.lift z = v := by
    simpa only [hi] using congrArg g.index hv'
  have hproj := congrArg U.proj h
  rwa [map_sub, U.proj_lift, U.proj_lift, hv, sub_eq_zero] at hproj

end

end SigmaModel.SpinActionExpansion
