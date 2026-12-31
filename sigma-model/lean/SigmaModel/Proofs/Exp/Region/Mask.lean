module

public import SigmaModel.Proofs.Exp.Region.Read
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Masks for RegionFree (L1501, L1471)

A fine energy mask can only inspect bonds at distance at most
(R_* \log(2/u)), since every spin chord is at most two.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

/-- The distance between bond bases is at most the midpoint distance plus one.
The coordinate calculation is the one used in Loc/SiteSums/KineticGeometry.lean. -/
private theorem midpoint_lower (e f : Bond 0) :
    (stepNorm (toLattice f.1 - toLattice e.1) : ℝ) ≤ bondDist e f + 1 := by
  obtain ⟨⟨e₁,e₂⟩,μ⟩ := e
  obtain ⟨⟨f₁,f₂⟩,ν⟩ := f
  let a := ((coordInt e₁ - coordInt f₁ : ℤ) : ℝ)
  let b := ((coordInt e₂ - coordInt f₂ : ℤ) : ℝ)
  have hn : (stepNorm (toLattice (f₁,f₂) - toLattice (e₁,e₂)) : ℝ) = |a| + |b| := by
    change (((coordInt f₁ - coordInt e₁).natAbs +
      (coordInt f₂ - coordInt e₂).natAbs : ℕ) : ℝ) = _
    dsimp only [a,b]
    rw [← neg_sub (coordInt f₁) (coordInt e₁),← neg_sub (coordInt f₂) (coordInt e₂)]
    simp [abs_sub_comm]
  rw [hn]
  have hh (s t : ℝ) : |s| ≤ |s + t| + |t| := by
    simpa only [add_neg_cancel_right,abs_neg] using abs_add_le (s + t) (-t)
  change |a| + |b| ≤ |a + ((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2| +
    |b + ((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2| + 1
  fin_cases μ <;> fin_cases ν <;> norm_num <;>
    linarith [hh a (1 / 2),hh a (-1 / 2),hh b (1 / 2),hh b (-1 / 2)]

include h

theorem mask_eq {a : Lattice} (ha : Core X C a) {e : EdgeOf G}
    (he : Close X.T a (X.T.bondPlace e) (X.M / 8 : ℝ))
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.T.mask X.S.rStar X.u q e = X.T.mask X.S.rStar X.u q' e := by
  classical
  unfold Periods.mask
  congr 1
  apply propext
  apply forall_congr'
  intro f
  let D := bondDist (X.T.liftBond e) f
  by_cases hd : X.S.rStar * Real.log (2 / X.u) ≤ D
  · have he : Real.log (2 / X.u) ≤ D / X.S.rStar := (le_div_iff₀ hR).mpr
      (by simpa only [mul_comm] using hd)
    have hexp := Real.exp_le_exp.mpr he
    rw [Real.exp_log (by positivity : 0 < 2 / X.u)] at hexp
    have htwo : 2 ≤ X.u * Real.exp (D / X.S.rStar) := by
      rw [div_le_iff₀ hu] at hexp
      linarith [show X.u * Real.exp (D / X.S.rStar) =
        Real.exp (D / X.S.rStar) * X.u by ring]
    exact iff_of_true ((LocSiteSums.plane_chord_le_two _ _).trans htwo)
      ((LocSiteSums.plane_chord_le_two _ _).trans htwo)
  · let y := X.T.proj (toLattice f.1)
    have hproj : X.T.proj (toLattice f.1 - toLattice (X.T.liftBond e).1) = y - e.1 := by
      simp [y,Periods.liftBond,LocSiteSums.toLattice_toPlane,X.T.proj_lift]
    have hdist : X.T.dist e.1 y ≤ D + 1 :=
      (ObsTorus.dist_le X.T hproj).trans
        ((ObsLoads.euclNorm_le_stepNorm _).trans (midpoint_lower _ _))
    have hbase := he.trans (fine_base X.T e)
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
    have hy := hbase.trans (site_close X.T hdist)
    have hyU : y ∈ X.sites (readBlocks X C) :=
      h.site_near ha (hy.mono (by linarith [h.scale]))
    have ht : X.T.dist y (y + X.T.step f.2) ≤ 1 := by
      refine (ObsTorus.dist_le X.T (z := unitStep f.2) (by simp [Periods.step])).trans ?_
      exact (ObsEnergy.unit_length _).le
    have htU : y + X.T.step f.2 ∈ X.sites (readBlocks X C) :=
      h.site_near ha ((hy.trans (site_close X.T ht)).mono (by linarith [h.scale]))
    unfold bondDiff Periods.extend
    rw [LocSiteSums.planeTip_proj,h.localQ _ htU,h.localQ _ hyU]

end SigmaModel.ExpRegion.ReadContext
