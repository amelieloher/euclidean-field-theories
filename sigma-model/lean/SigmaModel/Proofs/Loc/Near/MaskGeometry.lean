module

public import SigmaModel.Proofs.Loc.Near.FrozenMasks
public import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import Mathlib.Tactic.Linarith

/-! Centres of omitted kinetic squares for `LocDerivativeNear` (L3008).
The planar midpoint calculation follows sigma-model's
`SigmaModel/Proofs/Loc/SiteSums/KineticGeometry.lean`. -/

public section

namespace SigmaModel.LocNear

open LocSiteSums

private theorem midpoint_lower (e f : Bond 0) :
    (stepNorm (toLattice f.1 - toLattice e.1) : ℝ) ≤ bondDist e f + 1 := by
  obtain ⟨⟨e₁, e₂⟩, μ⟩ := e
  obtain ⟨⟨f₁, f₂⟩, ν⟩ := f
  let a := ((coordInt e₁ - coordInt f₁ : ℤ) : ℝ)
  let b := ((coordInt e₂ - coordInt f₂ : ℤ) : ℝ)
  have hnorm : (stepNorm (toLattice (f₁, f₂) - toLattice (e₁, e₂)) : ℝ) = |a| + |b| := by
    change (((coordInt f₁ - coordInt e₁).natAbs + (coordInt f₂ - coordInt e₂).natAbs : ℕ) :
      ℝ) = _
    dsimp only [a, b]
    rw [← neg_sub (coordInt f₁) (coordInt e₁), ← neg_sub (coordInt f₂) (coordInt e₂)]
    simp [abs_sub_comm]
  rw [hnorm]
  have h (s t : ℝ) : |s| ≤ |s + t| + |t| := by
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (s + t) (-t)
  change |a| + |b| ≤ |a + ((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2| +
    |b + ((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2| + 1
  fin_cases μ <;> fin_cases ν <;> norm_num <;>
    linarith [h a (1 / 2), h a (-1 / 2), h b (1 / 2), h b (-1 / 2)]

theorem mask_eq_one_near {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (q : Config G n) (e : EdgeOf G) (x : G) {R u d r : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hd : (T.graphDist x e.1 : ℝ) ≤ d)
    (hr : d + R * Real.log (2 / u) + 1 ≤ r)
    (hshort : ∀ f : EdgeOf G,
      (min (T.graphDist x f.1) (T.graphDist x (T.tip f)) : ℝ) ≤ r → ‖T.diff q f‖ ≤ u) :
    T.mask R u q e = 1 := by
  unfold Periods.mask
  apply ite_eq_left
  intro f
  let D := bondDist (T.liftBond e) f
  by_cases h : R * Real.log (2 / u) ≤ D
  · have h' : Real.log (2 / u) ≤ D / R :=
      (le_div_iff₀ hR).mpr (by rwa [mul_comm])
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h') hu.le
    rw [Real.exp_log (by positivity : 0 < 2 / u), mul_div_assoc',
      mul_div_cancel_left₀ _ hu.ne'] at hm
    exact (plane_chord_le_two _ _).trans hm
  · let y := T.proj (toLattice f.1)
    have hl : T.proj (toLattice (T.liftBond e).1) = e.1 := by
      simp only [Periods.liftBond, toLattice_toPlane, T.proj_lift]
    have hproj : T.proj (toLattice f.1 - toLattice (T.liftBond e).1) = y - e.1 := by
      rw [map_sub, hl]
    have hhead : (T.graphDist e.1 y : ℝ) ≤ D + 1 :=
      (Nat.cast_le.mpr (ObsLoads.graphDist_le T hproj)).trans (midpoint_lower _ _)
    have htri : (T.graphDist x y : ℝ) ≤ T.graphDist x e.1 + T.graphDist e.1 y := by
      exact_mod_cast ObsLoads.graphDist_triangle T x e.1 y
    have hy : (T.graphDist x y : ℝ) ≤ r := by linarith [lt_of_not_ge h]
    rw [plane_chord]
    refine (hshort (y, f.2) ((min_le_left _ _).trans hy)).trans ?_
    exact le_mul_of_one_le_right hu.le
      (Real.one_le_exp (div_nonneg (by unfold bondDist; positivity) hR.le))

end SigmaModel.LocNear
