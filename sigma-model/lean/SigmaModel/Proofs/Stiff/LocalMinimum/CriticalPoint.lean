module

public import SigmaModel.Proofs.Stiff.LocalMinimum.Cutoff
public import SigmaModel.Proofs.Stiff.LocalMinimum.Uncut
public import SigmaModel.Proofs.Stiff.LocalMinimum.ForceDifference

/-!
# Stationarity of the clipped potential
ConditionalLocalMinimum, P2:L2465–2472 and L3122.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact Stiff Filter ContinuousLinearMap
open scoped Matrix

noncomputable section

variable {g : Grid} {d : ℕ} {T : Config g.X (d+1)}

private theorem clipped_split {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (hT : ∀ x, D.pred V x = (T x : Amb (d+1))) :
    D.W V E ∘ (chartEquiv E hE).symm =
      tangentQuad T (g.A D.φ D.incoming.K) +
        (g.W D.φ D.b D.incoming.U V - tangentQuad T (g.A D.φ D.incoming.K)) ∘
          tangentCut D.trunc D.tests.τ T := by
  let L := chartEquiv E hE
  funext z
  change D.W V E (L.symm z) =
    tangentQuad T _ z + (g.W _ _ _ _ (tangentCut _ _ T z) -
      tangentQuad T _ (tangentCut _ _ T z))
  rw [cutoff_decomposition hE hT]
  have h (x : g.X) : tangentFrame E hE x (euclidSite (L.symm z) x) = z x := by
    rw [← chartEquiv_apply]
    exact congrFun (L.apply_symm_apply z) x
  have he (x : g.X) : E x (euclidSite (L.symm z) x) = (z x : Amb (d+1)) := by
    rw [← h x, tangentFrame_apply]
  have hc (x : g.X) : E x (cutCoord D.trunc D.tests.τ (euclidSite (L.symm z) x)) =
      (tangentCut D.trunc D.tests.τ T z x : Amb (d+1)) := by
    rw [tangentCut_eq D.trunc D.tests.τ hE, ← h x, LinearIsometryEquiv.symm_apply_apply,
      tangentFrame_apply]
  change _ + D.quad E (euclidSite (L.symm z)) -
    D.quad E (fun x => cutCoord D.trunc D.tests.τ (euclidSite (L.symm z) x)) = _
  simp only [ConditionalData.quad, tangentQuad, CompactForce.ambientQuadratic, he, hc]
  ring

theorem clipped_stationary {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (hT : ∀ x, D.pred V x = (T x : Amb (d+1))) (zstar : EuclidCoords g.X d)
    (hmin : ∀ z, D.W V E zstar ≤ D.W V E z)
    (hcut : DifferentiableAt ℝ (tangentCut D.trunc D.tests.τ T) (chartEquiv E hE zstar))
    (hR : DifferentiableAt ℝ (g.W D.φ D.b D.incoming.U V -
      tangentQuad T (g.A D.φ D.incoming.K))
      (tangentCut D.trunc D.tests.τ T (chartEquiv E hE zstar))) :
    let z := chartEquiv E hE zstar
    let u := tangentCut D.trunc D.tests.τ T z
    let Q := tangentQuad T (g.A D.φ D.incoming.K)
    let R := g.W D.φ D.b D.incoming.U V - Q
    ∀ v : TangentCoords T, fderiv ℝ Q z v =
      -fderiv ℝ R u (fderiv ℝ (tangentCut D.trunc D.tests.τ T) z v) := by
  dsimp only
  let L := chartEquiv E hE
  let W := D.W V E ∘ L.symm
  have h : IsLocalMin W (L zstar) := (show IsMinOn W Set.univ (L zstar) from
    fun z _ => by simpa [W] using hmin (L.symm z)).isLocalMin univ_mem
  intro v
  have he : fderiv ℝ W (L zstar) = 0 := h.fderiv_eq_zero
  change fderiv ℝ (D.W V E ∘ (chartEquiv E hE).symm) (L zstar) = 0 at he
  rw [clipped_split hE hT, fderiv_add ((tangentQuad_smooth T _).differentiable (by decide) _)
    (hR.comp _ hcut), fderiv_comp _ hR hcut] at he
  have hh := congrArg (fun L : TangentCoords T →L[ℝ] ℝ => L v) he
  simp only [add_apply, comp_apply, zero_apply] at hh
  linarith

theorem residual_force {D : ConditionalData g d} {V : Config g.Y (d+1)} {r C C₀ s : ℝ}
    (hA : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    (u : TangentCoords T)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (g.W D.φ D.b D.incoming.U V - tangentQuad T (g.A D.φ D.incoming.K))
        (t • u))
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y (v : Bg.SpinTangent (T x))
      (w : Bg.SpinTangent (T y)), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (g.W D.φ D.b D.incoming.U V - tangentQuad T (g.A D.φ D.incoming.K))
        (t • u) ![Pi.single x v, Pi.single y w]| ≤
        C * D.tests.τ^2 * Real.exp (-r * siteDist (g.index x) (g.index y)))
    (hf : ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |fderiv ℝ (g.W D.φ D.b D.incoming.U V) 0 (Pi.single x v)| ≤
        C₀*(g.majorant s V x)^3) :
    ∀ x (v : Bg.SpinTangent (T x)),
      |fderiv ℝ (g.W D.φ D.b D.incoming.U V - tangentQuad T (g.A D.φ D.incoming.K))
        u (Pi.single x v)| ≤
        (C₀*(g.majorant s V x)^3 + ∑ y, (C * D.tests.τ^2 *
          Real.exp (-r * siteDist (g.index x) (g.index y))) * ‖u y‖) * ‖v‖ := by
  let Q := tangentQuad T (g.A D.φ D.incoming.K)
  let R := g.W D.φ D.b D.incoming.U V - Q
  let K (x y : g.X) := C * D.tests.τ^2 * Real.exp (-r * siteDist (g.index x) (g.index y))
  have hQ0 (v : TangentCoords T) : fderiv ℝ Q 0 v = 0 := by
    rw [tangentQuad_fderiv_hess T _ hA, map_zero, zero_apply]
  have hR0 : ContDiffAt ℝ 2 R 0 := by simpa using hR 0 (by norm_num)
  have hW0 : ContDiffAt ℝ 2 (g.W D.φ D.b D.incoming.U V (T := T)) 0 := by
    have hh := hR0.add (tangentQuad_smooth T (g.A D.φ D.incoming.K)).contDiffAt
    have he : (fun z => R z + Q z) = g.W D.φ D.b D.incoming.U V (T := T) := by
      funext z
      change (_ - Q z) + Q z = _
      exact sub_add_cancel _ _
    rw [← he]
    exact hh
  intro x v
  have h1 := force_difference R u hR K (fun t ht i j w w' hw hw' => by
    simpa only [K, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bg.PathGeometry.dist_comm (g.index j) (g.index i)] using hH t ht i j w w' hw hw') x v
  have h0 : |fderiv ℝ R 0 (Pi.single x v)| ≤ C₀ * (g.majorant s V x)^3 * ‖v‖ := by
    rw [show R = g.W D.φ D.b D.incoming.U V (T := T) - Q by rfl,
      fderiv_sub (hW0.differentiableAt (by decide))
      ((tangentQuad_smooth T _).differentiable (by decide) _), sub_apply, hQ0, sub_zero]
    exact scale_force _ x (hf x) v
  change |fderiv ℝ R u (Pi.single x v)| ≤ _
  calc
    _ ≤ |fderiv ℝ R u (Pi.single x v) - fderiv ℝ R 0 (Pi.single x v)| +
        |fderiv ℝ R 0 (Pi.single x v)| := by
      simpa using abs_sub_le (fderiv ℝ R u (Pi.single x v)) (fderiv ℝ R 0 (Pi.single x v)) 0
    _ ≤ _ := (add_le_add h1 h0).trans_eq (by dsimp [K]; ring)

end

end SigmaModel.ConditionalLocalMinimum
