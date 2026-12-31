module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Compact.PassExtension.Calculus
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartGeometry

/-!
# Conditional coordinates for ConditionalLocalMinimum
P2:L2465–2472, L3122–3125. Linear coordinate changes preserve the site labels.
-/

public section

open scoped ENat

namespace SigmaModel.ConditionalLocalMinimum

open Compact Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

@[expose] def poleConfig (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) : Config g.X (d+1) :=
  fun x => ⟨D.pred V x, mem_sphere_zero_iff_norm.mpr (hE x).1⟩

@[expose] def tangentFrame {T : Config g.X (d+1)} (E : Frame d g.X)
    (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E) (x : g.X) :
    Amb d ≃ₗᵢ[ℝ] Bg.SpinTangent (T x) := by
  let e := Classical.choose (hE x).2.1
  have he : E x = e := Classical.choose_spec (hE x).2.1
  let f := e.toLinearMap.codRestrict (Bg.SpinTangent (T x)) (fun v =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he ▸ (hE x).2.2 v))
  let i : Amb d →ₗᵢ[ℝ] Bg.SpinTangent (T x) := ⟨f, e.norm_map⟩
  apply i.toLinearIsometryEquiv
  rw [finrank_euclideanSpace_fin]
  have h := Bg.HarmonicsZonal.tangent_finrank (T x)
  omega

@[simp] theorem tangentFrame_apply {T : Config g.X (d+1)} (E : Frame d g.X)
    (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E) (x : g.X) (v : Amb d) :
    (tangentFrame E hE x v : Amb (d+1)) = E x v :=
  congrFun (Classical.choose_spec (hE x).2.1).symm v

@[expose] def chartEquiv {T : Config g.X (d+1)} (E : Frame d g.X)
    (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E) :
    EuclidCoords g.X d ≃L[ℝ] TangentCoords T :=
  ((LinearEquiv.curry ℝ ℝ g.X (Fin d)).trans (LinearEquiv.piCongrRight fun x =>
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans
      (tangentFrame E hE x).toLinearEquiv)).toContinuousLinearEquiv

theorem chartEquiv_apply {T : Config g.X (d+1)} (E : Frame d g.X)
    (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E) (z : EuclidCoords g.X d) (x : g.X) :
    chartEquiv E hE z x = tangentFrame E hE x (euclidSite z x) := rfl

theorem chartEquiv_norm {T : Config g.X (d+1)} {E : Frame d g.X}
    (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E) (z : EuclidCoords g.X d) (x : g.X) :
    ‖chartEquiv E hE z x‖ = ‖euclidSite z x‖ := by
  rw [chartEquiv_apply, LinearIsometryEquiv.norm_map]

theorem cutCoord_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cutCoord (d := d) χ τ) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => χ.f (s / τ)) :=
    χ.smooth.comp (contDiff_id.div_const τ)
  exact (CompactPass.smooth_norm_flat h (r := τ / 32) (by positivity)
    (fun t _ ht => χ.one _ ((div_le_iff₀ hτ).mpr (by linarith)))).smul contDiff_id

theorem cutCoord_bound (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (z : Amb d) : ‖cutCoord χ τ z‖ ≤ τ / 16 := by
  rw [cutCoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.bounds _).1]
  by_cases h : τ / 16 ≤ ‖z‖
  · rw [χ.zero _ ((le_div_iff₀ hτ).mpr (by linarith)), zero_mul]
    positivity
  · exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans (le_of_not_ge h)

end

end SigmaModel.ConditionalLocalMinimum

