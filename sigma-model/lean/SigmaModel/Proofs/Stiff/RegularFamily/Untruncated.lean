module

public import SigmaModel.Proofs.Stiff.RegularFamily.Core
public import SigmaModel.Proofs.Stiff.RegularFamily.Bounds
public import SigmaModel.Proofs.Stiff.Convexity.Site
public import SigmaModel.Proofs.Stiff.Convexity.Penalty
public import SigmaModel.Proofs.Stiff.Interpolation.Geometry

/-! # Growth of the untruncated terms in RegularFamily (P2:L2468–2489, P2:L2635). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity
open scoped Matrix

namespace SigmaModel.RegularFamily

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "P" => (g.Y × Fin (d+1) → ℝ)
local notation "Z" => EuclidCoords g.X d

namespace LocalChart

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} (S : LocalChart D V)

local notation "J" => (Set.prod S.U (univ : Set Z))

@[expose] def centre (E : Frame d g.X) (x : g.X) (t : P) : Amb d :=
  D.centreCoord (read V t) (D.localFrame V E (read V t)) x

theorem centre_smooth {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ)
    (hC : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun V' => (D.centres V' x : Amb (d+1))))
      (ambientChart (chart (4*D.tests.τ)))) (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (centre (D := D) (V := V) E x) S.U := by
  have hm : MapsTo (coarseMap g.Y (d+1)) S.U (ambientChart (chart (4*D.tests.τ))) := by
    intro t ht
    obtain ⟨hn, h⟩ := S.subset_fieldDomain ht
    exact ⟨hn, fun b => (h b).trans (by linarith)⟩
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => (D.centres (read V t) x : Amb (d+1))) S.U := by
    apply ((hC x).comp (coarseMap g.Y (d+1)).contDiff.contDiffOn hm).congr
    intro t ht
    have hne := S.nonzero ht
    rw [Function.comp_apply, coarseMap_apply, normalizedExtension, dite_eq_left hne,
      read, dite_eq_left hne]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun k => ?_)
  exact (S.frame_smooth hE x contDiffOn_id contDiffOn_const (fun _ h => h)).inner ℝ hs

theorem centre_small {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    {t : P} (ht : t ∈ S.U) (x : g.X)
    (hclose : ‖(D.centres (read V t) x : Amb (d+1)) - D.pred (read V t) x‖ ≤ 1/4) :
    ‖centre (D := D) (V := V) E x t‖ ≤ 1/4 := by
  obtain ⟨e, he⟩ := (S.frame hE ht x).2.1
  have htan : ∀ u, inner ℝ (D.pred (read V t) x) (e u) = 0 := by
    rw [← he]
    exact (S.frame hE ht x).2.2
  unfold centre ConditionalData.centreCoord
  rw [he]
  exact (ConditionalInterpolation.frame_coord_le e htan).trans hclose

/-- The height of a centre above its tangent coordinates. -/
@[expose] def height (E : Frame d g.X) (x : g.X) (t : P) : ℝ :=
  Real.sqrt (1 - ‖centre (D := D) (V := V) E x t‖^2)

theorem height_smooth {E : Frame d g.X} {x : g.X}
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) (centre (D := D) (V := V) E x) S.U)
    (hv : ∀ t ∈ S.U, ‖centre (D := D) (V := V) E x t‖ ≤ 1/4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (height (D := D) (V := V) E x) S.U := by
  exact (contDiffOn_const.sub (hc.norm_sq ℝ)).sqrt fun t ht => by
    nlinarith [hv t ht, norm_nonneg (centre (D := D) (V := V) E x t)]

theorem sites_smooth {E : Frame d g.X}
    (hc : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (centre (D := D) (V := V) E x) S.U)
    (hv : ∀ t ∈ S.U, ∀ x, ‖centre (D := D) (V := V) E x t‖ ≤ 1/4)
    {m : ℕ} {l₀ l₁ l₂ l₃ : ℝ}
    (hpen : Density (penDensity D.tests D.penCut) l₀ l₁)
    (hwall : Density (wallDensity D.tests D.wallCut m) l₂ l₃) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (familySites D V E m)) J := by
  apply ContDiffOn.sum
  intro x _
  have hm : MapsTo (Prod.fst : P × Z → P) J S.U := fun _ h => h.1
  have h1 := (S.height_smooth (hc x) (fun t ht => hv t ht x)).comp contDiff_fst.contDiffOn hm
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × Z => siteL (d := d) x p.2) :=
    (siteL x).contDiff.comp contDiff_snd
  have h3 := (hc x).comp contDiff_fst.contDiffOn hm
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : P × Z => radialChord D.radial (euclidSite p.2 x)
        (centre (D := D) (V := V) E x p.1)) J := by
    rw [show (fun p : P × Z => radialChord D.radial (euclidSite p.2 x)
      (centre (D := D) (V := V) E x p.1)) = fun p => chordFun D.radial
      (centre (D := D) (V := V) E x p.1) (siteL x p.2) from
        funext fun p => radialChord_eq _ _ _]
    unfold chordFun
    exact (contDiffOn_const.sub h1 |>.add
      (h1.mul ((radialNorm_contDiff D.radial).comp h2).contDiffOn)).sub (h3.inner ℝ h2.contDiffOn)
  simp only [penExtension_eq, wallApprox_eq]
  exact ((contDiff_twicePrim hpen.smooth).comp_contDiffOn hs).add
    (((contDiff_twicePrim hwall.smooth).comp_contDiffOn hs).div_const D.b)

/-- The truncated potential uses the same centre coordinates in both site profiles. -/
theorem sites_extension {E : Frame d g.X}
    (hc : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (centre (D := D) (V := V) E x) S.U)
    (hv : ∀ t ∈ S.U, ∀ x, ‖centre (D := D) (V := V) E x t‖ ≤ 1/4)
    {m : ℕ} {l₀ l₁ l₂ l₃ : ℝ}
    (hpen : Density (penDensity D.tests D.penCut) l₀ l₁)
    (hwall : Density (wallDensity D.tests D.wallCut m) l₂ l₃)
    (t : P) {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall t (2*r) ⊆ S.U) :
    ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
      ∀ s ∈ Metric.closedBall t r, ∀ z, G (s,z) = familySites D V E m s z := by
  choose v hvg hve using fun x => extend_coefficient S.isOpen (hc x) t hr hsub
  choose a hag hae using fun x =>
    extend_coefficient S.isOpen (S.height_smooth (hc x) (fun s hs => hv s hs x)) t hr hsub
  let F := fun (x : g.X) (p : P × Z) => 1 - a x p.1 +
    a x p.1 * radialNorm D.radial (siteL x p.2) - inner ℝ (v x p.1) (siteL x p.2)
  have hF (x : g.X) : (F x).HasTemperateGrowth := by
    have h1 := (hag x).comp (ContinuousLinearMap.fst ℝ P Z).hasTemperateGrowth
    have h2 := ((siteL (d := d) x).comp (ContinuousLinearMap.snd ℝ P Z)).hasTemperateGrowth
    have h3 := (hvg x).comp (ContinuousLinearMap.fst ℝ P Z).hasTemperateGrowth
    exact ((Function.HasTemperateGrowth.const _).sub h1 |>.add
      (h1.mul ((radialNorm_temperate D.radial).comp h2))).sub
      ((innerSL ℝ).bilinear_hasTemperateGrowth h3 h2)
  let G := fun p : P × Z => ∑ x, (twicePrim (penDensity D.tests D.penCut) (F x p) +
    twicePrim (wallDensity D.tests D.wallCut m) (F x p) * D.b⁻¹)
  refine ⟨G, Function.HasTemperateGrowth.sum (fun x _ => ?_), fun s hs z => ?_⟩
  · exact (hpen.temperate.comp (hF x)).add
      ((hwall.temperate.comp (hF x)).mul (Function.HasTemperateGrowth.const D.b⁻¹))
  · apply Finset.sum_congr rfl
    intro x _
    simp only [F, hae x hs, hve x hs, height, siteL_apply, radialChord_eq, chordFun,
      penExtension_eq, wallApprox_eq, div_eq_mul_inv]
    rfl

end LocalChart
end
end SigmaModel.RegularFamily


