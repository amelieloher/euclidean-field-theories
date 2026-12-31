module

public import SigmaModel.Proofs.Stiff.Convexity.Regular
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The regular minimiser and the minimum spin

P2:L2505–2506, L2547–2551. A small global minimiser of the regular potential, unique, is
the minimum spin of the incoming step read in the frame. So the centre coordinates are
within the error of the centres of it.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

/-- A tangent isometric frame fills the whole tangent space. -/
theorem frame_surjective (T : Amb (d+1)) (hT : ‖T‖ = 1) (e : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (he : ∀ a, inner ℝ T (e a) = 0) (w : Amb (d+1)) (hw : inner ℝ T w = 0) :
    ∃ a, e a = w := by
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT
    exact zero_ne_one hT
  have h1 : Module.finrank ℝ (ℝ ∙ T)ᗮ = d := by
    have := (ℝ ∙ T).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hT0, finrank_euclideanSpace_fin] at this
    omega
  let f : Amb d →ₗ[ℝ] (ℝ ∙ T)ᗮ := e.toLinearMap.codRestrict (ℝ ∙ T)ᗮ fun a =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he a)
  have hf : Function.Injective f := fun a b h => e.injective (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h1, finrank_euclideanSpace_fin])).mp hf
    ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- The coordinates with the given sites. -/
@[expose] noncomputable def ofSites {ι : Type} [Fintype ι] (ζ : ι → Amb d) :
    EuclidCoords ι d :=
  WithLp.toLp 2 (fun c => ζ c.1 c.2)

theorem siteL_ofSites {ι : Type} [Fintype ι] (ζ : ι → Amb d) (x : ι) :
    siteL x (ofSites ζ) = ζ x := rfl

namespace Setup

variable (S : Setup g d)

/-- On the small ball the regular potential is the potential of the minimum relation. -/
theorem W_eq_energy (T : Config g.X (d+1)) (hT : ∀ x, (T x : Amb (d+1)) = S.D.pred S.V x)
    (z : EuclidCoords g.X d) (zm : TangentCoords T)
    (hzm : ∀ x, (zm x : Amb (d+1)) = S.e x (siteL x z))
    (hz : ∀ x, ‖siteL x z‖ ≤ S.D.tests.τ/32) :
    S.D.W S.V S.E z = g.W S.D.φ S.D.b S.D.incoming.U S.V zm := by
  have hu : (fun x => cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)) = euclidSite z :=
    funext fun x => cut_eq_self _ S.tau_pos (hz x)
  have hn : ∀ x, ‖zm x‖ = ‖siteL x z‖ := by
    intro x
    change ‖(zm x : Amb (d+1))‖ = _
    rw [hzm, (S.e x).norm_map]
  have hq : S.D.q S.V S.E z = movingChart zm := by
    funext x
    change spinAt (S.D.pred S.V x) (S.E x)
      (cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)) =
      Real.sqrt (1 - ‖zm x‖ ^ 2) • (T x : Amb (d+1)) + (zm x : Amb (d+1))
    rw [congrFun hu x, hn x, hT x, hzm x]
    rfl
  have hu' : ∀ x, cutCoord S.D.trunc S.D.tests.τ (euclidSite z x) = euclidSite z x :=
    fun x => congrFun hu x
  unfold ConditionalData.W Grid.W
  simp only [hu']
  rw [hq]
  have hlog : (∑ x, Real.log (1 - ‖euclidSite z x‖ ^ 2)) =
      ∑ x, Real.log (1 - ‖zm x‖ ^ 2) := by
    refine sum_congr rfl fun x _ => ?_
    rw [hn x]
    rfl
  rw [hlog]
  ring

/-- A small unique global minimiser is the minimum spin. -/
theorem minimum_eq_q (Sm : Config g.X (d+1))
    (hmin : g.IsMinimum S.D.φ S.D.b S.D.tests.τ S.D.incoming.K S.D.incoming.U S.V Sm)
    (zstar : EuclidCoords g.X d) (hz : ∀ x, ‖siteL x zstar‖ ≤ S.D.tests.τ/32)
    (huniq : ∀ z, S.D.W S.V S.E z ≤ S.D.W S.V S.E zstar → z = zstar) (x : g.X) :
    (Sm x : Amb (d+1)) = S.D.q S.V S.E zstar x := by
  obtain ⟨T, hT, zm, hsmall, hSm, hle⟩ := hmin
  have hT' : ∀ x, (T x : Amb (d+1)) = S.D.pred S.V x := hT
  have hrep : ∀ x, ∃ a, S.e x a = (zm x : Amb (d+1)) := by
    intro x
    refine frame_surjective _ (S.norm_pred x) _ (S.perp x) _ ?_
    rw [← hT' x]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (zm x).property
  choose ζ hζ using hrep
  have hζn : ∀ x, ‖ζ x‖ ≤ S.D.tests.τ/32 := by
    intro x
    have h : ‖S.e x (ζ x)‖ = ‖zm x‖ := by
      rw [hζ]
      rfl
    rw [← (S.e x).norm_map, h]
    exact hsmall x
  have hmem : ∀ x, S.e x (siteL x zstar) ∈ Bg.SpinTangent (T x) := by
    intro x
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    rw [hT' x]
    exact S.perp x _
  let zs : TangentCoords T := fun x => ⟨S.e x (siteL x zstar), hmem x⟩
  have h1 := S.W_eq_energy T hT' (ofSites ζ) zm (fun x => (hζ x).symm) hζn
  have h2 := S.W_eq_energy T hT' zstar zs (fun _ => rfl) hz
  have h3 : ofSites ζ = zstar := by
    refine huniq _ ?_
    rw [h1, h2]
    refine hle zs fun x => ?_
    change ‖S.e x (siteL x zstar)‖ ≤ _
    rw [(S.e x).norm_map]
    exact hz x
  have h4 : siteL x zstar = ζ x := by
    rw [← h3, siteL_ofSites]
  have hn : ‖zm x‖ = ‖ζ x‖ := by
    change ‖(zm x : Amb (d+1))‖ = _
    rw [← hζ, (S.e x).norm_map]
  change _ = spinAt (S.D.pred S.V x) (S.E x)
    (cutCoord S.D.trunc S.D.tests.τ (euclidSite zstar x))
  rw [hSm x, cut_eq_self _ S.tau_pos (show ‖euclidSite zstar x‖ ≤ _ from hz x),
    show euclidSite zstar x = ζ x from h4]
  change Real.sqrt (1 - ‖zm x‖ ^ 2) • (T x : Amb (d+1)) + (zm x : Amb (d+1)) = _
  rw [hn, hT' x, ← hζ]
  rfl

/-- The centre coordinates are close to the minimiser. -/
theorem centre_sub_le (zstar : EuclidCoords g.X d) (x : g.X)
    (hz : ‖siteL x zstar‖ ≤ S.D.tests.τ/32) :
    ‖S.D.centreCoord S.V S.E x - siteL x zstar‖ ≤
      ‖(S.D.centres S.V x : Amb (d+1)) - S.D.q S.V S.E zstar x‖ := by
  set w := S.D.centreCoord S.V S.E x - siteL x zstar with hw
  set y := (S.D.centres S.V x : Amb (d+1)) - S.D.q S.V S.E zstar x with hy
  have hcoord : ∀ a : Amb d, inner ℝ a (S.D.centreCoord S.V S.E x) =
      inner ℝ (S.e x a) (S.D.centres S.V x : Amb (d+1)) := by
    intro a
    have hsum : a = ∑ k, a k • (WithLp.toLp 2 (Pi.single k 1) : Amb d) := by
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr a
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
      exact h.symm
    conv_rhs => rw [hsum]
    rw [map_sum, sum_inner, PiLp.inner_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left]
    change inner ℝ (S.e x (WithLp.toLp 2 (Pi.single k 1)))
      (S.D.centres S.V x : Amb (d+1)) * a k = _
    rw [mul_comm]
  have hq : ∀ a : Amb d, inner ℝ (S.e x a) (S.D.q S.V S.E zstar x) =
      inner ℝ a (siteL x zstar) := by
    intro a
    change inner ℝ (S.e x a) (spinAt (S.D.pred S.V x) (S.E x)
      (cutCoord S.D.trunc S.D.tests.τ (euclidSite zstar x))) = _
    rw [cut_eq_self _ S.tau_pos (show ‖euclidSite zstar x‖ ≤ _ from hz), spinAt,
      inner_add_right, real_inner_smul_right, real_inner_comm (S.D.pred S.V x), S.perp,
      mul_zero, zero_add]
    exact (S.e x).inner_map_map _ _
  have h1 : inner ℝ w w = inner ℝ (S.e x w) y := by
    conv_lhs => arg 3; rw [hw]
    rw [inner_sub_right, hy, inner_sub_right, hcoord, hq]
  have h2 : ‖w‖^2 ≤ ‖w‖ * ‖y‖ := by
    rw [← real_inner_self_eq_norm_sq, h1]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [(S.e x).norm_map]
  rcases eq_or_lt_of_le (norm_nonneg w) with h | h
  · rw [← h]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact h2) h

end Setup

end SigmaModel.ConditionalConvexity
