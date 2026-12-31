module

public import SigmaModel.Proofs.Stiff.RegularFamily.Core
public import SigmaModel.Proofs.Stiff.RegularFamily.Bounds
public import SigmaModel.Proofs.Stiff.Convexity.RegularJets

/-! # The moving precision quadratic in RegularFamily (P2:L2468–2470, P2:L2643). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity
open scoped Matrix

namespace SigmaModel.RegularFamily.LocalChart

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
    (S : LocalChart D V)

local notation "P" => (g.Y × Fin (d+1) → ℝ)
local notation "Z" => EuclidCoords g.X d
local notation "J" => (Set.prod S.U (univ : Set Z))

theorem quad_smooth {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (familyQuad D V E)) J := by
  have hm : MapsTo (Prod.fst : P × Z → P) J S.U := fun _ h => h.1
  have hr (x : g.X) := S.frame_smooth hE x contDiff_fst.contDiffOn
    (((siteL x).contDiff.comp contDiff_snd).contDiffOn) hm
  exact (ContDiffOn.sum fun x _ =>
    ContDiffOn.sum fun y _ => contDiffOn_const.mul ((hr x).inner ℝ (hr y))).div_const 2

private theorem frame_expansion {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    {t : P} (ht : t ∈ S.U) (z : Z) (x : g.X) :
    D.localFrame V E (read V t) x (euclidSite z x) =
      ∑ k, z (x,k) • D.localFrame V E (read V t) x (EuclideanSpace.single k 1) := by
  obtain ⟨e, he⟩ := (S.frame hE ht x).2.1
  rw [he]
  have hz := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (euclidSite z x)
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hz
  conv_lhs => rw [← hz]
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem quad_extension {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (t : P) {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall t (2*r) ⊆ S.U) :
    ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
      ∀ s ∈ Metric.closedBall t r, ∀ z, G (s,z) = familyQuad D V E s z := by
  have hsmall : Metric.closedBall t r ⊆ S.U :=
    (Metric.closedBall_subset_closedBall (show r ≤ 2*r by linarith)).trans hsub
  have hs (x : g.X) (k : Fin d) := S.frame_smooth hE x contDiffOn_id
    (contDiffOn_const (c := EuclideanSpace.single k 1)) (mapsTo_id S.U)
  choose f hf hfe using fun x k => extend_coefficient S.isOpen (hs x k) t hr hsub
  let q := fun (x : g.X) (p : P × Z) => ∑ k, p.2 (x,k) • f x k p.1
  have hq (x : g.X) : (q x).HasTemperateGrowth := by
    apply Function.HasTemperateGrowth.sum
    intro k _
    have hproj := ((ContinuousLinearMap.proj (x,k)).comp
      (ContinuousLinearMap.snd ℝ P Z)).hasTemperateGrowth
    exact hproj.smul ((hf x k).comp (ContinuousLinearMap.fst ℝ P Z).hasTemperateGrowth)
  let G := fun p : P × Z =>
    (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (q x p) (q y p)) * (2 : ℝ)⁻¹
  refine ⟨G, ?_, fun s hs z => ?_⟩
  · exact (Function.HasTemperateGrowth.sum fun x _ => Function.HasTemperateGrowth.sum fun y _ =>
      (Function.HasTemperateGrowth.const _).mul
        ((innerSL ℝ).bilinear_hasTemperateGrowth (hq x) (hq y))).mul
          (Function.HasTemperateGrowth.const _)
  · have he (x : g.X) : q x (s,z) =
        D.localFrame V E (read V s) x (euclidSite z x) := by
      simp only [q, hfe _ _ hs]
      exact (S.frame_expansion hE (hsmall hs) z x).symm
    simp only [G, he, familyQuad, ConditionalData.quad, div_eq_mul_inv]

private def frameForm (D : ConditionalData g d) (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) :
    Z →L[ℝ] Z →L[ℝ] ℝ :=
  ∑ x, ∑ y, g.A D.φ D.incoming.K x y • (innerSL ℝ).bilinearComp
    ((e x).toContinuousLinearMap.comp (siteL x)) ((e y).toContinuousLinearMap.comp (siteL y))

private theorem frameForm_apply (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (v w : Z) :
    frameForm D e v w =
      ∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (e x (siteL x v)) (e y (siteL y w)) := by
  simp only [frameForm, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem quad_hess {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hA : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S.U, ∀ z : Z,
      ‖iteratedFDeriv ℝ 2 (familyQuad D V E t) z‖ ≤ C := by
  let C := ∑ x : g.X, ∑ y : g.X, |g.A D.φ D.incoming.K x y| *
    (‖(siteL (d := d) x)‖ * ‖(siteL (d := d) y)‖)
  have hC : 0 ≤ C := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity
  refine ⟨C, hC, fun t ht z => ?_⟩
  choose e he using fun x => (S.frame hE ht x).2.1
  let B := frameForm D e
  have hsym (v w : Z) : B v w = B w v := by
    simp only [B, frameForm_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_comm]
    exact congrArg (· * _) (congrFun (congrFun hA x) y)
  have hquad : familyQuad D V E t = fun z => B z z / 2 := by
    funext w
    simp only [B, frameForm_apply, siteL_apply, familyQuad, ConditionalData.quad, he]
  have hfirst : fderiv ℝ (familyQuad D V E t) = fun z => B z := by
    rw [hquad]
    exact funext fun w => (Setup.hasFDerivAt_form B hsym w).fderiv
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfirst, B.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [frameForm_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [C, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro y _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (e x (siteL x v)) (e y (siteL y w))
  rw [(e x).norm_map, (e y).norm_map] at h1
  have h2 := mul_le_mul ((siteL x).le_opNorm v) ((siteL y).le_opNorm w)
    (norm_nonneg _) (by positivity)
  calc
    _ ≤ |g.A D.φ D.incoming.K x y| * ((‖siteL x‖ * ‖v‖) * (‖siteL y‖ * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ = _ := by ring

end
end SigmaModel.RegularFamily.LocalChart

