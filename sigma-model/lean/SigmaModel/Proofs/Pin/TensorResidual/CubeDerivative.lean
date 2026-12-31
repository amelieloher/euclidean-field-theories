module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeError
public import SigmaModel.Proofs.Pin.TensorResidual.FrameData
public import SigmaModel.Proofs.Pin.SourceDivergence.ErrorDerivatives

/-! Physical first derivatives of the joint-divergence error on the original
output cube, using both normal translations, L4438–L4457. -/

public section

namespace SigmaModel.PinTensorResidual

open Bg Filter LiftUncutSmoothProof LiftPushforward LiftFlatScore LiftFlat
open scoped Matrix Topology RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem cube_plateau (hr : ChartReady D) (hsize : (n+1:ℝ) ≤ Real.log D.strength)
    (V : Config (Coarse D) n) (z : D.InputCoord → ℝ)
    (hz : ‖z‖ ≤ Real.log D.strength ^ 54) (x : Fine D) :
    ‖spinChartProject (pole D.chart V x) z x‖ < Real.log D.strength ^ 60 := by
  let s := Real.log D.strength
  calc
    _ ≤ ‖siteVector x z‖ := project_norm_le D.chart V z x
    _ ≤ (n+1:ℝ)*‖z‖ := ((siteVector x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((siteVector_norm _).trans (by linarith)) (norm_nonneg _))
    _ ≤ s*s^54 := mul_le_mul hsize hz (norm_nonneg _) (by positivity [hr.hs])
    _ = s^55 := by ring
    _ < _ := pow_lt_pow_right₀ (by linarith [hr.log_ge]) (by decide)

theorem cube_common_point (hr : ChartReady D) (hsize : (n+1:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (z : D.InputCoord → ℝ) (hz : ‖z‖ ≤ Real.log D.strength ^ 54) :
    let V := D.chart.outputAt e w
    let p : D.CommonCoords := (w,(D.chart.commonFrame e V)ᵀ *ᵥ z)
    p ∈ D.commonBox 55 ∧ D.commonRead e p = (D.chart.read V z,V) := by
  intro V p
  have hV := cube_output D hr e w hw
  obtain ⟨_,hR,_,hb⟩ := frame_norms D e V hV.positive
  have hr' : D.chart.commonFrame e V *ᵥ p.2 = z := by
    change D.chart.commonFrame e V *ᵥ ((D.chart.commonFrame e V)ᵀ *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  refine ⟨⟨hw,?_⟩,?_⟩
  · change ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ (55:ℝ)
    rw [show (55:ℝ) = ((55:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (hb z).trans ((mul_le_mul hsize hz (norm_nonneg _) (by positivity [hr.hs])).trans_eq
      (by ring))
  · change (D.chart.read V (D.chart.commonFrame e V *ᵥ p.2),V) = _
    rw [hr']

theorem cube_shifted_readback (hr : ChartReady D)
    (hsize : (n+1:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (z : D.InputCoord → ℝ) (hz : ‖z‖ ≤ Real.log D.strength ^ 54) :
    let V := D.chart.outputAt e w
    let v : Config (JointSite D) n := Sum.elim (D.chart.read V z) V
    let δ := (D.chart.commonFrame e V)ᵀ *ᵥ z - ambientInput D e (ambientConfig v)
    ∀ᶠ v' in 𝓝 v, D.commonRead e
      (ambientOutput D e (ambientConfig v') + (w-canon D e w),
       ambientInput D e (ambientConfig v') + δ) = (v' ∘ Sum.inl,v' ∘ Sum.inr) := by
  intro V v δ
  let S := chart_scale D hr
  let R := D.chart.commonFrame e V
  let z' := Rᵀ *ᵥ z
  have hV := cube_output D hr e w hw
  have ha : ∀ j : Coarse D, -1 < inner ℝ (e : Amb n) (V j : Amb n) :=
    fun j => lt_trans (by norm_num) (hV.positive j)
  obtain ⟨_,hR',_,hback⟩ := frame_norms D e V hV.positive
  have hR : R *ᵥ z' = z := by
    dsimp [z',R]
    rw [Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
  have hp := cube_plateau D hr hsize V z hz
  have hp' (x : Fine D) : ‖spinChartProject (V (D.chart.parent x)) (R *ᵥ z') x‖ ≤
      Real.log D.strength ^ 60 := by rw [hR]; exact (hp x).le
  have hproj (x : Fine D) : coordinatesAt (ambientInput D e (ambientConfig v)) x =
      ambientProj e (coordinatesAt z' x) := by
    have he := PinSourceDivergenceProof.input_coordinates_projected D e V ha S z' hp' x
    dsimp only at he
    rw [hR] at he
    exact he
  have hδ (x : Fine D) : ambientProj e (coordinatesAt δ x) = 0 := by
    change ambientProj e (coordinatesAt (z' - ambientInput D e (ambientConfig v)) x) = 0
    have he : coordinatesAt (z' - ambientInput D e (ambientConfig v)) x =
        coordinatesAt z' x - coordinatesAt (ambientInput D e (ambientConfig v)) x := rfl
    rw [he,hproj,map_sub,ambientProj_idem,sub_self]
  have hz' : ‖z'‖ ≤ Real.log D.strength ^ 55 :=
    (hback z).trans ((mul_le_mul hsize hz (norm_nonneg _) (by positivity [hr.hs])).trans_eq
      (by ring))
  have hnorm (x : Fine D) : ‖coordinatesAt (ambientInput D e (ambientConfig v)) x‖ <
      Real.log D.strength ^ 60 := by
    rw [hproj,ambientProj_apply]
    calc
      _ ≤ ‖coordinatesAt z' x‖ := LiftFlatProof.projection_norm e _
      _ ≤ (n+1:ℝ)*‖z'‖ := norm_coordinatesAt_le _ _
      _ ≤ Real.log D.strength * Real.log D.strength ^ 55 :=
        mul_le_mul hsize hz' (norm_nonneg _) (by positivity [hr.hs])
      _ = Real.log D.strength ^ 56 := by ring
      _ < _ := pow_lt_pow_right₀ (by linarith [hr.log_ge]) (by decide)
  filter_upwards [PinSourceDivergenceProof.shifted_readback D e S v hV.positive
    (read_height_pos D.chart V S z (fun x => (hp x).le)) hnorm δ hδ] with v' hv
  change (D.chart.read (D.chart.outputAt e (_ + (w-canon D e w)))
    (D.chart.commonFrame e (D.chart.outputAt e (_ + (w-canon D e w))) *ᵥ
      (ambientInput D e (ambientConfig v') + δ)), D.chart.outputAt e
      (ambientOutput D e (ambientConfig v') + (w-canon D e w))) = _
  rw [outputAt_shift D e w]
  exact hv

theorem cube_error_bounds (hn : 3 ≤ n) (hr : ChartReady D)
    (hsize : (n+1 : ℝ) ≤ Real.log D.strength)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (z : D.InputCoord → ℝ) (hz : ‖z‖ ≤ Real.log D.strength ^ 54)
    (α : LiftLabel (Coarse D) n) (B K : ℝ)
    (hj : LiftJetLe 1 (D.commonBox 55) B (commonError D e α))
    (hcoord : let V := D.chart.outputAt e w
      LiftFlatScore.JetAt 1 (ambientCoords D e)
        (ambientConfig (Sum.elim (D.chart.read V z) V)) K) :
    let V := D.chart.outputAt e w
    let q := D.chart.read V z
    |physicalError D α q V| ≤ B ∧
      (∀ a : LiftLabel (Fine D) n,
        |liftBasisDeriv a (fun r => physicalError D α r V) q| ≤ B*K) ∧
      (∀ a : LiftLabel (Coarse D) n,
        |liftBasisDeriv a (physicalError D α q) V| ≤ B*K) := by
  intro V q
  let v : Config (JointSite D) n := Sum.elim q V
  let u := ambientConfig v
  let p : D.CommonCoords := (w,(D.chart.commonFrame e V)ᵀ *ᵥ z)
  have ⟨hp,hread⟩ := cube_common_point D hr hsize e w hw z hz
  change p ∈ D.commonBox 55 at hp
  change D.commonRead e p = (q,V) at hread
  have hvalue := hj.2 0 (by decide) p hp
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, commonError, hread] at hvalue
  refine ⟨hvalue,?_⟩
  have hsmooth := commonError_smooth D hn hr hc hcC hl hupper hspec
    (by linarith : (n:ℝ) ≤ Real.log D.strength) e w hw p rfl α
  let δ := p.2 - ambientInput D e u
  let Cmap := fun u' : AmbientPair D => ambientCoords D e u' + (w-canon D e w,δ)
  have hcanon : ambientOutput D e u = canon D e w := (cube_output D hr e w hw).canonical
  have hbase : Cmap u = p := by
    ext
    · simp [Cmap,ambientCoords,p,hcanon]
    · simp [Cmap,ambientCoords,δ]
  have hCmap : ContDiffAt ℝ 1 Cmap u := hcoord.smooth.add contDiffAt_const
  let G := commonError D e α ∘ Cmap
  have hG : ContDiffAt ℝ 1 G u :=
    (show ContDiffAt ℝ 1 (commonError D e α) (Cmap u) by rwa [hbase]).comp u hCmap
  have hD : ‖fderiv ℝ G u‖ ≤ B*K := by
    have hD₁ := hj.2 1 le_rfl p hp
    have hD₂ := hcoord.norm_le 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hD₁ hD₂
    have hC : fderiv ℝ Cmap u = fderiv ℝ (ambientCoords D e) u := by
      unfold Cmap
      exact fderiv_add_const _
    have hh := hsmooth.differentiableAt (by norm_num)
    rw [show G = commonError D e α ∘ Cmap from rfl,
      fderiv_comp u (show DifferentiableAt ℝ (commonError D e α) (Cmap u) by rwa [hbase])
        (hCmap.differentiableAt (by norm_num)), hbase, hC]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hD₁ hD₂
      (norm_nonneg _) ((norm_nonneg _).trans hD₁))
  have he : ∀ᶠ v' in 𝓝 v, G (ambientConfig v') =
      physicalError D α (v' ∘ Sum.inl) (v' ∘ Sum.inr) := by
    filter_upwards [cube_shifted_readback D hr hsize e w hw z hz] with v' hv
    change physicalError D α (D.commonRead e (Cmap (ambientConfig v'))).1
      (D.commonRead e (Cmap (ambientConfig v'))).2 = _
    have hC : Cmap (ambientConfig v') =
        (ambientOutput D e (ambientConfig v') + (w-canon D e w),
          ambientInput D e (ambientConfig v') + δ) := by
      simp [Cmap,ambientCoords]
    rw [hC,hv]
  exact ⟨fun a => PinSourceDivergenceProof.joint_left_bound q V a
      (physicalError D α) G he hG (B*K) hD,
    fun a => PinSourceDivergenceProof.joint_right_bound q V a
      (physicalError D α) G he hG (B*K) hD⟩

end
end SigmaModel.PinTensorResidual
