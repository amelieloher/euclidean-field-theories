module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Common chart for `LiftFlatKinetic` and `LiftFlatRemainder`

The local formula of L3868 and L3890–L3892 in ambient coordinates, on the
plateau of the clipping function from L3875.
-/

public section

open ContinuousLinearMap Filter Set
open scoped Matrix RealInnerProductSpace Topology

namespace SigmaModel.LiftFlatProof

open Bg

noncomputable section

variable {n : ℕ}

/-- The unscaled tangent projection, with arbitrary ambient input. -/
@[expose] def graphPoint (e u : Amb n) : Amb n :=
  Real.sqrt (1 - ‖spinProj e u‖ ^ 2) • e + spinProj e u

/-- The unscaled two-input readout with the parent given by the first input. -/
@[expose] def commonPoint (p : Amb n × (Amb n × Amb n)) : Amb n :=
  shortestRotation p.1 (graphPoint p.1 p.2.1) (graphPoint p.1 p.2.2)

theorem projection_norm (e : Sph n) (u : Amb n) :
    ‖spinProj (e : Amb n) u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Bg.ZonalWeighted.norm_sq_proj]
  exact sub_le_self _ (sq_nonneg _)

private theorem graph_rotation (e : Sph n) {u : Amb n} (hu : ‖u‖ < 1) :
    ∃ V : Sph n, (V : Amb n) = graphPoint e u ∧
      0 < inner ℝ (e : Amb n) (V : Amb n) := by
  have hv := (projection_norm e u).trans_lt hu
  let V : Sph n := ⟨graphPoint e u, mem_sphere_zero_iff_norm.mpr
    (Bg.ZonalWeighted.graph_norm e (Bg.ZonalWeighted.height_proj e u) hv.le)⟩
  refine ⟨V, rfl, ?_⟩
  change Bg.ZonalWeighted.height e (graphPoint e u) > 0
  rw [graphPoint, Bg.ZonalWeighted.height_add, Bg.ZonalWeighted.height_smul,
    Bg.ZonalWeighted.height_self, Bg.ZonalWeighted.height_proj, mul_one, add_zero]
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (spinProj (e : Amb n) u)])

private theorem graph_contDiffAt {p : Amb n × Amb n}
    (hp : ‖spinProj p.1 p.2‖ < 1) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun x : Amb n × Amb n =>
      graphPoint x.1 x.2) p := by
  have hproj : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun x : Amb n × Amb n => spinProj x.1 x.2) :=
    contDiff_snd.sub ((((innerSL ℝ).contDiff.comp contDiff_fst).clm_apply contDiff_snd).smul
      contDiff_fst)
  have hrad : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun x : Amb n × Amb n => 1 - ‖spinProj x.1 x.2‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_const.sub (((innerSL ℝ).contDiff.comp hproj).clm_apply hproj)
  have hp' : 1 - ‖spinProj p.1 p.2‖ ^ 2 ≠ 0 := by
    have := norm_nonneg (spinProj p.1 p.2)
    nlinarith
  exact ((hrad.contDiffAt.sqrt hp').smul contDiffAt_fst).add hproj.contDiffAt

private theorem graph_pair_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Amb n × Amb n) (p : E) (h : ‖spinProj (L p).1 (L p).2‖ < 1) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun y => graphPoint (L y).1 (L y).2) p :=
  (graph_contDiffAt h).comp p L.contDiff.contDiffAt

private theorem smooth_rotation_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E → Amb n) (p : E) (ha : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) a p)
    (hb : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) b p)
    (hc : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) c p)
    (h : -1 < inner ℝ (a p) (b p)) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat)
      (fun x => shortestRotation (a x) (b x) (c x)) p := by
  have hInner : Continuous (fun z : Amb n × Amb n => inner ℝ z.1 z.2) :=
    ((innerSL ℝ).continuous.comp continuous_fst).clm_apply continuous_snd
  have hopen : IsOpen {z : Amb n × Amb n | -1 < inner ℝ z.1 z.2} :=
    isOpen_lt continuous_const hInner
  have hin : (a p, b p) ∈ {z : Amb n × Amb n | -1 < inner ℝ z.1 z.2} := h
  let R : Amb n × Amb n → Amb n →L[ℝ] Amb n := fun z => shortestRotation z.1 z.2
  have hR : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) R ((fun x => (a x, b x)) p) :=
    (ShortestRotationSmooth.proof n (a p, b p) hin).contDiffAt (hopen.mem_nhds hin)
  have hcomp : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (R ∘ fun x => (a x, b x)) p :=
    hR.comp p (ha.prodMk hb)
  exact hcomp.clm_apply hc

theorem commonPoint_contDiffAt (e : Sph n) {u v : Amb n} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) commonPoint (e, u, v) := by
  let p : Amb n × (Amb n × Amb n) := (e, u, v)
  let L₁ : Amb n × (Amb n × Amb n) →L[ℝ] Amb n × Amb n :=
    (fst ℝ _ _).prod ((fst ℝ _ _).comp (snd ℝ _ _))
  let L₂ : Amb n × (Amb n × Amb n) →L[ℝ] Amb n × Amb n :=
    (fst ℝ _ _).prod ((snd ℝ _ _).comp (snd ℝ _ _))
  have hu' : ‖spinProj (L₁ p).1 (L₁ p).2‖ < 1 := (projection_norm e u).trans_lt hu
  have hv' : ‖spinProj (L₂ p).1 (L₂ p).2‖ < 1 := (projection_norm e v).trans_lt hv
  have h1 := graph_pair_comp L₁ p hu'
  have h2 := graph_pair_comp L₂ p hv'
  obtain ⟨V, hV, hd⟩ := graph_rotation e hu
  have hin : -1 < inner ℝ (e : Amb n) (graphPoint e u) := by rw [← hV]; linarith
  exact smooth_rotation_apply (fun y => y.1)
    (fun y => graphPoint (L₁ y).1 (L₁ y).2)
    (fun y => graphPoint (L₂ y).1 (L₂ y).2) p contDiffAt_fst h1 h2 hin

section Readout

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The ambient vector extracted from one site of a coordinate array. -/
def siteVector {I : Type} [Fintype I] (x : I) : (I × Fin n → ℝ) →L[ℝ] Amb n :=
  ({ toFun := fun z => WithLp.toLp 2 (fun i => z (x, i))
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : (I × Fin n → ℝ) →ₗ[ℝ] Amb n).toContinuousLinearMap

theorem siteVector_norm {I : Type} [Fintype I] (x : I) :
    ‖siteVector (n := n) x‖ ≤ Real.sqrt n := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _) fun z => ?_
  rw [show ‖siteVector x z‖ = √(∑ i : Fin n, ‖z (x, i)‖ ^ 2) by
    rw [EuclideanSpace.norm_eq]; rfl]
  calc
    _ ≤ √(∑ _ : Fin n, ‖z‖ ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z _) _)
    _ = Real.sqrt n * ‖z‖ := by
      simp [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (norm_nonneg z)]

omit [Fintype Y] in
private theorem frame_site (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (z : LiftChart.Coord X n → ℝ) (x : X) :
    siteVector x (D.commonFrame e V *ᵥ z) =
      shortestRotation e (V (D.parent x)) (siteVector x z) := by
  classical
  let R := shortestRotation (e : Amb n) (V (D.parent x) : Amb n)
  have hz : siteVector x z = ∑ j : Fin n, z (x, j) • EuclideanSpace.single j 1 := by
    ext i
    change z (x, i) = _
    simp [Pi.single_apply]
  ext i
  conv_rhs => rw [hz, map_sum]
  change (D.commonFrame e V *ᵥ z) (x, i) = _
  simp [Matrix.mulVec, dotProduct, LiftChart.commonFrame, Fintype.sum_prod_type,
    Bg.spinMatrix, mul_comm]

private theorem clip_eq {e : Sph n} {s : ℝ} (hs : 0 < s)
    (v : Bg.SpinTangent e) (hv : ‖v‖ ≤ s ^ 60) : spinChartClip (s ^ 3) v = v := by
  have hd : ‖v‖ / (s ^ 3) ^ 20 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [one_mul, ← pow_mul] using hv
  unfold spinChartClip Bg.descendingCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hd) (by norm_num)), sub_zero, one_smul]

theorem read_eq_commonPoint (D : LiftChart X Y n) (e : Sph n)
    (w : LiftChart.Coord Y n → ℝ) (z : LiftChart.Coord X n → ℝ) (x : X)
    (hs : 0 < Real.log D.strength)
    (hu : ‖spinNoise D.strength • siteVector (D.parent x) w‖ < 1)
    (hv : ‖spinNoise D.strength • siteVector x z‖ < 1)
    (hc : ‖siteVector x z‖ ≤ Real.log D.strength ^ 60) :
    (D.read (D.outputAt e w) (D.commonFrame e (D.outputAt e w) *ᵥ z) x : Amb n) =
      commonPoint (e, spinNoise D.strength • siteVector (D.parent x) w,
        spinNoise D.strength • siteVector x z) := by
  classical
  let g := spinNoise D.strength
  obtain ⟨V, hV, hd⟩ := graph_rotation e hu
  have hOut : D.outputAt e w (D.parent x) = V := by
    have he : spinGraphChart e (spinNoise D.strength • spinChartProject e w (D.parent x)) =
        (V : Amb n) := by
      rw [hV, graphPoint, Bg.ZonalWeighted.proj_smul]
      rfl
    simp only [LiftChart.outputAt, he, dite_eq_left V.property]
  let R := shortestRotation (e : Amb n) (V : Amb n)
  obtain ⟨hR, hRe, -⟩ := ShortestRotation.proof n e V (by linarith)
  change R (e : Amb n) = (V : Amb n) at hRe
  have hi := (LinearMap.norm_map_iff_inner_map_map R).mp hR
  have hproj (t : Amb n) : spinProj (V : Amb n) (R t) = R (spinProj (e : Amb n) t) := by
    have he : inner ℝ (V : Amb n) (R t) = inner ℝ (e : Amb n) t := by
      rw [← hRe]
      exact hi _ _
    rw [spinProj, he, spinProj, map_sub, map_smul, hRe]
  let v := spinChartProject (D.outputAt e w (D.parent x))
    (D.commonFrame e (D.outputAt e w) *ᵥ z) x
  have hvR : (v : Amb n) = R (spinProj (e : Amb n) (siteVector x z)) := by
    change spinProj (D.outputAt e w (D.parent x) : Amb n)
      (siteVector x (D.commonFrame e (D.outputAt e w) *ᵥ z)) = _
    rw [frame_site, hOut]
    exact hproj _
  have hclip : spinChartClip (Real.log D.strength ^ 3) v = v :=
    clip_eq hs v (by change ‖(v : Amb n)‖ ≤ _; rw [hvR, hR]; exact (projection_norm e _).trans hc)
  have hgraph : spinGraphChart (D.outputAt e w (D.parent x)) (g • v) =
      R (graphPoint e (g • siteVector x z)) := by
    change Real.sqrt (1 - ‖g • (v : Amb n)‖ ^ 2) •
      (D.outputAt e w (D.parent x) : Amb n) + g • (v : Amb n) = _
    rw [hvR, ← map_smul, hR, hOut, graphPoint, Bg.ZonalWeighted.proj_smul,
      map_add]
    simp only [map_smul, hRe]
  obtain ⟨Q, hQ, _⟩ := graph_rotation e hv
  have hunit : R (graphPoint e (g • siteVector x z)) ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [← hQ, mem_sphere_zero_iff_norm, hR]
    exact mem_sphere_zero_iff_norm.mp Q.property
  change (spinChartPoint (D.outputAt e w (D.parent x)) g
    (Real.log D.strength ^ 3) v : Amb n) = _
  unfold spinChartPoint
  dsimp only
  rw [hclip, hgraph, dite_eq_left hunit]
  change R (graphPoint e (g • siteVector x z)) =
    shortestRotation e (graphPoint e (g • siteVector (D.parent x) w))
      (graphPoint e (g • siteVector x z))
  rw [← hV]

end Readout

end
end SigmaModel.LiftFlatProof
