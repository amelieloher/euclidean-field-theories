module

public import SigmaModel.Proofs.Pin.SourceDivergence.Coordinates
public import SigmaModel.Proofs.Lift.Uncut.Extension
public import SigmaModel.Proofs.Lift.FlatCost.Frame

/-! PinSourceDivergence, L4438–L4457. Common chart readback and the freedom in
the normal coordinates, needed to differentiate the joint error. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter LiftUncutSmoothProof LiftPushforward LiftFlatScore LiftFlat
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)

theorem frame_projection (V : Config (Coarse D) n)
    (hV : ∀ j, -1 < inner ℝ (e : Amb n) (V j : Amb n))
    (z : D.InputCoord → ℝ) (x : Fine D) :
    ambientProj (V (D.chart.parent x)) (coordinatesAt (D.chart.commonFrame e V *ᵥ z) x) =
      shortestRotation e (V (D.chart.parent x)) (ambientProj e (coordinatesAt z x)) := by
  let v := V (D.chart.parent x)
  let R := shortestRotation (e : Amb n) (v : Amb n)
  obtain ⟨hR, hRe, -⟩ := ShortestRotation.proof n e v (hV _)
  change R (e : Amb n) = (v : Amb n) at hRe
  have hi := (LinearMap.norm_map_iff_inner_map_map R).mp hR
  rw [coordinatesAt_frame, ambientProj_apply, ambientProj_apply]
  change spinProj (v : Amb n) (R (coordinatesAt z x)) = R (spinProj (e : Amb n) (coordinatesAt z x))
  have he : inner ℝ (v : Amb n) (R (coordinatesAt z x)) =
      inner ℝ (e : Amb n) (coordinatesAt z x) := by
    rw [← hRe]
    exact hi _ _
  rw [spinProj, he, spinProj, map_sub, map_smul, hRe]

theorem read_input_congr (V : Config (Coarse D) n)
    (hV : ∀ j, -1 < inner ℝ (e : Amb n) (V j : Amb n))
    {z z' : D.InputCoord → ℝ}
    (h : ∀ x, ambientProj e (coordinatesAt z x) = ambientProj e (coordinatesAt z' x)) :
    D.chart.read V (D.chart.commonFrame e V *ᵥ z) =
      D.chart.read V (D.chart.commonFrame e V *ᵥ z') := by
  funext x
  have he : spinChartProject (V (D.chart.parent x)) (D.chart.commonFrame e V *ᵥ z) x =
      spinChartProject (V (D.chart.parent x)) (D.chart.commonFrame e V *ᵥ z') x := by
    apply Subtype.ext
    change spinProj (V (D.chart.parent x) : Amb n)
      (coordinatesAt (D.chart.commonFrame e V *ᵥ z) x) =
      spinProj (V (D.chart.parent x) : Amb n)
        (coordinatesAt (D.chart.commonFrame e V *ᵥ z') x)
    rw [← ambientProj_apply, ← ambientProj_apply, frame_projection D e V hV,
      frame_projection D e V hV, h]
  simp only [LiftChart.read, he]

theorem input_coordinates_projected (V : Config (Coarse D) n)
    (hV : ∀ j, -1 < inner ℝ (e : Amb n) (V j : Amb n))
    (S : ChartScale D.chart) (z : D.InputCoord → ℝ)
    (hz : ∀ x, ‖spinChartProject (V (D.chart.parent x))
      (D.chart.commonFrame e V *ᵥ z) x‖ ≤ Real.log D.strength ^ 60) :
    let p : Config (JointSite D) n :=
      Sum.elim (D.chart.read V (D.chart.commonFrame e V *ᵥ z)) V
    ∀ x, coordinatesAt (ambientInput D e (ambientConfig p)) x =
      ambientProj e (coordinatesAt z x) := by
  intro p x
  have hr := input_readback D e p S.noise_pos.ne'
  change ambientInput D e (ambientConfig p) =
    (D.chart.commonFrame e V)ᵀ *ᵥ D.chart.coordinates
      (D.chart.read V (D.chart.commonFrame e V *ᵥ z)) V at hr
  rw [hr, coordinates_read D.chart V S _ hz, LiftVelocity.coordinatesAt_frame_transpose]
  have he : coordinatesAt (D.chart.tangent V *ᵥ (D.chart.commonFrame e V *ᵥ z)) x =
      ambientProj (V (D.chart.parent x))
        (coordinatesAt (D.chart.commonFrame e V *ᵥ z) x) := by
    have h := projection_site D.chart V (D.chart.commonFrame e V *ᵥ z) x
    have hav (v : D.InputCoord → ℝ) : siteVector x v = coordinatesAt v x := by
      ext j
      exact siteVector_apply x v j
    simpa only [hav] using h
  rw [he, frame_projection D e V hV]
  exact Tools.shortestRotation_reverse e (V (D.chart.parent x)) (hV _) _

theorem physical_readback (S : ChartScale D.chart) (p : Config (JointSite D) n)
    (hV : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (hq : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
      (p (Sum.inl x) : Amb n))
    (hz : ∀ x, ‖coordinatesAt (ambientInput D e (ambientConfig p)) x‖ ≤
      Real.log D.strength ^ 60) :
    D.commonRead e (ambientCoords D e (ambientConfig p)) =
      (p ∘ Sum.inl, p ∘ Sum.inr) := by
  let q := p ∘ Sum.inl
  let V := p ∘ Sum.inr
  let w := ambientOutput D e (ambientConfig p)
  let z := ambientInput D e (ambientConfig p)
  have hOut := output_readback D e p S.noise_pos.ne' hV
  have hIn := input_readback D e p S.noise_pos.ne'
  have ha (x : Fine D) : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) :=
    lt_trans (by norm_num) (hV _)
  have he : D.chart.commonFrame e V *ᵥ z = D.chart.coordinates q V := by
    rw [show z = (D.chart.commonFrame e V)ᵀ *ᵥ D.chart.coordinates q V from hIn]
    exact LiftVelocity.frame_mul_transpose D.chart e V ha _
  change (D.chart.read (D.chart.outputAt e w)
    (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ z), D.chart.outputAt e w) = (q,V)
  rw [hOut, he]
  congr 1
  funext x
  apply Subtype.ext
  have hprojectAll (x : Fine D) : ‖spinChartProject (V (D.chart.parent x))
      (D.chart.coordinates q V) x‖ ≤ Real.log D.strength ^ 60 := by
    apply (project_norm_le D.chart V _ x).trans
    have he' : siteVector x (D.chart.coordinates q V) =
        coordinatesAt (D.chart.coordinates q V) x := by
      ext j
      exact siteVector_apply x _ j
    rw [he', ← he, coordinatesAt_frame, (ShortestRotation.proof n e _ (ha x)).1]
    exact hz x
  rw [read_open_eq D.chart V S _ hprojectAll x, coordinates_graph D.chart V S q x (hq x)]

private theorem physical_domain_eventually (p : Config (JointSite D) n)
    (hV : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (hq : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
      (p (Sum.inl x) : Amb n))
    (hz : ∀ x, ‖coordinatesAt (ambientInput D e (ambientConfig p)) x‖ <
      Real.log D.strength ^ 60) :
    ∀ᶠ v in 𝓝 p,
      (∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n)) ∧
      (∀ x : Fine D, 0 < inner ℝ (v (Sum.inr (D.chart.parent x)) : Amb n)
        (v (Sum.inl x) : Amb n)) ∧
      (∀ x, ‖coordinatesAt (ambientInput D e (ambientConfig v)) x‖ <
        Real.log D.strength ^ 60) := by
  have hsite (i : JointSite D) : Continuous (fun v : Config (JointSite D) n => (v i : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hV' : ∀ᶠ v in 𝓝 p, ∀ j : Coarse D,
      0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
    Filter.eventually_all.mpr fun j =>
      continuousAt_const.eventually_lt
        (continuous_const.inner (hsite _)).continuousAt (hV j)
  have hq' : ∀ᶠ v in 𝓝 p, ∀ x : Fine D,
      0 < inner ℝ (v (Sum.inr (D.chart.parent x)) : Amb n) (v (Sum.inl x) : Amb n) :=
    Filter.eventually_all.mpr fun x =>
      continuousAt_const.eventually_lt ((hsite _).inner (hsite _)).continuousAt (hq x)
  have hcoord := (ambientCoords_smooth D e p hV).continuousAt
  have hcoord' : ContinuousAt (fun v : Config (JointSite D) n =>
      ambientInput D e (ambientConfig v)) p :=
    hcoord.snd.comp LocDerivative.ambientConfig_continuous.continuousAt
  have hz' : ∀ᶠ v in 𝓝 p, ∀ x, ‖coordinatesAt (ambientInput D e (ambientConfig v)) x‖ <
      Real.log D.strength ^ 60 := by
    apply Filter.eventually_all.mpr
    intro x
    have he (z : D.InputCoord → ℝ) : coordinatesAt z x = siteVector x z := by
      ext j
      exact (siteVector_apply x z j).symm
    simp_rw [he]
    have hbase := hz x
    rw [he] at hbase
    exact ((siteVector x).continuous.continuousAt.comp hcoord').norm.eventually_lt
      continuousAt_const hbase
  exact hV'.and (hq'.and hz')

private theorem shift_readback_pointwise (S : ChartScale D.chart)
    (v : Config (JointSite D) n)
    (hv : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n))
    (hqv : ∀ x : Fine D, 0 < inner ℝ (v (Sum.inr (D.chart.parent x)) : Amb n)
      (v (Sum.inl x) : Amb n))
    (hzv : ∀ x, ‖coordinatesAt (ambientInput D e (ambientConfig v)) x‖ ≤
      Real.log D.strength ^ 60)
    (δ : D.InputCoord → ℝ) (hδ : ∀ x, ambientProj e (coordinatesAt δ x) = 0) :
    D.commonRead e (ambientOutput D e (ambientConfig v),
      ambientInput D e (ambientConfig v) + δ) = (v ∘ Sum.inl, v ∘ Sum.inr) := by
  let w := ambientOutput D e (ambientConfig v)
  let z := ambientInput D e (ambientConfig v)
  let V := v ∘ Sum.inr
  have hOut : D.chart.outputAt e w = V := output_readback D e v S.noise_pos.ne' hv
  have hanti : ∀ j : Coarse D, -1 < inner ℝ (e : Amb n) (V j : Amb n) :=
    fun j => lt_trans (by norm_num) (hv j)
  have hproj (x : Fine D) :
      ambientProj e (coordinatesAt (z + δ) x) =
      ambientProj e (coordinatesAt z x) := by
    have he : coordinatesAt (z + δ) x = coordinatesAt z x + coordinatesAt δ x := rfl
    rw [he, map_add, hδ, add_zero]
  have h := read_input_congr D e V hanti hproj
  have he : D.commonRead e (w,z+δ) = D.commonRead e (w,z) := by
    change (D.chart.read (D.chart.outputAt e w)
      (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ (z+δ)), D.chart.outputAt e w) =
      (D.chart.read (D.chart.outputAt e w)
      (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ z), D.chart.outputAt e w)
    rw [hOut]
    exact congrArg (fun q => (q,V)) h
  exact he.trans (physical_readback D e S v hv hqv hzv)

theorem shifted_readback (S : ChartScale D.chart) (p : Config (JointSite D) n)
    (hV : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (hq : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
      (p (Sum.inl x) : Amb n))
    (hz : ∀ x, ‖coordinatesAt (ambientInput D e (ambientConfig p)) x‖ <
      Real.log D.strength ^ 60)
    (δ : D.InputCoord → ℝ) (hδ : ∀ x, ambientProj e (coordinatesAt δ x) = 0) :
    ∀ᶠ v in 𝓝 p, D.commonRead e
      (ambientOutput D e (ambientConfig v), ambientInput D e (ambientConfig v) + δ) =
      (v ∘ Sum.inl, v ∘ Sum.inr) := by
  filter_upwards [physical_domain_eventually D e p hV hq hz] with v hv
  exact shift_readback_pointwise D e S v hv.1 hv.2.1
    (fun x => (hv.2.2 x).le) δ hδ

theorem shifted_readback_at (S : ChartScale D.chart) (hr : ChartReady D)
    (hn : (n+1 : ℝ) ≤ Real.log D.strength)
    (V : Config (Coarse D) n) (hV : D.chart.IsCoherent e V)
    (z : D.InputCoord → ℝ)
    (hz : ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ 55) :
    let p : Config (JointSite D) n := Sum.elim (D.chart.read V z) V
    let δ := (D.chart.commonFrame e V)ᵀ *ᵥ z - ambientInput D e (ambientConfig p)
    ∀ᶠ v in 𝓝 p, D.commonRead e
      (ambientOutput D e (ambientConfig v), ambientInput D e (ambientConfig v) + δ) =
      (v ∘ Sum.inl,v ∘ Sum.inr) := by
  intro p δ
  let R := D.chart.commonFrame e V
  let z' := Rᵀ *ᵥ z
  have ha : ∀ j : Coarse D, -1 < inner ℝ (e : Amb n) (V j : Amb n) :=
    fun j => lt_trans (by norm_num) (hV j).1
  have hR : R *ᵥ z' = z := LiftVelocity.frame_mul_transpose D.chart e V
    (fun x => ha (D.chart.parent x)) z
  have hp := parent_plateau D e V hV hr hn z hz
  have hp' (x : Fine D) : ‖spinChartProject (V (D.chart.parent x)) (R *ᵥ z') x‖ ≤
      Real.log D.strength ^ 60 := by rw [hR]; exact (hp x).le
  have hproj (x : Fine D) : coordinatesAt (ambientInput D e (ambientConfig p)) x =
      ambientProj e (coordinatesAt z' x) := by
    have he := input_coordinates_projected D e V ha S z' hp' x
    dsimp only at he
    rw [hR] at he
    exact he
  have hδ (x : Fine D) : ambientProj e (coordinatesAt δ x) = 0 := by
    change ambientProj e (coordinatesAt (z' - ambientInput D e (ambientConfig p)) x) = 0
    have he : coordinatesAt (z' - ambientInput D e (ambientConfig p)) x =
        coordinatesAt z' x - coordinatesAt (ambientInput D e (ambientConfig p)) x := rfl
    rw [he, hproj, map_sub, ambientProj_idem, sub_self]
  have hnorm (x : Fine D) : ‖coordinatesAt (ambientInput D e (ambientConfig p)) x‖ <
      Real.log D.strength ^ 60 := by
    rw [hproj, ambientProj_apply]
    calc
      _ ≤ ‖coordinatesAt z' x‖ := LiftFlatProof.projection_norm e _
      _ ≤ (n+1 : ℝ) * ‖z'‖ := norm_coordinatesAt_le _ _
      _ ≤ Real.log D.strength * Real.log D.strength ^ 55 :=
        mul_le_mul hn hz (norm_nonneg _) (by linarith [hr.log_ge])
      _ = Real.log D.strength ^ 56 := by rw [pow_succ]; ring
      _ < _ := pow_lt_pow_right₀ (by linarith [hr.log_ge]) (by decide)
  exact shifted_readback D e S p (fun j => (hV j).1)
    (read_height_pos D.chart V S z (fun x => (hp x).le)) hnorm δ hδ

end

end SigmaModel.PinSourceDivergenceProof
