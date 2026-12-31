module

public import KPZ.Defs.Growth
public import Mathlib.Probability.Distributions.Exponential
import KPZ.Proofs.Sec08.TailsHeight.Tilting
import KPZ.Proofs.Sec08.TailsHeight.SurvivalLimit
import KPZ.Proofs.Sec08.TailsHeight.CappedMass
import KPZ.Proofs.Sec08.TailsHeight.NoiseMesh
import KPZ.Proofs.Sec08.TailsHeight.MeshLaw
import KPZ.Proofs.Sec08.TailsHeight.Distribution
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Log-concavity of the survival function of the two-ended height plus an exponential

Apply the frozen-bridge translation and the projected Gaussian marginal,
then pass to the limit over time meshes as in Step 3 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.TailsHeight

noncomputable section

private theorem frozen_mesh_survival_concave (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {s t a b : ℝ} (hab : a < b) (hs : s < a) (ht : b ≤ t) (x y : Plane)
    (j : ℕ) (c R : ℝ) (hR : ∀ u, ‖frozenProfile η d v l (meshCell a b j) u‖ ≤ R) :
    ConcaveOn ℝ univ fun z => Real.log (cappedMass P ξ c (bridge s t x y)
      (fun X => frozenProfile η d v l (meshCell a b j) (fun i => X (meshTime a b j i))) z).toReal := by
  let r := meshTime a b j
  let q := logBridgeMeshDensity s t x y r
  let Q := fun u => ENNReal.ofReal (Real.exp (q u))
  let J := meshCell a b j
  let f := frozenProfile η d v l J
  let ν := (volume : Measure (Fin (j + 1) → Plane)).withDensity Q
  have hst : s < t := hs.trans (hab.trans_le ht)
  have hr₀ (i : Fin (j + 1)) : s < r i := hs.trans_le (meshTime_mem hab j i).1
  have hr₁ (i : Fin (j + 1)) : r i < t := (meshTime_mem hab j i).2.trans_le ht
  have hmono : StrictMono r := meshTime_strictMono hab j
  have hJ (i : Fin (j + 1)) : MeasurableSet (J i) := measurable_meshCell a b j i
  have hfin (i : Fin (j + 1)) : volume (J i) < ⊤ := by
    refine (measure_mono (meshCell_subset a b j i)).trans_lt ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hq : Measurable q := by
    let m : (Fin (j + 1) → Plane) → Plane × (Fin (j + 1) → Plane) := fun u => (x, u)
    let g : Plane × (Fin (j + 1) → Plane) → ℝ :=
      fun p => logBridgeMeshDensity s t p.1 y r p.2
    have hm : Measurable m := measurable_const.prodMk measurable_id
    have hg : Measurable g := (continuous_logBridgeMeshDensity s t y r).measurable
    change Measurable (g ∘ m)
    exact hg.comp hm
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp hq.exp
  have he (A : (Fin (j + 1) → Plane) → ℝ≥0∞) (hA : Measurable A) :
      (∫⁻ X, A (fun i => X (r i)) ∂bridge s t x y) = ∫⁻ u, Q u * A u :=
    lintegral_bridge_mesh s t x y r hr₀ hr₁ hmono A hA
  have hQ1 : ∫⁻ u, Q u = 1 := by
    simpa only [lintegral_one, measure_univ, mul_one] using (he (fun _ => 1) measurable_const).symm
  let : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hQ1]⟩
  have hf : Measurable f := (continuous_frozenProfile η hd hv hl hJ hfin).measurable
  have hW (ω : Ω) : Measurable (fun u => ENNReal.ofReal (testWeight ξ c (f u) ω)) :=
    ENNReal.measurable_ofReal.comp (((hξ.measurable_uncurry.of_uncurry_right (y := ω)).comp hf).sub_const c).exp
  have hM : ∀ᵐ ω ∂P, (∫⁻ u, Q u * ENNReal.ofReal (testWeight ξ c (f u) ω)) ≠ ⊤ := by
    filter_upwards [ae_testMass_eq_lintegral (μ := ν) hξ hf c R hR] with ω hω
    rw [show (∫⁻ u, Q u * ENNReal.ofReal (testWeight ξ c (f u) ω)) =
        ∫⁻ u, ENNReal.ofReal (testWeight ξ c (f u) ω) ∂ν from
          (lintegral_withDensity_eq_lintegral_mul volume hQ (hW ω)).symm,
      ← hω]
    exact ENNReal.ofReal_ne_top
  have hEq (z : ℝ) : cappedMass P ξ c (bridge s t x y)
      (fun X => f (fun i => X (r i))) z = translatedSurvival P ξ Q c f z := by
    have hEqMass (ω : Ω) : (∫⁻ X, ENNReal.ofReal (testWeight ξ c (f (fun i => X (r i))) ω)
        ∂bridge s t x y) = ∫⁻ u, Q u * ENNReal.ofReal (testWeight ξ c (f u) ω) :=
      he _ (hW ω)
    unfold cappedMass
    simp_rw [hEqMass]
    exact frozen_survival_translation η hd hv hl J hJ hfin
      (meshCell_shift a b j) P ξ hξ Q hQ hQ1 c z hM
  have hB : Measurable (fun X : Path => f (fun i => X (r i))) :=
    hf.comp (Measurable.of_eval fun i => (continuous_eval_const (r i)).measurable)
  have hpos (z : ℝ) : 0 < (translatedSurvival P ξ Q c f z).toReal := by
    rw [← hEq]
    exact cappedMass_pos hξ hB c z
  exact (translated_survival_concave hξ c R q hq
    (logBridgeMeshDensity_concave s t x y hst r hr₀ hr₁ hmono)
    (logBridgeMeshDensity_translate_combo s t x y r) hQ1 f hf hR hpos).congr
      (fun z _ => congrArg (fun u : ℝ≥0∞ => Real.log u.toReal) (hEq z).symm)

/-- Step 3 of Lemma 8.2 at positive middle duration. -/
public theorem height_survival_concave (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 < t) (x y : Plane) :
    ConcaveOn ℝ univ fun z => Real.log
      ((P.prod (expMeasure 1)) {p | z ≤ twoEndedHeight η d v ξ s t x y p.1 + p.2}).toReal := by
  let a := s + 1
  let b := t - 1
  let J := Icc a b
  let c := pairPotential η d v 0 * (volume J).toReal / 2
  let F := twoEndedHeight η d v ξ s t x y
  let f := pathProfile η d v l J
  let g := fun j (X : Path) => frozenProfile η d v l (meshCell a b j)
    (fun i => X (meshTime a b j i))
  let R := Real.sqrt ((volume J).toReal * periodize l (pairPotential η d v) 0)
  have hab : a < b := by dsimp only [a, b]; linarith only [hst]
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hJ : MeasurableSet J := measurableSet_Icc
  have hfin : volume J < ⊤ := by unfold J; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hf : Measurable f := (Foundations.Profile.continuous_profile η hd hv hl hJ hfin).measurable
  have hbound (X : Path) : ‖f X‖ ≤ R := by
    have hh := Foundations.Profile.inner_profile η hd hv hl hJ hfin hJ hfin X X
    rw [real_inner_self_eq_norm_sq, inter_self] at hh
    simp only [sub_self, setIntegral_const, smul_eq_mul, measureReal_def] at hh
    unfold R
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  have hg (j : ℕ) : Measurable (g j) :=
    (continuous_frozenProfile η hd hv hl (measurable_meshCell a b j) (fun i =>
      (measure_mono (meshCell_subset a b j i)).trans_lt hfin)).measurable.comp
      (Measurable.of_eval fun i => (continuous_eval_const (meshTime a b j i)).measurable)
  have hR (j : ℕ) (u : Fin (j + 1) → Plane) :
      ‖frozenProfile η d v l (meshCell a b j) u‖ ≤ R := by
    unfold R J
    rw [← norm_frozenMesh_sq η hd hv hl a b j u, Real.sqrt_sq (norm_nonneg _)]
  have hgc (j : ℕ) : ConcaveOn ℝ univ fun z =>
      Real.log (cappedMass P ξ c (bridge s t x y) (g j) z).toReal :=
    frozen_mesh_survival_concave η hd hv hl hξ hab (by dsimp only [a]; linarith)
      (by dsimp only [b]; linarith) x y j c R (hR j)
  have hT (z : ℝ) : Tendsto (fun j => Real.log (cappedMass P ξ c (bridge s t x y) (g j) z).toReal)
      atTop (𝓝 (Real.log (cappedMass P ξ c (bridge s t x y) f z).toReal)) := by
    exact (Real.continuousAt_log (cappedMass_pos (μ := bridge s t x y) hξ hf c z).ne').tendsto.comp
      (cappedMass_tendsto hξ hg hf c z R (fun j X => hR j _) hbound
        (fun X => frozenMesh_tendsto η hd hv hl hab X))
  have hc : ConcaveOn ℝ univ fun z => Real.log (cappedMass P ξ c (bridge s t x y) f z).toReal := by
    refine ⟨convex_univ, fun z₀ _ z₁ _ α β hα hβ hab => ?_⟩
    exact le_of_tendsto_of_tendsto ((hT z₀).const_mul α |>.add ((hT z₁).const_mul β))
      (hT (α • z₀ + β • z₁)) (Eventually.of_forall fun j => (hgc j).2 (mem_univ _) (mem_univ _) hα hβ hab)
  have hh := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst.le
  have he (ω : Ω) : (∫⁻ X, ENNReal.ofReal (testWeight ξ c (f X) ω) ∂bridge s t x y) =
      twoEndedMass η d v ξ s t x y ω := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    have hs : J ⊆ Icc s t := fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [inter_eq_left.mpr hs]
    rfl
  have hfinal (z : ℝ) : cappedMass P ξ c (bridge s t x y) f z =
      (P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2} := by
    rw [exp_smoothed_survival P (hh.2.1 x y), cappedMass]
    apply lintegral_congr_ae
    filter_upwards [hh.1] with ω hω
    rw [he, hω x y, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  exact hc.congr (fun z _ => congrArg (fun u : ℝ≥0∞ => Real.log u.toReal) (hfinal z))

end

end KPZ.TailsHeight
