module

public import KPZ.Proofs.Sec11.LimitHeights.Scale
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Sec10.Stationary.Profiles

/-! Uniform prelimit estimates at a point and on disks of radius proportional to the time scale. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw δ cStar G : ℝ} (B : StationaryScale η Cw)

@[expose] def localOsc (s τ : ℝ) (z : Plane) (ω : B.Ω) : ℝ≥0∞ :=
  ⨆ x : {x : Plane // ‖x - z‖ ≤ 2 * τ},
    ENNReal.ofReal |B.heightSlice s ω x - B.heightSlice s ω z|

theorem localOsc_measurable (s τ : ℝ) (z : Plane) : Measurable (localOsc B s τ z) := by
  apply measurable_sup_continuous
  · intro x
    exact (continuous_abs.measurable.comp
      ((measurable_height_eval B s x).sub (measurable_height_eval B s z))).ennreal_ofReal
  · intro ω
    exact ENNReal.continuous_ofReal.comp (((B.heightSlice s ω).continuous.comp
      continuous_subtype_val).sub continuous_const).abs

theorem localOsc_le (s : ℝ) {τ : ℝ} (z : Plane) {k : ℝ} (hk : 0 ≤ k) (ω : B.Ω) :
    localOsc B s τ z ω ≤ ENNReal.ofReal (1 + k * (2 * τ)) * spatialWeight B s z k ω := by
  unfold localOsc
  refine iSup_le fun x => ?_
  let a := 1 + k * ‖(x : Plane) - z‖
  let b := |B.heightSlice s ω x - B.heightSlice s ω z|
  have ha : 1 ≤ a := le_add_of_nonneg_right (mul_nonneg hk (norm_nonneg _))
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hw : a ^ (9 / 10 : ℝ) ≤ 1 + k * (2 * τ) := calc
    _ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    _ = a := Real.rpow_one _
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left x.property hk) _
  have hx : ENNReal.ofReal (b / a ^ (9 / 10 : ℝ)) ≤ spatialWeight B s z k ω :=
    le_iSup (fun v : Plane => ENNReal.ofReal
      (|B.heightSlice s ω v - B.heightSlice s ω z| / (1 + k * ‖v - z‖) ^ (9 / 10 : ℝ))) x.val
  calc
    ENNReal.ofReal b = ENNReal.ofReal (a ^ (9 / 10 : ℝ)) *
        ENNReal.ofReal (b / a ^ (9 / 10 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha'.le _)]
      congr 1
      field_simp [(Real.rpow_pos_of_pos ha' (9 / 10 : ℝ)).ne']
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hw) hx

private theorem centered_indep (a : ℝ) :
    Indep (MeasurableSpace.comap (fun ω => center B.side (B.H a ω)) inferInstance)
      (noiseSigma B.ξ (Ici a ×ˢ univ)) B.P :=
  Foundations.Pullback.past_indep B.white (B.stationary.past a)

theorem uniform_local_bounds (hstat : StationaryHeightBounds.Stmt)
    (hw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
      ∀ B : StationaryScale η Cw, 2 ≤ B.T → K ≤ B.side.toReal / B.radius η →
      (∀ s : ℝ, MemLp (spatialWeight B s 0 1) (ENNReal.ofReal p) B.P ∧
        eLpNorm (spatialWeight B s 0 1) (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal C) ∧
      (∀ (s t : ℝ) (x : Plane), s < t → t ≤ s + 1 →
        let X := fun ω => B.heightSlice t ω x - B.heightSlice s ω x
        MemLp X (ENNReal.ofReal p) B.P ∧ eLpNorm X (ENNReal.ofReal p) B.P ≤
          ENNReal.ofReal (C * ((t - s) + 2 / B.T) ^ δ)) ∧
      (∀ (s τ : ℝ) (z : Plane), 0 < τ → τ ≤ 1 → 2 ≤ τ * B.T →
        MemLp (localOsc B s τ z) (ENNReal.ofReal p) B.P ∧
          eLpNorm (localOsc B s τ z) (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal (C * τ ^ δ)) := by
  obtain ⟨K, hK, hC⟩ := hstat η Cw hw
  obtain ⟨C, hC₀, hb⟩ := hC p hp
  have hG := hg.2.2.2.1
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  let L := 1 + Real.sqrt G * 2
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hCG : C ≤ C * G := le_mul_of_one_le_right hC₀.le hG
  have hCL : C * G ≤ L * (C * G) := le_mul_of_one_le_left (mul_nonneg hC₀.le hG₀.le) hL
  refine ⟨K * Real.sqrt G, L * (C * G), one_le_mul_of_one_le_of_one_le hK (Real.one_le_sqrt.mpr hG),
    mul_pos (zero_lt_one.trans_le hL) (mul_pos hC₀ hG₀), ?_⟩
  intro B hT hside
  have hT₀ : 0 < B.T := by linarith
  have he₀ := hb B.side B.side_ge B.side_lt B.Ωp B.Pp B.ξp B.whiteP
    B.Ω B.P B.ξ B.white B.d B.v B.window B.μ B.stationaryMeasure
    (fun ω => center B.side (B.H 0 ω)) (centered_measurable B 0) (B.heightLaw 0)
    (centered_indep B 0)
  have hspace (s : ℝ) {u : ℝ} (hu : 2 ≤ u) (hut : u ≤ B.T) (z : Plane) := by
    have hs := smaller_side B hg (zero_le_one.trans hK) hu hut hside
    have hinput (y : Plane) (u : ℝ) (hu : 2 ≤ u)
        (hs : K * growthRadius η B.d B.v B.Pp B.ξp u ≤ B.side.toReal) :
        let H := fun ω => center B.side (B.H (B.T * s) ω)
        let X := StationaryProof.heightSup id (StationaryProof.heightWeight (growthRadius η B.d B.v B.Pp B.ξp u) y) y ∘ H
        MemLp X (ENNReal.ofReal p) B.P ∧
          eLpNorm X (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal (C * B.size η u) := by
      dsimp only
      have hr : 0 < growthRadius η B.d B.v B.Pp B.ξp u :=
        Real.sqrt_pos.2 (mul_pos (by linarith) (size_pos B _))
      let F := StationaryProof.heightSup id (StationaryProof.heightWeight (growthRadius η B.d B.v B.Pp B.ξp u) y) y
      have hm : AEMeasurable F B.μ :=
        StationaryProof.aemeasurable_heightSup (H := id) measurable_id (side_pos B) B.side_lt
          (B.stationaryMeasure.2.1.mono fun _ h => h.1) continuous_id
          (StationaryProof.continuous_heightWeight _ y)
          (fun x => zero_lt_one.trans_le (StationaryProof.heightWeight_one_le hr y x)) y
      have hnorm (a : ℝ) :
          eLpNorm (F ∘ fun ω => center B.side (B.H a ω)) (ENNReal.ofReal p) B.P =
            eLpNorm F (ENNReal.ofReal p) B.μ := by
        have hmp : MeasurePreserving (fun ω => center B.side (B.H a ω)) B.P B.μ :=
          ⟨centered_measurable B a, B.heightLaw a⟩
        exact eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp
      have hh := (he₀ y).1 u hu hs
      have heq := (hnorm (B.T * s)).trans (hnorm 0).symm
      change MemLp (F ∘ _) _ _ ∧ eLpNorm (F ∘ _) _ _ ≤ _
      exact ⟨heq.trans_lt hh.1, heq.trans_le hh.2⟩
    exact spatialWeight_bound B hinput z hu hT₀ hs
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨hm, hn⟩ := hspace s hT le_rfl 0
    rw [show B.radius η / growthRadius η B.d B.v B.Pp B.ξp B.T = 1 from
      div_self (radius_pos B hT₀).ne'] at hm hn
    rw [div_self (size_pos B _).ne', mul_one] at hn
    exact ⟨hm, hn.trans (ENNReal.ofReal_le_ofReal (hCG.trans hCL))⟩
  · intro s t x hst hts
    let u := B.T * (t - s)
    let d := max u 2
    have hu : 0 ≤ u := mul_nonneg hT₀.le (sub_nonneg.mpr hst.le)
    have hd : 2 ≤ d := le_max_right _ _
    have hdT : d ≤ B.T := max_le
      (mul_le_of_le_one_right hT₀.le (by linarith)) hT
    have hs := smaller_side B hg (zero_le_one.trans hK) hd hdT hside
    have hh := (he₀ 0).2 u 1 hu le_rfl (by simpa only [max_eq_right (one_le_two : (1 : ℝ) ≤ 2)] using hs)
    have hh' := point_increment B hst hT₀ x (p := p) (D := C * B.size η d) (by
      simpa only [KernelScale.size, u, d, max_eq_right (one_le_two : (1 : ℝ) ≤ 2)] using hh)
    refine ⟨hh'.1, hh'.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [mul_div_assoc]
    have hratio := (size_ratio B hg hd hdT).2
    have hpow : (d / B.T) ^ δ ≤ ((t - s) + 2 / B.T) ^ δ := by
      apply Real.rpow_le_rpow (div_nonneg (by linarith) hT₀.le) _ hg.1.le
      apply (div_le_iff₀ hT₀).2
      have h := le_trans (max_le (le_add_of_nonneg_right (show 0 ≤ (2 : ℝ) by norm_num))
        (le_add_of_nonneg_left hu)) (le_of_eq
        (show u + 2 = ((t - s) + 2 / B.T) * B.T by dsimp [u]; field_simp))
      exact h
    calc
      _ ≤ C * (G * (d / B.T) ^ δ) := mul_le_mul_of_nonneg_left hratio hC₀.le
      _ = C * G * (d / B.T) ^ δ := by ring
      _ ≤ C * G * ((t - s) + 2 / B.T) ^ δ :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₀.le hG₀.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg (by positivity) _)
  · intro s τ z hτ hτ₁ hd
    let u := τ * B.T
    let r := growthRadius η B.d B.v B.Pp B.ξp u
    let k := B.radius η / r
    have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) (size_pos B _))
    have hk : 0 ≤ k := div_nonneg (radius_pos B hT₀).le hr.le
    have hut : u ≤ B.T := mul_le_of_le_one_left hT₀.le hτ₁
    have hsmall : k * τ ≤ Real.sqrt G := by
      have hb' := (radius_ratio B hg hd hut).1
      rw [show u / B.T = τ by dsimp [u]; field_simp] at hb'
      change (B.radius η / r) * τ ≤ _
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hr).2 hb' 
    have hbound : 1 + k * (2 * τ) ≤ L := by
      dsimp [L]
      linarith
    have hn := (hspace s hd hut z).2
    have hn' := lp_le_of_ae_le_mul (localOsc_measurable B s τ z).aemeasurable
      (show 0 ≤ 1 + k * (2 * τ) by positivity) (ae_of_all _ (localOsc_le B s z hk)) hn
    refine ⟨hn'.1, hn'.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hsize := (size_ratio B hg hd hut).2
    rw [show u / B.T = τ by dsimp [u]; field_simp] at hsize
    calc
      _ ≤ L * (C * (B.size η u / B.size η B.T)) :=
        mul_le_mul_of_nonneg_right hbound (by positivity [size_pos B u, size_pos B B.T])
      _ ≤ L * (C * (G * τ ^ δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize hC₀.le) (zero_le_one.trans hL)
      _ = _ := by ring

end KPZ.LimitHeights
