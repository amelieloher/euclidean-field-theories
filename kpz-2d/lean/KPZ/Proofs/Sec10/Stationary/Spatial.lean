module

public import KPZ.Proofs.Sec10.Stationary.Observables
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Stationary.AnnulusNorm
import KPZ.Proofs.Sec10.Stationary.BoxInput
import KPZ.Proofs.Sec10.Stationary.BootstrapStep
import KPZ.Proofs.Sec10.Stationary.RepBounds
import KPZ.Proofs.Sec10.Stationary.Scales
import KPZ.Proofs.Sec10.Stationary.RadiusLog
import KPZ.Proofs.Sec10.Stationary.Translation
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! Closing the stationary spatial bootstrap, Steps 1 and 2 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

private theorem close_bound {T : Set ℝ} {D : ℝ → ℝ} {D₀ C : ℝ} (hD₀ : 0 ≤ D₀) (hC : 0 ≤ C)
    (hseed : ∀ t ∈ T, D t ≤ D₀)
    (hstep : ∀ B ≥ 0, (∀ t ∈ T, D t ≤ B) → ∀ t ∈ T, D t ≤ B / 2 + C) :
    ∀ t ∈ T, D t ≤ 2 * C := by
  let S := insert 0 (D '' T)
  let B := sSup S
  have hbdd : BddAbove S := by
    refine ⟨D₀, ?_⟩
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact hD₀
    · exact hseed t ht
  have hB : 0 ≤ B := le_csSup hbdd (mem_insert _ _)
  have he t (ht : t ∈ T) : D t ≤ B := le_csSup hbdd (mem_insert_of_mem _ (mem_image_of_mem _ ht))
  have hB' : B ≤ B / 2 + C := by
    apply csSup_le ⟨0, mem_insert _ _⟩
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · positivity
    · exact hstep B hB he t ht
  intro t ht
  linarith only [he t ht, hB']

private theorem disk_seed_lp {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r →
      lpNorm (fun h => (diskOsc r 0 h).toReal) (ENNReal.ofReal p) μ ≤ B := by
  obtain ⟨B, hB, hseed⟩ := uniform_periodic_seed hl hlt
  refine ⟨B, hB, fun r hr => ?_⟩
  have hm := (aemeasurable_diskOsc measurable_id hl hlt hμ r 0).ennreal_toReal
  have hpt : ∀ᵐ h : Height ∂μ, |(diskOsc r 0 h).toReal| ≤ B := by
    filter_upwards [hμ] with h hh
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hB]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hseed h hh r 0 hr).1)
  have h := (real_lp_domination hm (memLp_const (p := ENNReal.ofReal p) B) hpt).2
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hP : μ.real univ = 1 := by simp [Measure.real]
  rwa [lpNorm_const' (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top, hP,
    Real.one_rpow, mul_one, Real.norm_of_nonneg hB] at h

private theorem normalized_profile {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Height} (hH : Measurable H) {μ : Measure Height} [IsProbabilityMeasure μ]
    (hmap : P.map H = μ) {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h) (hHper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    {r A p B : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hB : lpNorm (fun h => (weightedOsc r 0 h).toReal) (ENNReal.ofReal p) μ ≤ A * B) :
    let X := fun ω => (weightedOsc r 0 (H ω)).toReal / A
    MemLp X (ENNReal.ofReal p) P ∧ lpNorm X (ENNReal.ofReal p) P ≤ B ∧
      ∀ᵐ ω ∂P, ∀ x : Plane, |smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0| ≤
        A * X ω * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ) := by
  obtain ⟨D, hD, hseed⟩ := uniform_periodic_seed hl hlt
  have hfin : ∀ᵐ ω ∂P, weightedOsc r 0 (H ω) ≠ ⊤ :=
    hHper.mono fun ω hω => ((hseed (H ω) hω r 0 hr).2.trans_lt ENNReal.ofReal_lt_top).ne
  let f : Height → ℝ := fun h => (weightedOsc r 0 h).toReal
  have hm := (aemeasurable_weightedOsc measurable_id hl hlt hper hr 0).ennreal_toReal
  change AEMeasurable f μ at hm
  let X := A⁻¹ • (f ∘ H)
  have hx : X = fun ω => (weightedOsc r 0 (H ω)).toReal / A := by
    funext ω
    simp [X, f, Function.comp_apply, div_eq_mul_inv, mul_comm]
  have hmp : MeasurePreserving H P μ := ⟨hH, hmap⟩
  have hfm : MemLp f (ENNReal.ofReal p) μ := MemLp.of_bound hm.aestronglyMeasurable D (by
    filter_upwards [hper] with h hh
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hD]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hseed h hh r 0 hr).2)
  have hfH : MemLp (f ∘ H) (ENNReal.ofReal p) P := hfm.comp_measurePreserving hmp
  have he : lpNorm (f ∘ H) (ENNReal.ofReal p) P = lpNorm f (ENNReal.ofReal p) μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp]
  rw [← hx]
  refine ⟨hfH.const_smul _, ?_, ?_⟩
  · dsimp only [X]
    rw [lp_nonneg_smul (inv_nonneg.mpr hA.le), he, ← div_eq_inv_mul, div_le_iff₀ hA, mul_comm B A]
    exact hB
  · filter_upwards [hfin] with ω hω
    intro x
    have hh := weightedOsc_point hr 0 hω x
    simp only [heightWeight, sub_zero] at hh
    rwa [hx, mul_comm A, div_mul_cancel₀ _ hA.ne']

private theorem annulus_sequences {G : ℝ} (hG : 1 ≤ G) {r A : ℝ → ℝ}
    (hsize : ∀ S T : ℝ, 2 ≤ S → S ≤ T → A T ≤ G * (r T / r S) ^ (2 / 3 : ℝ) * A S)
    (hstep : ∀ S, 2 ≤ S → 2 * r S ≤ r ((4 * G) * S) ∧ r ((4 * G) * S) ≤ (4 * G ^ 2) * r S)
    {t : ℝ} (ht : 2 ≤ t) :
    let u := fun j : ℕ => (4 * G) ^ j * t
    (∀ j, t ≤ u j) ∧
    (∀ j, 2 * r (u j) ≤ r (u (j + 1))) ∧
    (∀ j, r (u (j + 1)) ≤ 4 * G ^ 2 * r (u j)) ∧
    ∀ j, A (u j) ≤ G * (r (u j) / r t) ^ (2 / 3 : ℝ) * A t := by
  let u := fun j : ℕ => (4 * G) ^ j * t
  have ht₀ : 0 ≤ t := by linarith
  have hu j : t ≤ u j := le_mul_of_one_le_left ht₀ (one_le_pow₀ (by linarith))
  have he j : u (j + 1) = (4 * G) * u j := by dsimp only [u]; rw [pow_succ]; ring
  refine ⟨hu, ?_, ?_, fun j => hsize t (u j) ht (hu j)⟩
  · intro j
    change 2 * r (u j) ≤ r (u (j + 1))
    rw [he]
    exact (hstep _ (ht.trans (hu j))).1
  · intro j
    change r (u (j + 1)) ≤ 4 * G ^ 2 * r (u j)
    rw [he]
    exact (hstep _ (ht.trans (hu j))).2

public theorem stationary_spatial {η : Mollifier} {Cw : ℝ} (hw₁ : 1 ≤ Cw)
    (hbox : PeriodicBoxBounds.Stmt) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {Ωl : Type} [MeasurableSpace Ωl] {Pl : Measure Ωl} [IsProbabilityMeasure Pl]
      {ξl : NoiseSpace l → Ωl → ℝ}, IsRegularWhiteNoise l ξl Pl →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
    ∀ {H : Ωl → Height}, Measurable H → Pl.map H = μ →
      Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξl (Ici 0 ×ˢ univ)) Pl →
    ∀ {t : ℝ}, 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal → ∀ y : Plane,
      MemLp (fun ω => weightedOsc (growthRadius η d v P ξ t) y (H ω)) (ENNReal.ofReal p) Pl ∧
      eLpNorm (fun ω => weightedOsc (growthRadius η d v P ξ t) y (H ω)) (ENNReal.ofReal p) Pl ≤
        ENNReal.ofReal (C * twoEndedGrowthSize η d v P ξ t) := by
  obtain ⟨K, hK, hΘ⟩ := stationaryTheta_from_box (η := η) hw₁ hbox
  obtain ⟨G, δ, hG, hδ, hRat⟩ := stationary_growth_ratios η Cw hw₁
  obtain ⟨CAnn, hCAnn, hann⟩ := stationary_annulus_norm (zero_lt_one.trans_le hK) hG
    (show 1 ≤ 4 * G ^ 2 by nlinarith only [one_le_pow₀ hG (n := 2)])
  obtain ⟨CR, hCR, hrep⟩ := stationary_rep_bounds η Cw hw₁
  let ε := (2 * CAnn)⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨D, hD, hstep⟩ := spatial_step_norm hε
  refine ⟨K, hK, ?_⟩
  intro p hp
  have hpp : 1 ≤ p * (10 / 9) := by nlinarith only [hp]
  obtain ⟨CT, hCT, htheta⟩ := hΘ (p * (10 / 9)) hpp
  let CLog := G / δ + 2
  let CM := Real.log 50 + 2 * CLog + p * CR ^ (1 / p)
  let CS := D * (1 + CT ^ (10 / 9 : ℝ)) + 6 * CM + 2
  have hCM : 0 ≤ CM := by
    dsimp only [CM, CLog]
    have hp₀ : 0 ≤ p := zero_le_one.trans hp
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    exact add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity)
  have hCS : 0 < CS := by dsimp only [CS]; positivity
  refine ⟨CAnn * (2 * CS), by positivity, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind
  let A := twoEndedGrowthSize η d v P ξ
  let r := growthRadius η d v P ξ
  let γ := velocity η d v P ξ
  have hA t : 1 ≤ A t := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hAp t : 0 < A t := zero_lt_one.trans_le (hA t)
  have hRsc {t : ℝ} (ht : 2 ≤ t) : r t ^ 2 = t * A t :=
    Real.sq_sqrt (mul_nonneg (by linarith) (hAp t).le)
  have hr {t : ℝ} (ht : 2 ≤ t) : 0 < r t := Real.sqrt_pos.2 (mul_pos (by linarith) (hAp t))
  have hr' {t : ℝ} (ht : 2 ≤ t) : 6 / 5 ≤ r t := by
    apply (sq_le_sq₀ (by norm_num) (hr ht).le).1
    rw [hRsc ht]
    exact (by linarith : (6 / 5 : ℝ) ^ 2 ≤ t).trans
      (le_mul_of_one_le_right (by linarith) (hA t))
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let : IsProbabilityMeasure μ := hμ.1
  have hper := hμ.2.1.mono fun _ h => h.1
  have hHper := (StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  obtain ⟨_, hscale, hdouble, _⟩ := stationary_scale_comparison hA hG hδ
    (hRat Ω P ξ hξ d v hw)
  have hlog (t : ℝ) (ht : 2 ≤ t) : Real.log (r t) ≤ CLog * A t :=
    radius_log_uniform hA hG hδ (fun s hs => (hRat Ω P ξ hξ d v hw 2 s le_rfl hs).1) ht
  let T := {t : ℝ | 2 ≤ t ∧ K * r t ≤ l.toReal}
  let J (t : ℝ) := lpNorm (fun h => (diskOsc (r t) 0 h).toReal) (ENNReal.ofReal p) μ / A t
  obtain ⟨D₀, hD₀, hseed⟩ := disk_seed_lp hl hlt hper hp
  have hJseed (t : ℝ) (ht : t ∈ T) : J t ≤ D₀ :=
    (div_le_iff₀ (hAp t)).2 ((hseed _ (hr ht.1)).trans (le_mul_of_one_le_right hD₀ (hA t)))
  have hweighted (B : ℝ) (hB : 0 ≤ B) (hJ : ∀ t ∈ T, J t ≤ B) (t : ℝ) (ht : t ∈ T) :
      lpNorm (fun h => (weightedOsc (r t) 0 h).toReal) (ENNReal.ofReal p) μ ≤ A t * (CAnn * B) := by
    let u := fun j : ℕ => (4 * G) ^ j * t
    have h0 : u 0 = t := by simp [u]
    obtain ⟨hu, hstepU, hupU, hsizeU⟩ := annulus_sequences hG hscale hdouble ht.1
    have he := hann hd hv hdl hlt hμ hp hB (r ∘ u) (A ∘ u) (by simpa only [Function.comp_apply, h0] using hr ht.1)
      (fun j => hAp (u j)) (by simpa only [Function.comp_apply, h0] using ht.2) hstepU hupU
      (fun j => by
        change A (u j) ≤ G * (r (u j) / r (u 0)) ^ (2 / 3 : ℝ) * A (u 0)
        rw [h0]
        exact hsizeU j) (fun j hj =>
        (div_le_iff₀ (hAp (u j))).1 (hJ (u j) ⟨ht.1.trans (hu j), hj⟩))
    simpa only [Function.comp_apply, h0, mul_comm (CAnn * B)] using he
  have hJstep (B : ℝ) (hB : 0 ≤ B) (hJ : ∀ t ∈ T, J t ≤ B) (t : ℝ) (ht : t ∈ T) :
      J t ≤ B / 2 + CS := by
    let X := fun ω => (weightedOsc (r t) 0 (H ω)).toReal / A t
    let Θ := stationaryTheta η d v ξl t (r t) γ (A t)
    let V := fun ω => flow η d v ξl 0 t (H ω) ω
    obtain ⟨hXm, hXn, hXb⟩ := normalized_profile hH hmap hl hlt hper hHper (hr ht.1) (hAp t)
      (hweighted B hB hJ t ht)
    obtain ⟨hTm, hTn, hTb⟩ := htheta hl₈ hlt hξ hξl hw ht.1 ht.2
    have hX₀ (ω : Ωl) : 0 ≤ X ω := div_nonneg ENNReal.toReal_nonneg (hAp t).le
    have hΘ₀ := stationaryTheta_nonneg η d v ξl t (r t) γ (hAp t).le
    obtain ⟨M, hMm, hMn, hpoint⟩ := hrep hl₈ hlt hξl hw hμ hH hmap hind ht.1 (hA t) (hr' ht.1)
      (hRsc ht.1) X Θ hX₀ hΘ₀ hXb hTb p hp
    have hMn' : lpNorm M (ENNReal.ofReal p) Pl / A t ≤ CM := by
      apply (div_le_iff₀ (hAp t)).2
      have hh := removal_grid_log (hA t) (by linarith only [hr' ht.1]) (hlog t ht.1)
      dsimp only [CM]
      nlinarith only [hMn, hh, hA t, mul_le_mul_of_nonneg_left (hA t)
        (show 0 ≤ p * CR ^ (1 / p) from mul_nonneg (zero_le_one.trans hp) (by positivity))]
    obtain ⟨hV, hVp, hVc⟩ := profiles_time_law hd hv hdl hlt hξl hμ
      (by linarith only [ht.1] : 0 < t) hH hmap hind
    have hY := aemeasurable_diskOsc hV hl hlt hVp (r t) 0
    have hy := hstep hp (hA t) hX₀ hΘ₀ hXm hTm hMm hY (hpoint.mono fun _ h => h.1)
    have hnormV := profile_lp_time hl hlt hV hVp hVc hper
      (x := fun x : Metric.closedBall (0 : Plane) (r t) => 0 + x.1) (w := fun _ => 1)
      (continuous_const.add continuous_subtype_val) continuous_const (fun _ => one_pos) 0 (ENNReal.ofReal p)
    change eLpNorm (diskOsc (r t) 0 ∘ V) (ENNReal.ofReal p) Pl =
      eLpNorm (diskOsc (r t) 0) (ENNReal.ofReal p) μ at hnormV
    obtain ⟨D', _, hseed'⟩ := uniform_periodic_seed hl hlt
    have hVfin : ∀ᵐ ω ∂Pl, (diskOsc (r t) 0 ∘ V) ω ≠ ⊤ := hVp.mono fun ω hh =>
      ((hseed' (V ω) hh (r t) 0 (hr ht.1)).1.trans_lt ENNReal.ofReal_lt_top).ne
    have hfin : ∀ᵐ h ∂μ, diskOsc (r t) 0 h ≠ ⊤ := hper.mono fun h hh =>
      ((hseed' h hh (r t) 0 (hr ht.1)).1.trans_lt ENNReal.ofReal_lt_top).ne
    rw [ofReal_toReal_profile hVfin, ofReal_toReal_profile hfin] at hnormV
    have hnormVR : lpNorm (fun ω => (diskOsc (r t) 0 (V ω)).toReal) (ENNReal.ofReal p) Pl =
      lpNorm (fun h => (diskOsc (r t) 0 h).toReal) (ENNReal.ofReal p) μ :=
        congrArg ENNReal.toReal hnormV
    change lpNorm (fun ω => (diskOsc (r t) 0 (V ω)).toReal) (ENNReal.ofReal p) Pl / A t ≤
      ε * lpNorm X (ENNReal.ofReal p) Pl +
      D * (1 + lpNorm Θ (ENNReal.ofReal (p * (10 / 9))) Pl ^ (10 / 9 : ℝ)) +
        6 * (lpNorm M (ENNReal.ofReal p) Pl / A t) + 2 at hy
    change lpNorm X (ENNReal.ofReal p) Pl ≤ CAnn * B at hXn
    change lpNorm Θ (ENNReal.ofReal (p * (10 / 9))) Pl ≤ CT at hTn
    rw [hnormVR] at hy
    have hTpow := Real.rpow_le_rpow lpNorm_nonneg hTn (by norm_num : (0 : ℝ) ≤ 10 / 9)
    have hhalf : ε * (CAnn * B) = B / 2 := by dsimp only [ε]; field_simp
    dsimp only [J, CS]
    linarith only [hy, mul_le_mul_of_nonneg_left hXn hε.le, hhalf,
      mul_le_mul_of_nonneg_left (add_le_add_right hTpow 1) hD.le, hMn']
  have hb := close_bound hD₀ hCS.le hJseed hJstep
  intro t ht htK y
  have hreal := hweighted (2 * CS) (by positivity) hb t ⟨ht, htK⟩
  obtain ⟨D', hD', hseed'⟩ := uniform_periodic_seed hl hlt
  have hfin : ∀ᵐ h ∂μ, weightedOsc (r t) 0 h ≠ ⊤ := hper.mono fun h hh =>
    ((hseed' h hh (r t) 0 (hr ht)).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hfm := aemeasurable_weightedOsc measurable_id hl hlt hper (hr ht) y
  change AEMeasurable (weightedOsc (r t) y) μ at hfm
  have hmp : MeasurePreserving H Pl μ := ⟨hH, hmap⟩
  have he := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) hfm.aestronglyMeasurable hmp
  rw [weightedOsc_translate hd hv hdl hlt hμ (hr ht) y, ofReal_toReal_profile hfin] at he
  have hmem : MemLp (fun h => (weightedOsc (r t) 0 h).toReal) (ENNReal.ofReal p) μ := by
    have hm := (aemeasurable_weightedOsc measurable_id hl hlt hper (hr ht) 0).ennreal_toReal
    refine MemLp.of_bound hm.aestronglyMeasurable D' ?_
    filter_upwards [hper] with h hh
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [← ENNReal.toReal_ofReal hD']
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hseed' h hh (r t) 0 (hr ht)).2
  have hn := ENNReal.ofReal_le_ofReal hreal
  rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, mul_comm (A t)] at hn
  change MemLp (weightedOsc (r t) y ∘ H) (ENNReal.ofReal p) Pl ∧ _
  exact ⟨he.trans_lt hmem.eLpNorm_lt_top, he.trans_le hn⟩

end KPZ.StationaryProof
