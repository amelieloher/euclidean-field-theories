module

public import KPZ.Defs.StationaryLaw
public import KPZ.Statements.Sec10.Boxes
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import KPZ.Proofs.Sec10.Stationary.Spatial
import KPZ.Proofs.Sec10.Stationary.LongTime
import KPZ.Proofs.Sec10.Stationary.TimeNorm
import KPZ.Proofs.Sec10.Stationary.ShortTime
import KPZ.Proofs.Sec10.Stationary.RadiusLog
import KPZ.Proofs.Sec10.Stationary.Scales
import KPZ.Proofs.Sec10.Stationary.Moments
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! The time increment at the origin with arbitrary smoothing (b ge 1),
Step 3 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

private theorem exponential_increment_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hm : AEMeasurable R P) {C p : ℝ} (hC : 0 ≤ C)
    (hp : 1 ≤ p) (h : (∫⁻ ω, ENNReal.ofReal (Real.exp |R ω|) ∂P) ≤ ENNReal.ofReal C) :
    MemLp R (ENNReal.ofReal p) P ∧ lpNorm R (ENNReal.ofReal p) P ≤ p * C ^ (1 / p) := by
  obtain ⟨M, hM, hh, hn⟩ := finite_exp_envelope (fun _ : Unit => R) (fun _ => hm) hC hp (fun _ => h)
  obtain ⟨hR, hRn⟩ := real_lp_domination hm hM (ae_of_all _ (hh ()))
  exact ⟨hR, hRn.trans (by simpa only [Fintype.card_unit, Nat.cast_one, Real.log_one, zero_add] using hn)⟩

private theorem flow_initial {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ 0 0 h ω = h := by
  unfold flow
  have he : evolve η d v ξ 0 0 h ω = h := by funext x; simp [evolve]
  rw [he]
  exact ContinuousMap.coe_injective (toHeight_of_continuous h.continuous)

private theorem shifted_smoothing_bound {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hμ : IsStationaryLaw η d v l μ) {H : Ω → Height} (hH : Measurable H) (hmap : P.map H = μ)
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {t r A p C b : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hA : 1 ≤ A) (hp : 1 ≤ p) (hC : 0 ≤ C) (hb : 1 ≤ b)
    (hrA : (b - 1) * A ≤ r ^ 2)
    (hF : MemLp (fun ω => weightedOsc r 0 (H ω)) (ENNReal.ofReal (p * 2)) P)
    (hFn : eLpNorm (fun ω => weightedOsc r 0 (H ω)) (ENNReal.ofReal (p * 2)) P ≤ ENNReal.ofReal (A * C)) :
    let V := fun ω => flow η d v ξ 0 t (H ω) ω
    let F := fun ω => smoothedHeight b (V ω) 0 - smoothedHeight 1 (V ω) 0
    MemLp F (ENNReal.ofReal p) P ∧ lpNorm F (ENNReal.ofReal p) P ≤ (131072 * (1 + C) ^ 2) * A := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hper := (Foundations.StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  rcases ht.eq_or_lt with he | ht
  · subst t
    simpa only [flow_initial] using smoothing_increment_norm hH hl hlt hper hr hA hp hC hb hrA hF hFn
  let V := fun ω => flow η d v ξ 0 t (H ω) ω
  obtain ⟨hV, hVp, hVc⟩ := profiles_time_law hd hv hdl hlt hξ hμ ht hH hmap hind
  have hpμ := hμ.2.1.mono fun _ h => h.1
  have hn := profile_lp_time hl hlt hV hVp hVc hpμ
    (x := id) (w := heightWeight r 0) continuous_id (continuous_heightWeight r 0)
    (fun x => zero_lt_one.trans_le (heightWeight_one_le hr 0 x)) 0 (ENNReal.ofReal (p * 2))
  change eLpNorm (weightedOsc r 0 ∘ V) (ENNReal.ofReal (p * 2)) P =
    eLpNorm (weightedOsc r 0) (ENNReal.ofReal (p * 2)) μ at hn
  have hm := aemeasurable_weightedOsc measurable_id hl hlt hpμ hr 0
  change AEMeasurable (weightedOsc r 0) μ at hm
  have hmp : MeasurePreserving H P μ := ⟨hH, hmap⟩
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp] at hn
  have hFV : MemLp (weightedOsc r 0 ∘ V) (ENNReal.ofReal (p * 2)) P :=
    hn.trans_lt hF.eLpNorm_lt_top
  exact smoothing_increment_norm hV hl hlt hVp hr hA hp hC hb hrA hFV (hn.trans_le hFn)

public theorem stationary_future_origin {η : Mollifier} {Cw : ℝ} (hw₁ : 1 ≤ Cw)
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
    ∀ {t b : ℝ}, 0 ≤ t → 1 ≤ b → K * growthRadius η d v P ξ (max t (max b 2)) ≤ l.toReal →
      let V := fun ω => smoothedHeight b (flow η d v ξl 0 t (H ω) ω) 0 -
        smoothedHeight 1 (H ω) 0 - velocity η d v P ξ * t
      MemLp V (ENNReal.ofReal p) Pl ∧ lpNorm V (ENNReal.ofReal p) Pl ≤
        C * twoEndedGrowthSize η d v P ξ (max t (max b 2)) := by
  obtain ⟨KS, hKS, hspatial⟩ := stationary_spatial (η := η) hw₁ hbox
  obtain ⟨KL, hKL, hlong⟩ := stationary_long_time (η := η) hw₁ hbox
  obtain ⟨CR, hCR, hshort⟩ := short_time_exp_moment η Cw hw₁
  obtain ⟨CG, hCG, hvelocity⟩ := deficit_bounds η Cw hw₁
  obtain ⟨G, δ, hG, hδ, hRat⟩ := stationary_growth_ratios η Cw hw₁
  let K := 2 * G * max KS KL
  have hG₀ := zero_lt_one.trans_le hG
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) (hKS.trans (le_max_left _ _))
  refine ⟨K, hK, ?_⟩
  intro p hp
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨CS, hCS, hS⟩ := hspatial (p * 2) (by linarith)
  obtain ⟨CL, hCL, hL⟩ := hlong p hp
  let CSm := 131072 * (1 + CS) ^ 2
  let CSh := p * CR ^ (1 / p) + CSm * (2 * G) + 2 * CG
  let CF := max CSh (CL * G)
  have hCSm : 0 < CSm := by dsimp only [CSm]; positivity
  have hCF : 0 < CF := (mul_pos hCL hG₀).trans_le (le_max_right _ _)
  refine ⟨CSm + CF, by positivity, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind t b ht hb hside
  let A := twoEndedGrowthSize η d v P ξ
  let r := growthRadius η d v P ξ
  let γ := velocity η d v P ξ
  let u := max t (max b 2)
  let W := fun ω => flow η d v ξl 0 t (H ω) ω
  have hu : 2 ≤ u := (le_max_right b 2).trans (le_max_right t _)
  have htu : t ≤ u := le_max_left _ _
  have hbu : b ≤ u := (le_max_left b 2).trans (le_max_right t _)
  have hA s : 1 ≤ A s := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hAp s : 0 < A s := zero_lt_one.trans_le (hA s)
  have hRsc {s : ℝ} (hs : 2 ≤ s) : r s ^ 2 = s * A s :=
    Real.sq_sqrt (mul_nonneg (by linarith) (hAp s).le)
  have hr {s : ℝ} (hs : 2 ≤ s) : 0 < r s := Real.sqrt_pos.2 (mul_pos (by linarith) (hAp s))
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hper := (Foundations.StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  have hratio := hRat Ω P ξ hξ d v hw
  obtain ⟨hcompare, _, _, _⟩ := stationary_scale_comparison hA hG hδ hratio
  have heligible (s : ℝ) (hs : 2 ≤ s) (hcomp : s ≤ u ∨ s ≤ 3) :
      A s ≤ 2 * G * A u ∧ r s ≤ 2 * G * r u := by
    by_cases h : s ≤ u
    · obtain ⟨hA', hr'⟩ := hcompare s u hs h
      change r s ≤ G * r u at hr'
      exact ⟨hA'.trans (by nlinarith only [mul_nonneg hG₀.le (hAp u).le]),
        hr'.trans (by nlinarith only [mul_nonneg hG₀.le (hr hu).le])⟩
    · have hsmall : s ≤ 3 := hcomp.resolve_left h
      have huu : u ≤ s := le_of_lt (lt_of_not_ge h)
      exact short_radius_uniform hG hA hu huu (by linarith only [hsmall, hu]) (hratio u s hu huu).2
  have hsideS (s : ℝ) (hs : 2 ≤ s) (hc : s ≤ u ∨ s ≤ 3) : KS * r s ≤ l.toReal := by
    refine le_trans (mul_le_mul (le_max_left KS KL) (heligible s hs hc).2 (hr hs).le (by positivity)) ?_
    calc
      _ = K * r u := by dsimp only [K]; ring
      _ ≤ _ := hside
  have hsideL (hs : 2 ≤ t) : KL * r t ≤ l.toReal := by
    refine le_trans (mul_le_mul (le_max_right KS KL) (heligible t hs (Or.inl htu)).2 (hr hs).le (by positivity)) ?_
    calc
      _ = K * r u := by dsimp only [K]; ring
      _ ≤ _ := hside
  have hx (s : ℝ) (hs : 2 ≤ s) (hc : s ≤ u ∨ s ≤ 3) :=
    hS hl₈ hlt hξ hξl hw hμ hH hmap hind hs (hsideS s hs hc) 0
  have hbr : (b - 1) * A u ≤ r u ^ 2 := by
    rw [hRsc hu]
    exact mul_le_mul_of_nonneg_right (by linarith) (hAp u).le
  obtain ⟨hsmooth, hsmoothN⟩ := shifted_smoothing_bound hd hv hdl hlt hξl hμ hH hmap hind
    ht (hr hu) (hA u) hp hCS.le hb hbr (hx u hu (Or.inl le_rfl)).1
      ((hx u hu (Or.inl le_rfl)).2.trans_eq (by rw [mul_comm]))
  let S := fun ω => smoothedHeight b (W ω) 0 - smoothedHeight 1 (W ω) 0
  let J := fun ω => smoothedHeight 1 (W ω) 0 - smoothedHeight 1 (H ω) 0 - γ * t
  change MemLp S (ENNReal.ofReal p) Pl at hsmooth
  change lpNorm S (ENNReal.ofReal p) Pl ≤ CSm * A u at hsmoothN
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hγ : |γ| ≤ CG := by
    obtain ⟨_, _, hγ₁, hγ₂, _⟩ := hvelocity Ω P ξ hξ d v hw
    exact abs_le.2 ⟨hγ₁, hγ₂.trans hCG.le⟩
  have hconstant : lpNorm (fun _ : Ωl => γ * t) (ENNReal.ofReal p) Pl ≤ CG * t := by
    have hPl : Pl.real univ = 1 := by simp [Measure.real]
    rw [lpNorm_const' (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top, hPl, Real.one_rpow, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hγ ht
  have hJ : MemLp J (ENNReal.ofReal p) Pl ∧ lpNorm J (ENNReal.ofReal p) Pl ≤ CF * A u := by
    rcases eq_or_lt_of_le ht with he | ht₀
    · have hJzero : J = 0 := by
        funext ω
        simp only [J, W, ← he, flow_initial, sub_self, mul_zero, Pi.zero_apply]
      rw [hJzero, lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg hCF.le (hAp u).le⟩
    by_cases hlong : 2 ≤ t
    · obtain ⟨hmem, hn⟩ := hL hl₈ hlt hξ hξl hw hμ hH hmap hind hlong (hsideL hlong)
      refine ⟨hmem, hn.trans ?_⟩
      have h := (hcompare t u hlong htu).1
      calc
        _ ≤ CL * (G * A u) := mul_le_mul_of_nonneg_left h hCL.le
        _ = (CL * G) * A u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hAp u).le
    · have ht₂ : t < 2 := lt_of_not_ge hlong
      let s := max (t + 1) 2
      have hs : 2 ≤ s := le_max_right _ _
      have hs₃ : s ≤ 3 := max_le (by linarith) (by norm_num)
      have hsS := hx s hs (Or.inr hs₃)
      have hss : (t + 1 - 1) * A s ≤ r s ^ 2 := by
        rw [hRsc hs, add_sub_cancel_right]
        exact mul_le_mul_of_nonneg_right ((by linarith : t ≤ t + 1).trans (le_max_left _ _)) (hAp s).le
      obtain ⟨hSM, hSN⟩ := smoothing_increment_norm hH hl hlt hper (hr hs) (hA s) hp hCS.le
        (by linarith : 1 ≤ t + 1) hss hsS.1 (hsS.2.trans_eq (by rw [mul_comm]))
      obtain ⟨hRm, hRe⟩ := hshort hl₈ hlt hξl hw hμ hH hmap hind ht₀ ht₂.le 0
      obtain ⟨hR, hRn⟩ := exponential_increment_norm hRm hCR.le hp hRe
      let R := fun ω => smoothedHeight 1 (W ω) 0 - smoothedHeight (t + 1) (H ω) 0
      let Q := fun ω => smoothedHeight (t + 1) (H ω) 0 - smoothedHeight 1 (H ω) 0
      have hJ' : J = (R + Q) - fun _ => γ * t := by
        funext ω
        dsimp only [J, R, Q, Pi.add_apply, Pi.sub_apply]
        ring
      rw [hJ']
      refine ⟨(hR.add hSM).sub (memLp_const _), (lpNorm_sub_le (hR.add hSM) hp').trans ?_⟩
      have hsA := (heligible s hs (Or.inr hs₃)).1
      have hQn : lpNorm Q (ENNReal.ofReal p) Pl ≤ CSm * A s := hSN
      calc
        _ ≤ lpNorm R (ENNReal.ofReal p) Pl + lpNorm Q (ENNReal.ofReal p) Pl + CG * t :=
          add_le_add (lpNorm_add_le hR hp') hconstant
        _ ≤ p * CR ^ (1 / p) + CSm * (2 * G * A u) + 2 * CG := by
          exact add_le_add (add_le_add hRn
            (hQn.trans (mul_le_mul_of_nonneg_left hsA hCSm.le)))
              (by nlinarith only [mul_le_mul_of_nonneg_left ht₂.le hCG.le])
        _ ≤ CSh * A u := by
          dsimp only [CSh]
          nlinarith only [hA u,
            mul_le_mul_of_nonneg_left (hA u) (show 0 ≤ p * CR ^ (1 / p) by positivity),
            mul_le_mul_of_nonneg_left (hA u) (show 0 ≤ 2 * CG by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hAp u).le
  have he : (fun ω => smoothedHeight b (W ω) 0 - smoothedHeight 1 (H ω) 0 - γ * t) =
      S + J := by
    funext ω
    dsimp only [S, J, Pi.add_apply]
    ring
  change MemLp (fun ω => smoothedHeight b (W ω) 0 - smoothedHeight 1 (H ω) 0 - γ * t) _ _ ∧ _
  rw [he]
  exact ⟨hsmooth.add hJ.1, (lpNorm_add_le hsmooth hp').trans
    ((add_le_add hsmoothN hJ.2).trans_eq (by rw [add_mul]))⟩

end KPZ.StationaryProof
