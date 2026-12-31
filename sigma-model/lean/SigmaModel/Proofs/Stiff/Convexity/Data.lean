module

public import SigmaModel.Proofs.Stiff.Convexity.ModifiedField
public import SigmaModel.Statements.Stiff.Inverse

/-!
# The conclusions of conditional convexity for one set of data

p.cpt.inverse, P2:L2521–2564. The frames are free: for every one of them the jet bounds
give the setup of the integral, and the small constants give the conclusions.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

variable {g : Grid} {d : ℕ}

/-- Every conclusion of the statement at one field, for small enough constants. -/
theorem field_conclusion {S : Setup g d} {cP B a rate r CT cstar : ℝ}
    (h : Small S cP B a rate r CT cstar) {Ch ch vh S1 CL K₁ K₂ η : ℝ}
    (hCh : 0 < Ch) (hvh : 0 < vh) (hrv : r ≤ vh) (hS1 : 1 ≤ S1)
    (hsum : letI := CompactMinimumTools.siteMetric g.fine
      ∀ y : g.X, ∑ x : g.X, Real.exp (-euclidRate (cstar / (g.L : ℝ)^2)
        (cstar / g.L) (B+1) * dist x y) ≤ S1)
    (hsmall : 2 / (cstar / (g.L : ℝ)^2) * S1 * CT * S.D.tests.τ^2 ≤ 1/128)
    (hηdef : η = Ch * Real.exp (-ch * S.D.b) * (K₁^2 + K₂ + K₁))
    (hηm : η * momentConst g.L r ≤ 1/2)
    (hηr : η * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤
      cP / (g.L : ℝ)^2 / 4)
    (hη1 : η ≤ 1) (hb : 1 ≤ S.D.b) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK : ∀ x z v w, ‖fderiv ℝ (S.spinSite x) z v‖ ≤ K₁ * ‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ (S.spinSite x)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖)
    (hHist : S.D.HistoryControl Ch ch vh) (hV : S.V ∈ chart (2 * S.D.tests.τ))
    {Cc ac : ℝ} {Ader : ℕ → ℝ} {j : ℕ} {Sstar : Config g.Y (d+1) → Config g.X (d+1)}
    (hcc : CompactCentreEstimates g S.D.φ S.D.incoming S.D.b S.D.tests.τ S.D.tests.kpen
      S.D.tests.δ S.D.tests.σ Cc ac Ader j Sstar S.D.centres)
    (hValid : S.D.tests.Valid) (hσ : S.D.tests.σ ≤ 1/200 * S.D.tests.τ)
    (hkδ : Real.sqrt (S.D.tests.kpen * S.D.tests.δ) ≤ S.D.tests.σ / 8)
    (hCL : 2 ≤ CL) (hCL1 : 2 / (cstar / (g.L : ℝ)^2) * S1 * CT ≤ CL) :
    ∃ zstar : EuclidCoords g.X d, (∀ z, S.D.W S.V S.E zstar ≤ S.D.W S.V S.E z) ∧
      (∀ z, S.D.W S.V S.E z ≤ S.D.W S.V S.E zstar → z = zstar) ∧
      (∀ x, ‖euclidSite zstar x‖ ≤ CL * S.D.tests.τ^3 ∧
        ‖euclidSite zstar x‖ < S.D.tests.τ/64) ∧
      (∀ N : Option ℕ, (∀ m, N = some m → 1 ≤ m) →
        let Wn := match N with | none => S.D.W S.V S.E | some m => S.D.WM S.V S.E m
        EuclidPotential Wn (cstar / (g.L : ℝ)^2) ∧ ConditionalRange cstar (B+1) Wn ∧
        Integrable (fun z => Real.exp (-S.D.b * Wn z)) ∧ 0 < euclidPartition S.D.b Wn ∧
        IsProbabilityMeasure (euclidLaw S.D.b Wn) ∧
        (∀ x u, 0 ≤ u → euclidLaw S.D.b Wn {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (CL * Real.exp (-(1 / (2 * (4/(cstar / (g.L : ℝ)^2) *
            (S1/(cstar / (g.L : ℝ)^2) + (d : ℝ) * S1 + 2)))) * S.D.b * u^2)))) := by
  have hτ : 0 < S.D.tests.τ := S.tau_pos
  have hτ1 : S.D.tests.τ < 1 := S.tau_lt
  have hb0 : 0 < S.D.b := by linarith
  have hγ := h.gamma_pos
  obtain ⟨zstar, hmin, huniq, hzs, hd0⟩ := h.minimiser hsum
  have hzs' : ∀ x, ‖siteL x zstar‖ ≤ S.D.tests.τ/128 := by
    intro x
    refine (hzs x).trans ?_
    have h1 := mul_le_mul_of_nonneg_right hsmall hτ.le
    have e : 2 / (cstar / (g.L : ℝ)^2) * S1 * CT * S.D.tests.τ^3 =
        2 / (cstar / (g.L : ℝ)^2) * S1 * CT * S.D.tests.τ^2 * S.D.tests.τ := by ring
    rw [e]
    linarith
  refine ⟨zstar, hmin, huniq, fun x => ?_, fun N hN => ?_⟩
  · refine ⟨(hzs x).trans (mul_le_mul_of_nonneg_right hCL1 (pow_nonneg hτ.le 3)), ?_⟩
    exact (hzs' x).trans_lt (by linarith)
  cases N with
  | none =>
    dsimp only
    obtain ⟨hpot, hcr, her⟩ := h.regular
    refine h.finish hb0 hS1 hCL hsum _ _ zstar hpot hcr her le_rfl ?_ fun x => ?_
    · rw [zero_pow two_ne_zero]
      exact div_nonneg zero_le_one hb0.le
    · refine norm_grad_le _ _ _ le_rfl fun u => ?_
      rw [hd0, _root_.zero_apply, zero_mul]
  | some m =>
    dsimp only
    have hm : 1 ≤ m := hN m rfl
    have hζ : 0 < S.D.tests.ζ := hValid.2.2.1
    have hks : 0 < S.D.tests.kpen * S.D.tests.δ :=
      mul_pos hValid.2.1 hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨T, hT, hmin'⟩ : ∃ T : Config g.X (d+1), T = Sstar S.V ∧
        g.IsMinimum S.D.φ S.D.b S.D.tests.τ S.D.incoming.K S.D.incoming.U S.V T := by
      refine ⟨_, rfl, hcc.1 S.V fun e => ?_⟩
      have := hV e
      linarith
    have hV4 : S.V ∈ chart (4 * S.D.tests.τ) := by
      intro e
      have := hV e
      linarith
    have hv : ∀ x, ‖S.centre x - siteL x zstar‖ ≤
        Real.sqrt (S.D.tests.kpen * S.D.tests.δ) / 8 := by
      intro x
      have h32 : ‖siteL x zstar‖ ≤ S.D.tests.τ/32 := (hzs' x).trans (by linarith)
      refine (S.centre_sub_le zstar x h32).trans ?_
      rw [← S.minimum_eq_q T hmin' zstar (fun y => (hzs' y).trans (by linarith)) huniq x, hT]
      exact (hcc.2.2.2.2 S.V hV4 x).1
    have hv4 : ∀ x, ‖S.centre x‖ ≤ 1/4 := by
      intro x
      have h1 := norm_le_norm_add_norm_sub' (S.centre x) (siteL x zstar)
      linarith [hv x, hzs' x]
    have hWM := S.WM_eq m
      (penDensity_density S.D.tests S.D.penCut hζ hks).smooth.continuous
      (wallDensity_density S.D.tests hValid S.D.wallCut hm).smooth.continuous
    have hk := modDensity_density S.D.tests hValid S.D.penCut S.D.wallCut hm hb0
    obtain ⟨⟨Bm, hpot, hcr, her⟩, hgrad⟩ :=
      h.modified hCh hvh hrv hηdef hηm hηr hb hK₁ hK₂ hK hHist hV hk hv4
    have hη0 : 0 ≤ η := by
      rw [hηdef]
      have h1 : 0 ≤ K₁^2 + K₂ + K₁ := by nlinarith only [sq_nonneg K₁, hK₁, hK₂]
      exact mul_nonneg (mul_nonneg hCh.le (Real.exp_pos _).le) h1
    have hflat : ∀ x, chordFun S.D.radial (S.centre x) (siteL x zstar) ≤
        min (S.D.tests.kpen * S.D.tests.δ) (S.D.tests.σ^2/4) := by
      intro x
      have hz4 : ‖siteL x zstar‖ ≤ 1/4 := (hzs' x).trans (by linarith)
      refine (chordFun_le S.D.radial (hv4 x) hz4).trans ?_
      have h1 : ‖siteL x zstar - S.centre x‖ ^ 2 ≤
          (Real.sqrt (S.D.tests.kpen * S.D.tests.δ) / 8) ^ 2 := by
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkδ 2
      rw [Real.sq_sqrt hks.le] at h2
      rw [div_pow, Real.sq_sqrt hks.le] at h1
      refine le_min (h1.trans (by linarith)) (h1.trans ?_)
      nlinarith only [h2, sq_nonneg S.D.tests.σ]
    rw [hWM]
    refine h.finish hb0 hS1 hCL hsum _ _ zstar hpot hcr her (div_nonneg hη0 hb0.le) ?_
      (hgrad zstar hd0 hflat)
    rw [div_pow, div_le_div_iff₀ (pow_pos hb0 2) hb0, one_mul, sq S.D.b]
    exact mul_le_mul_of_nonneg_right ((pow_le_one₀ hη0 hη1).trans hb) hb0.le

/-- The conclusions of the statement for every frame, from the jet bounds and the
smallness of the constants. -/
theorem data_conclusion (hg : g.Legal) (D : ConditionalData g d) (V : Config g.Y (d+1))
    {c B a csp M' p rate vh CT cstar Ch ch S1 CL K₁ K₂ : ℝ} {M : ℕ → ℝ}
    (hc : 0 < c) (hB : 0 < B) (hr : 0 < min rate vh) (hvh : 0 < vh) (hCT : 0 < CT)
    (hcs : 0 < cstar) (hcr : cstar ≤ min rate vh / 8) (hca : cstar ≤ a)
    (hcc4 : cstar ≤ c/4)
    (hne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hReg : Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K)
    (hTay : ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ z x, ‖D.q V E z x‖ = 1) ∧
      (∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D.φ q Y‖) ∧
      ∀ z m, 1 ≤ m → m ≤ 4 →
        ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
          (∃ i, (I i).isLeft) → (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
          |conditionalJet (conditionalRemainder D V E) V z I v| ≤
            CT * D.tests.τ^(4-m)*Real.exp (-rate*diameter (blockLabel g ∘ I)))
    (hPrec : D.Precision c B a)
    (hS1 : 1 ≤ S1)
    (hsum : letI := CompactMinimumTools.siteMetric g.fine
      ∀ y : g.X, ∑ x : g.X, Real.exp (-euclidRate (cstar / (g.L : ℝ)^2)
        (cstar / g.L) (B+1) * dist x y) ≤ S1)
    (hsmall : 2 / (cstar / (g.L : ℝ)^2) * S1 * CT * D.tests.τ^2 ≤ 1/128)
    (hTm : CT * D.tests.τ^2 * momentConst g.L (min rate vh) ≤ 1/2)
    (hTr : CT * D.tests.τ^2 *
      (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (min rate vh)) ≤
        c / (g.L : ℝ)^2 / 4)
    (hCh : 0 < Ch) (hb : 1 ≤ D.b)
    (hηm : Ch * Real.exp (-ch * D.b) * (K₁^2 + K₂ + K₁) * momentConst g.L (min rate vh) ≤
      1/2)
    (hηr : Ch * Real.exp (-ch * D.b) * (K₁^2 + K₂ + K₁) *
      (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (min rate vh)) ≤
        c / (g.L : ℝ)^2 / 4)
    (hη1 : Ch * Real.exp (-ch * D.b) * (K₁^2 + K₂ + K₁) ≤ 1)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK : ∀ (T : Amb (d+1)) (E : Amb d →L[ℝ] Amb (d+1)), ‖T‖ ≤ 1 → (∀ w, ‖E w‖ ≤ ‖w‖) →
      ∀ z v w : Amb d,
        ‖fderiv ℝ (siteSpin D.trunc D.tests.τ T E) z v‖ ≤ K₁ * ‖v‖ ∧
        ‖fderiv ℝ (fderiv ℝ (siteSpin D.trunc D.tests.τ T E)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖)
    (hHist : D.HistoryControl Ch ch vh) (hV : V ∈ chart (2 * D.tests.τ))
    {Cc ac : ℝ} {Ader : ℕ → ℝ} {j : ℕ} {Sstar : Config g.Y (d+1) → Config g.X (d+1)}
    (hcc : CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen
      D.tests.δ D.tests.σ Cc ac Ader j Sstar D.centres)
    (hValid : D.tests.Valid) (hσ : D.tests.σ ≤ 1/200 * D.tests.τ)
    (hkδ : Real.sqrt (D.tests.kpen * D.tests.δ) ≤ D.tests.σ / 8)
    (hCL : 2 ≤ CL) (hCL1 : 2 / (cstar / (g.L : ℝ)^2) * S1 * CT ≤ CL)
    (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E) :
    ∃ zstar : EuclidCoords g.X d, (∀ z, D.W V E zstar ≤ D.W V E z) ∧
      (∀ z, D.W V E z ≤ D.W V E zstar → z = zstar) ∧
      (∀ x, ‖euclidSite zstar x‖ ≤ CL * D.tests.τ^3 ∧
        ‖euclidSite zstar x‖ < D.tests.τ/64) ∧
      (∀ N : Option ℕ, (∀ m, N = some m → 1 ≤ m) →
        let Wn := match N with | none => D.W V E | some m => D.WM V E m
        EuclidPotential Wn (cstar / (g.L : ℝ)^2) ∧ ConditionalRange cstar (B+1) Wn ∧
        Integrable (fun z => Real.exp (-D.b * Wn z)) ∧ 0 < euclidPartition D.b Wn ∧
        IsProbabilityMeasure (euclidLaw D.b Wn) ∧
        (∀ x u, 0 ≤ u → euclidLaw D.b Wn {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (CL * Real.exp (-(1 / (2 * (4/(cstar / (g.L : ℝ)^2) *
            (S1/(cstar / (g.L : ℝ)^2) + (d : ℝ) * S1 + 2)))) * D.b * u^2)))) := by
  have hnorm : ∀ x, ‖D.pred V x‖ = 1 := fun x => (hE x).1
  choose e he using fun x => (hE x).2.1
  have hEe : E = fun x => ⇑(e x) := funext he
  subst hEe
  obtain ⟨t1, t2, t3⟩ := hTay _ hE
  have hdom : ∀ z, ∃ q : Config g.X (d+1),
      (∀ x, (q x : Amb (d+1)) = D.q V (fun x => ⇑(e x)) z x) ∧
      q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0 := by
    intro z
    let q : Config g.X (d+1) := fun x =>
      ⟨D.q V (fun x => ⇑(e x)) z x, mem_sphere_zero_iff_norm.mpr (t1 z x)⟩
    have h1 := t2 z q (fun _ => rfl)
    refine ⟨q, fun _ => rfl, fun b => (h1.1 b).trans (by linarith), fun Y h0 => ?_⟩
    have h2 := h1.2 Y
    rw [h0, norm_zero] at h2
    linarith
  let S : Setup g d :=
    { D := D
      V := V
      e := e
      predict_ne := hne
      perp := fun x u => (hE x).2.2 u
      tau_pos := hτ
      tau_lt := hτ1
      smoothU := hReg.1
      domain := hdom }
  have hSm : Small S c B a rate (min rate vh) CT cstar :=
    { legal := hg
      precision := hPrec
      jets := t3
      cP_pos := hc
      B_pos := hB
      r_pos := hr
      r_le := min_le_left _ _
      CT_pos := hCT
      cstar_pos := hcs
      cstar_r := hcr
      cstar_a := hca
      cstar_cP := hcc4
      mom := hTm
      row := hTr }
  have hKS : ∀ x z v w, ‖fderiv ℝ (S.spinSite x) z v‖ ≤ K₁ * ‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ (S.spinSite x)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖ := fun x z v w =>
    hK (D.pred V x) (e x).toContinuousLinearMap (hnorm x).le
      (fun w => ((e x).norm_map w).le) z v w
  exact field_conclusion (S := S) hSm hCh hvh (min_le_right _ _) hS1 hsum hsmall rfl hηm hηr
    hη1 hb hK₁ hK₂ hKS hHist hV hcc hValid hσ hkδ hCL hCL1

end SigmaModel.ConditionalConvexity
