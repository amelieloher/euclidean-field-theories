module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Variance
public import SigmaModel.Proofs.Stiff.Convexity.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof
public import SigmaModel.Proofs.Stiff.LocalMinimum.Proof

/-!
# The residual variance for one conditional datum, P2:L2521–2564, L3592–3602, L5508–5511
Target: `TiltGrowthVariance`.

All the estimates of the conditional law that the variance of the test needs: convexity and
concentration, the Taylor bounds, the cubic bound of the minimiser and the centre guard.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Tilt MeasureTheory

/-- The numerical step of the guard on the centres. -/
private theorem guard_num {τ σ Cc M KM : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCc : 0 ≤ Cc)
    (hKM : 0 ≤ KM) (hM0 : 0 ≤ M) (hM : M ≤ KM * τ) (hσ : σ ≤ τ / 200)
    (hτc : τ * (64 * (Cc * (KM + KM ^ 2) + 1)) ≤ 1) :
    Cc * (τ ^ 2 * M + M ^ 2) + 2 * σ < τ / 32 := by
  have h1 : τ ^ 2 * M + M ^ 2 ≤ (KM + KM ^ 2) * τ ^ 2 := by
    have h2 : τ ^ 2 * M ≤ τ ^ 2 * (KM * τ) := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    have h3 : M ^ 2 ≤ (KM * τ) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have h4 : τ ^ 2 * (KM * τ) ≤ KM * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hKM (sq_nonneg τ))
      nlinarith
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h1 hCc
  have h6 : Cc * ((KM + KM ^ 2) * τ ^ 2) ≤ τ / 64 := by
    have h7 : τ * (Cc * (KM + KM ^ 2)) ≤ 1 / 64 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 hτ.le
    nlinarith
  linarith

/-- The centres are close to the predictions on the chart. -/
private theorem centres_guard {g : Grid} {d : ℕ} (W : ConditionalData g d)
    {Cc ac KM : ℝ} {Ader : ℕ → ℝ} {j : ℕ}
    (hcen : ∃ Sstar, CompactCentreEstimates g W.φ W.incoming W.b W.tests.τ W.tests.kpen
      W.tests.δ W.tests.σ Cc ac Ader j Sstar W.centres)
    {V : Config g.Y (d+1)} (hV : V ∈ chart W.tests.τ) (hτ : 0 < W.tests.τ)
    (hτ1 : W.tests.τ ≤ 1) (hCc : 0 ≤ Cc) (hKM : 0 ≤ KM)
    (hmaj : ∀ x, g.majorant ac V x ≤ KM * W.tests.τ) (hσ : W.tests.σ ≤ W.tests.τ / 200)
    (hτc : W.tests.τ * (64 * (Cc * (KM + KM ^ 2) + 1)) ≤ 1) (x : g.X) :
    ‖(W.centres V x : Amb (d+1)) - W.pred V x‖ + 2 * W.tests.σ < W.tests.τ / 32 := by
  obtain ⟨Sstar, -, -, -, -, h⟩ := hcen
  have hV4 : V ∈ chart (4 * W.tests.τ) := fun e => (hV e).trans_le (by linarith)
  have h1 := (h V hV4 x).2.2
  change ‖(W.centres V x : Amb (d+1)) - g.T W.φ W.incoming.K V x‖ + _ < _
  refine (add_le_add h1 le_rfl).trans_lt ?_
  refine guard_num hτ hτ1 hCc hKM ?_ (hmaj x) hσ hτc
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

/-- The variance of the test under the compact residual law of one conditional datum, with
all constants chosen before the grid and the datum. -/
theorem exists_data_variance (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (c B a csp vh : ℝ) (hc : 0 < c) (hB : 0 < B) (ha : 0 < a) (hcsp : 0 < csp) (hvh : 0 < vh)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → 8 ≤ (L : ℝ) * csp →
    ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
    ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧
    ∀ t : Tests, t.Valid → t.τ ≤ τ₀ → t.σ ≤ σ₀ * t.τ → Real.sqrt t.δ ≤ t.τ ^ 3 →
      Real.sqrt (t.kpen * t.δ) ≤ t.σ / 8 →
    ∀ (penCut : PassProfile (2 * t.σ ^ 2) (4 * t.σ ^ 2)) (wallCut : PassProfile 1 2)
      (j : ℕ) (Ader : ℕ → ℝ) (Ch ch lam : ℝ), 0 < Ch → 0 < ch → 0 < lam →
    ∃ b₀ C : ℝ, 1 ≤ b₀ ∧ 0 < C ∧
    ∀ (g : Grid), g.L = L → ∀ W : ConditionalData g d, W.φ = φ → W.tests = t →
      W.trunc = trunc → W.radial = radial → W.wallCut = wallCut → HEq W.penCut penCut →
      b₀ ≤ W.b → W.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
      ∀ V ∈ chart t.τ,
      0 < g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V →
      IsProbabilityMeasure (compactResidual W V) ∧
      ∀ x : g.X,
        ∫ q, (test g φ lam x q - ∫ q', test g φ lam x q' ∂compactResidual W V) ^ 2
            ∂compactResidual W V ≤
          C * W.b⁻¹ * (W.b⁻¹ + edgeCost V (g.index x)) := by
  obtain ⟨cstar, Cstar, hcs, -, Hconv⟩ :=
    ConditionalConvexity.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rateT, -, Htay⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  obtain ⟨Lc, hLc, Hconv⟩ := Hconv csp hcsp
  obtain ⟨Lt, -, Htay⟩ := Htay csp hcsp
  obtain ⟨Lm, -, Hmin⟩ := ConditionalLocalMinimum.proof d hd c B a csp hc hB ha hcsp
  refine ⟨max Lc (max Lt Lm), hLc.trans (le_max_left _ _), fun L hL hLcsp
    M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  have hL1 : Lc ≤ L := (le_max_left _ _).trans hL
  have hL2 : Lt ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : Lm ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL10 : 10 ≤ L := hLc.trans hL1
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨τv, σv, CL, cL, hτv, hτv1, hσv, -, hCL, hcL, Hconv⟩ :=
    Hconv L hL1 hLcsp M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨Ct, τt, -, hτt, -, Htay'⟩ := Htay L hL2 hLcsp M M' hM hM'
  obtain ⟨CM, rate, τm, hCM, hrate, hτm, Hmin'⟩ := Hmin L hL3 hLcsp trunc M M' hM hM'
  set KM : ℝ := 8 * CompactMargins.expMass ac with hKM
  have hKM0 : 0 ≤ KM := mul_nonneg (by norm_num) (CompactMargins.expMass_pos hac).le
  have hEr : 0 < CompactMargins.expMass rate := CompactMargins.expMass_pos hrate
  obtain ⟨τg, hτg, hτgm⟩ : ∃ τg : ℝ, 0 < τg ∧
      τg * (64 * (Cc * (KM + KM ^ 2) + 1)) = 1 := by
    have h0 : 0 < 64 * (Cc * (KM + KM ^ 2) + 1) := by
      have : 0 ≤ Cc * (KM + KM ^ 2) := mul_nonneg hCc.le (by positivity)
      linarith
    exact ⟨_, inv_pos.mpr h0, inv_mul_cancel₀ h0.ne'⟩
  refine ⟨min (min τv τt) (min τm (min τg (min (4 * (L : ℝ))⁻¹
    (8 * CompactMargins.expMass rate)⁻¹))), min σv (1/200), by
      refine lt_min (lt_min hτv hτt) (lt_min hτm (lt_min hτg (lt_min ?_ ?_))) <;> positivity,
    lt_min hσv (by norm_num), fun t ht htτ htσ hδ1 hδ2 penCut wallCut j Ader Ch ch lam
    hCh hch hlam => ?_⟩
  simp only [le_min_iff] at htτ
  obtain ⟨⟨hτ1, hτ2⟩, hτ3, hτ4, hτ5, hτ6⟩ := htτ
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have hσ0 : 0 < t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hτlt1 : t.τ < 1 := hτ1.trans_lt hτv1
  have hτL : t.τ * (4 * (L : ℝ)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]
    exact hτ5
  have hτE : 8 * t.τ * CompactMargins.expMass rate ≤ 1 := by
    have h : t.τ * (8 * CompactMargins.expMass rate) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]
      exact hτ6
    linear_combination h
  have hσ1 : t.σ ≤ t.τ / 200 := by
    refine htσ.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le).trans_eq ?_)
    ring
  have hrad : ConditionalRadii t τv σv :=
    ⟨hτ, hτ1, hσ0, htσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le), hδ1, hδ2⟩
  obtain ⟨b₂, hb₂, N₀, -, Hconv'⟩ :=
    Hconv t ht hrad penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨Cr, hCr, Hres⟩ := exists_residual_variance_le d hd trunc cstar CL cL CM rate B a lam
    hcs hCL hcL hCM hrate hB ha hlam.le L
  refine ⟨b₂, Cr, hb₂, hCr, fun g hgL W hWφ hWt htr hrW hwW hpW hb hin V hV hfac => ?_⟩
  subst hWt hWφ
  have hin' := hin
  obtain ⟨hleg, -, -, hprec, hquad, hreg, hbτ, hcen, -⟩ := hin'
  have hV2 : V ∈ chart (2 * W.tests.τ) := fun e => (hV e).trans_le (by linarith)
  obtain ⟨hpred, hframe, hall⟩ := Hconv' g hgL W rfl rfl htr hrW hwW hpW hb hin V hV2
  have hleg10 : Legal10 g W.φ := ⟨hleg, hgL ▸ hL10, hφ⟩
  have hmaj : ∀ z, g.majorant ac V z ≤ KM * W.tests.τ := fun z => by
    refine (ConditionalInterpolation.majorant_le hac hτ.le hV2 z).trans (le_of_eq ?_)
    rw [hKM]
    ring
  have hτgW : W.tests.τ * (64 * (Cc * (KM + KM ^ 2) + 1)) ≤ 1 := by
    refine le_trans ?_ hτgm.le
    refine mul_le_mul_of_nonneg_right hτ4 ?_
    have : 0 ≤ Cc * (KM + KM ^ 2) := mul_nonneg hCc.le (by positivity)
    linarith
  have hcg := centres_guard W hcen hV hτ hτlt1.le hCc.le hKM0 hmaj hσ1 hτgW
  have htay : ∀ E : Frame d g.X, Stiff.IsFrame (W.pred V) E →
      (∀ z x, ‖W.q V E z x‖ = 1) ∧
      ∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = W.q V E z x) →
        q ∈ chart (W.tests.τ / 2) := by
    intro E hE
    have h := Htay' g hgL hleg W hφ htr hτ hτ2 hbτ hprec hquad p hreg V hV2 E hE
    exact ⟨h.1, fun z q hq => (h.2.1 z q hq).1⟩
  have hconv : ∀ E : Frame d g.X, Stiff.IsFrame (W.pred V) E →
      ∃ zstar : EuclidCoords g.X d,
        (∀ x, ‖euclidSite zstar x‖ ≤ CM * (g.majorant rate V x) ^ 3) ∧
        ∃ N₀ : ℕ, ∀ m ≥ N₀, EuclidPotential (W.WM V E m) (cstar / (g.L : ℝ) ^ 2) ∧
          ∀ (x : g.X) (u : ℝ), 0 ≤ u →
            euclidLaw W.b (W.WM V E m) {z | u < ‖euclidSite (z - zstar) x‖} ≤
              ENNReal.ofReal (CL * Real.exp (-cL * W.b * u ^ 2)) := by
    intro E hE
    obtain ⟨zstar, hmin, -, -, hNN⟩ := hall E hE
    refine ⟨zstar, Hmin' g hgL hleg W hφ htr hτ hτ3 hbτ hprec hquad p hreg V hV2 E hE zstar
      hmin, N₀, fun m hm => ?_⟩
    have h1 := hNN (some m) (by
      rintro j hj
      cases hj
      exact hm)
    dsimp only at h1
    rw [hgL]
    exact ⟨h1.1, h1.2.2.2.2.2⟩
  exact Hres g W hgL hleg10 htr c csp M' p Cc ac Ch ch vh (fun _ => M) Ader j hin
    (by rw [hgL]; exact hτL) hτE V hV hcg hpred hframe htay hconv hfac

end SigmaModel.TiltGrowthVariance
