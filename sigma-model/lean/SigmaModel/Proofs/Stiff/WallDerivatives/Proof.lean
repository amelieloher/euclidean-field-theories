module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Stiff.WallDerivatives.Second
public import SigmaModel.Proofs.Stiff.WallDerivatives.Grad
public import SigmaModel.Proofs.Stiff.Convexity.Spin
public import SigmaModel.Proofs.Stiff.Taylor.Proof
public import SigmaModel.Proofs.Compact.Covariance.Prediction

/-!
# ConditionalWallDerivatives, P2:L2552–2562

The penalty moment at one field is polynomial in the strength, and all mixed jets of orders one
to eight of the site and history terms are exponentially small in it, with decay in the diameter
of the labels of the directions.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred SigmaModel.ConditionalTaylor
  SigmaModel.ConditionalConvexity SigmaModel.ConditionalWallDerivatives

/-- The penalty moment and the mixed wall derivatives, P2:L2552–2562. -/
theorem ConditionalWallDerivatives.proof : ConditionalWallDerivatives.Stmt := by
  intro d hd trunc radial c B a csp vh hc hB ha hcsp hvh
  obtain ⟨rate₀, hrate₀, hT⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  obtain ⟨L₀, hL₀, hT⟩ := hT csp hcsp
  obtain ⟨S0, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  let K : Consts :=
    { B := B
      a := a
      S := max 1 S0
      r := 0
      χ := trunc
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := le_rfl
      r_le := by positivity
      r_le' := by norm_num
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  refine ⟨max L₀ ⌈48 * B * max 1 S0⌉₊, hL₀.trans (le_max_left _ _),
    fun L hL h8 M M' p Cc ac hM' _ hCc hac => ?_⟩
  set M₀ : ℝ := 1 + ∑ m ∈ Finset.range 9, |M m| with hM₀
  have hM₀0 : 0 < M₀ := by
    have : 0 ≤ ∑ m ∈ Finset.range 9, |M m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨CT, τT, hCT, hτT, _, hT⟩ := hT L ((le_max_left _ _).trans hL) h8 M₀ M' hM₀0 hM'
  obtain ⟨_, τp, _, hτp, hpred⟩ :=
    CompactPredictionTransfer.proof (d+1) (by omega) a B ha hB
  set E₀ : ℝ := 8 * CompactMargins.expMass ac with hE₀
  have hE₀0 : 0 ≤ E₀ := by
    have := CompactMargins.expMass_pos hac
    positivity
  set F := Cc * (E₀ + E₀^2) with hF
  have hF0 : 0 ≤ F := by positivity
  set BS : ℝ := B * max 1 S0 with hBS
  have hBS0 : 0 ≤ BS := mul_nonneg hB.le (zero_le_one.trans (le_max_left _ _))
  set Z : ℝ := 16 + 128 * BS + 128 * BS ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  set τ₀ := min τT (min (τp/2) (min Z⁻¹ (min (1/(16*(F+1))) (1/2)))) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min hτT (lt_min (by linarith) (lt_min (inv_pos.mpr hZ0)
    (lt_min (by positivity) (by norm_num))))
  have h1T : τ₀ ≤ τT := min_le_left _ _
  have h1p : τ₀ ≤ τp/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h1Z : τ₀ ≤ Z⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1F : τ₀ ≤ 1/(16*(F+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h12 : τ₀ ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨τ₀, 1/200, hτ₀0, h12.trans_lt (by norm_num), by norm_num, by norm_num,
    fun tests hValid hRad penCut wallCut j Ader Ch ch hCh hch γ range rate Ctail ctail _ _ _ _
      hct p₁ hp₁ => ?_⟩
  obtain ⟨hτ, hτle, hσ, hσle, _, hkδ⟩ := hRad
  have hτ12 : tests.τ ≤ 1/2 := hτle.trans h12
  have hτ1 : tests.τ < 1 := hτ12.trans_lt (by norm_num)
  have hRadii : Radii tests := ⟨hValid, hτ12, by linarith, hkδ⟩
  -- the exponent
  set P : ℕ := ⌈(p₁ : ℝ)⌉₊ with hP
  have hpP : (p₁ : ℝ) ≤ P := Nat.le_ceil _
  have hP2 : (2 : ℝ) ≤ P := le_trans (by exact_mod_cast hp₁) hpP
  have hPn : 2 ≤ P := by exact_mod_cast hP2
  have hPne : P ≠ 0 := by omega
  have hp1P : (p₁ : ℝ≥0∞) ≤ (P : ℝ≥0∞) := by
    have h : p₁ ≤ (P : ℝ≥0) := by exact_mod_cast hpP
    exact_mod_cast h
  -- the constants of the force
  obtain ⟨K₁, K₂, hK₁, hK₂, hKs⟩ := siteSpin_bounds (d := d) trunc hτ hτ1
  obtain ⟨MK, hMK1, hMK⟩ := CompactLocalCentres.exp_siteDist_sum hcsp
  set K₀ := CT * tests.τ^3 + Ch * K₁ with hK₀
  have hK₀0 : 0 ≤ K₀ :=
    add_nonneg (mul_nonneg hCT.le (pow_nonneg hτ.le _)) (mul_nonneg hCh.le hK₁)
  set Srow := B * Real.exp 6 * MK + 1 with hSrow
  have hSrow0 : 0 ≤ Srow := by
    have : 0 ≤ MK := zero_le_one.trans hMK1
    positivity
  obtain ⟨C₁, hC₁, hfirst⟩ := first_moment radial d (27*P) hValid wallCut penCut Ctail hct
    hK₀0 hSrow0
  obtain ⟨C₂, c₁, hC₂, hc₁, hsecond⟩ := jet_moment K d radial hRadii penCut wallCut j Ader
    hCh hch hvh Ctail hct L P hPne hC₁
  refine ⟨C₁ + C₂ + 1, c₁, by linarith, hc₁, ?_⟩
  intro g hgL D hDt hDtr hDr hDpc hDwc hInput V hV E hE N W hW _ zstar _ hclose htail
  obtain ⟨hg, hbump, _, hPrec, hQuad, hReg, hτb, ⟨Sstar, hcc⟩, hHist⟩ := hInput
  subst hDt hDr hDwc
  obtain rfl := eq_of_heq hDpc
  have hb : 1 ≤ D.b := by
    refine le_trans ?_ hτb
    exact (one_le_inv₀ (pow_pos hτ 2)).mpr (pow_le_one₀ hτ.le hτ1.le)
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos hb
  -- the domain of the field
  have hpredx : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖ := fun x =>
    (hpred g D.φ D.incoming.K hg hPrec.2.2.2.2.1 hPrec.2.2.2.2.2 (2 * D.tests.τ)
      (by linarith) (by linarith) V (fun e => (hV e).le) x 0).2.1
  have hne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro x h0
    have h1 := hpredx x
    rw [h0, norm_zero] at h1
    linarith
  have hReg₀ : StepRegular D.tests.τ csp D.b (fun _ => M₀) M' p D.incoming.U D.incoming.K := by
    refine ⟨hReg.1, hReg.2.1, hReg.2.2.1, fun m hm hm8 I v hv q hq => ?_⟩
    have hMm : M (max 4 m) ≤ M₀ := by
      have h1 : |M (max 4 m)| ≤ ∑ k ∈ Finset.range 9, |M k| :=
        Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      linarith [le_abs_self (M (max 4 m))]
    have h := hReg.2.2.2 m hm hm8 I v hv q hq
    have := hτ
    exact ⟨h.1.trans (by gcongr), fun q' hq' i l hl => (h.2 q' hq' i l hl).trans (by gcongr)⟩
  obtain ⟨_, t2, t3⟩ := hT g hgL hg D hbump hDtr hτ (hτle.trans h1T) hτb hPrec hQuad p hReg₀
    V hV E hE
  have t1 : ∀ z x, ‖D.q V E z x‖ = 1 :=
    (hT g hgL hg D hbump hDtr hτ (hτle.trans h1T) hτb hPrec hQuad p hReg₀ V hV E hE).1
  have hchart : ∀ z, ∃ q : Config g.X (d+1), (∀ x, (q x : Amb (d+1)) = D.q V E z x) ∧
      q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0 := by
    intro z
    let q : Config g.X (d+1) := fun x =>
      ⟨D.q V E z x, mem_sphere_zero_iff_norm.mpr (t1 z x)⟩
    have h1 := t2 z q (fun _ => rfl)
    refine ⟨q, fun _ => rfl, fun e => (h1.1 e).trans (by linarith), fun Y h0 => ?_⟩
    have h2 := h1.2 Y
    rw [h0, norm_zero] at h2
    linarith
  have hsmall : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1 := by
    change D.tests.τ * Z ≤ 1
    have h := mul_le_mul_of_nonneg_right (hτle.trans h1Z) hZ0.le
    rwa [inv_mul_cancel₀ hZ0.ne'] at h
  have hgL' : L = g.L := hgL.symm
  let G : Geo K d :=
    { g := g
      D := D
      V := V
      E := E
      legal := hg
      L10 := by
        rw [← hgL']
        exact hL₀.trans ((le_max_left _ _).trans hL)
      grad := by
        change 48 * B * max 1 S0 ≤ g.L
        rw [← hgL']
        refine (Nat.le_ceil _).trans ?_
        exact_mod_cast le_trans (le_max_right _ _) hL
      bump := hbump
      trunc := hDtr
      τ_pos := hτ
      τ_small := hsmall
      sum_one := hPrec.2.2.2.2.1
      pred := hPrec.2.2.2.2.2
      chartV := hV
      frame := hE }
  -- the centres
  have hcentre : ∀ x, ‖D.centreCoord V E x‖ ≤ 1/16 := by
    intro x
    refine (centreCoord_le D V E hE x).trans ?_
    have hV4 : V ∈ chart (4 * D.tests.τ) := fun e => (hV e).trans (by linarith)
    have h := (hcc.2.2.2.2 V hV4 x).2.2
    refine h.trans ?_
    set mj := g.majorant ac V x with hmj
    have hm0 : 0 ≤ mj :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hm : mj ≤ E₀ * D.tests.τ := by
      refine (majorant_le hac (by linarith) V hV x).trans_eq ?_
      rw [hE₀]
      ring
    have h1 : D.tests.τ^2 * mj + mj^2 ≤ (E₀ + E₀^2) * D.tests.τ := by
      have a1 : D.tests.τ^2 * mj ≤ E₀ * D.tests.τ := by
        refine (mul_le_of_le_one_left hm0 (pow_le_one₀ hτ.le hτ1.le)).trans hm
      have a2 : mj^2 ≤ E₀^2 * D.tests.τ := by
        refine (pow_le_pow_left₀ hm0 hm 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [sq]
        exact mul_le_of_le_one_left hτ.le hτ1.le
      linear_combination a1 + a2
    refine (mul_le_mul_of_nonneg_left h1 hCc.le).trans ?_
    rw [← mul_assoc, ← hF]
    have h2 := hτle.trans h1F
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  -- the reference field
  have hroot : Real.sqrt (D.tests.kpen * D.tests.δ) ≤ 1 := by linarith
  have hclose1 : ∀ x, ‖euclidSite zstar x - D.centreCoord V E x‖ ≤ 1 := fun x =>
    (hclose x).trans (by linarith)
  have hzs : ∀ x, ‖euclidSite zstar x‖ ≤ 1 := by
    intro x
    have h := norm_le_norm_sub_add (euclidSite zstar x) (D.centreCoord V E x)
    have := hclose x
    have := hcentre x
    linarith
  have hprob : IsProbabilityMeasure (euclidLaw D.b W) :=
    (EuclidNormalize.proof (ι := g.X) d γ D.b W hb0 hW).2.2.1
  -- the setup of the force bound
  choose e he using fun x => (hE x).2.1
  have hEe : E = fun x => ⇑(e x) := funext he
  let S : Setup g d :=
    { D := D
      V := V
      e := e
      predict_ne := hne
      perp := fun x u => by
        rw [← congrFun (he x) u]
        exact (hE x).2.2 u
      tau_pos := hτ
      tau_lt := hτ1
      smoothU := hReg.1
      domain := fun z => by
        rw [← hEe]
        exact hchart z }
  have hSE : S.E = E := hEe.symm
  have hjets : S.JetBounds CT rate₀ := by
    intro z m hm1 hm4 I v hI hv
    rw [hSE]
    exact t3 z m hm1 hm4 I v hI hv
  have hKS : ∀ x z v w, ‖fderiv ℝ (S.spinSite x) z v‖ ≤ K₁ * ‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ (S.spinSite x)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖ := by
    intro x z v w
    have h := hKs (D.pred V x) (e x).toContinuousLinearMap (S.norm_pred x).le
      (fun w => ((e x).norm_map w).le) z v w
    rw [← hDtr] at h
    exact h
  have hgrad : ∀ x z, ‖euclidSite (euclidGrad (fun z => W z - D.b⁻¹ *
      wallSite D.radial D.tests D.wallCut N (fun y => D.centreCoord V E y) x z -
      penExtension D.tests D.penCut
        (radialChord D.radial (euclidSite z x) (D.centreCoord V E x))) z) x‖ ≤
      K₀ + ∑ y, |g.A D.φ D.incoming.K x y| * ‖euclidSite z y‖ := by
    intro x z
    have h := site_grad S hValid hPrec.1 (CT := CT) (rate := rate₀) (Ch := Ch) (ch := ch)
      (vh := vh) (K₁ := K₁) (K₂ := K₂) hCT.le hrate₀.le hjets hCh.le hch.le hvh.le hHist hV hb
      hK₁ hK₂ hKS N x z
    rw [hSE] at h
    exact h
  -- the row sums of the precision matrix
  have hrow : ∀ x : g.X, ∑ y, |g.A D.φ D.incoming.K x y| ≤ Srow := by
    intro x
    let Q : Pt K d :=
      { G with z := 0, m := 0, I := Fin.elim0, v := Fin.elim0, unit := fun i => i.elim0 }
    have h := Q.row_bound hcsp hB.le (by
      change (8 : ℝ) ≤ g.L * csp
      rw [← hgL']
      exact h8) hQuad.2.2.2 (hMK g.fine) x
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) h
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (by norm_num) (Q.dist_nonneg' _ _)))
  have hfirst' := hfirst g.X D.b γ N W (fun y => D.centreCoord V E y) zstar
    (fun x y => |g.A D.φ D.incoming.K x y|) hb hW hcentre hzs hclose1 htail
    (fun _ _ => abs_nonneg _) hrow hgrad
  have hC1le : C₁ * (1 + D.b) ≤ (C₁ + C₂ + 1) * (1 + D.b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hpen27 : ∀ x, eLpNorm (fun z => 1 + wallSite D.radial D.tests D.wallCut N
      (fun y => D.centreCoord V E y) x z) ((27*P : ℕ) : ℝ≥0∞) (euclidLaw D.b W) ≤
      ENNReal.ofReal (C₁ * (1 + D.b)) := fun x =>
    (eLpNorm_le_eLpNorm_of_exponent_le
      (by exact_mod_cast Nat.le_succ (27*P))).trans (hfirst' x).2
  refine ⟨fun x => ?_, fun m hm hm8 I v hv => ?_⟩
  · have h1 : (p₁ : ℝ≥0∞) ≤ ((27*P+1 : ℕ) : ℝ≥0∞) :=
      hp1P.trans (by exact_mod_cast (by omega : P ≤ 27*P+1))
    have h2 := (eLpNorm_le_eLpNorm_of_exponent_le h1).trans (hfirst' x).2
    refine le_trans ?_ hC1le
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁ (by linarith)) h2
  · intro f
    have h := hsecond G hgL ac hac rfl rfl HEq.rfl rfl hcc.2.1 (hcc.2.2.2.1 8) hHist hb hcentre
      (fun z => by
        obtain ⟨q, hq, hqc, _⟩ := hchart z
        exact ⟨q, hq, hqc⟩) zstar hzs hclose (euclidLaw D.b W) htail N hpen27 m hm hm8 I v hv
    obtain ⟨hfm, hfn⟩ := h
    have hfn' : eLpNorm f (p₁ : ℝ≥0∞) (euclidLaw D.b W) ≤ ENNReal.ofReal
        (C₂ * Real.exp (-c₁ * D.b - min vh (a/8) * diameter (blockLabel g ∘ I))) :=
      (eLpNorm_le_eLpNorm_of_exponent_le hp1P).trans hfn
    refine ⟨lt_of_le_of_lt hfn' ENNReal.ofReal_lt_top, ?_⟩
    refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₂ (Real.exp_nonneg _)) hfn').trans ?_
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith)
    set Δ : ℝ := ((diameter (blockLabel g ∘ I) : ℕ) : ℝ) with hΔ
    have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
    have hrate' : min rate (min a vh) / 16 ≤ min vh (a/8) := by
      have h1 : min rate (min a vh) ≤ a := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : min rate (min a vh) ≤ vh := (min_le_right _ _).trans (min_le_right _ _)
      exact le_min (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hrate' hΔ0
    have h4 : min rate (min a vh) * Δ / 16 = min rate (min a vh) / 16 * Δ := by ring
    rw [h4]
    linarith

end SigmaModel
