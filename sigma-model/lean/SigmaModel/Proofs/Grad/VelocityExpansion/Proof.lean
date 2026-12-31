module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Setup
public import SigmaModel.Proofs.Grad.VelocityExpansion.LocalPair
public import SigmaModel.Statements.Grad.ResponseParts
import SigmaModel.Proofs.Grad.FrameRule.FrameRule
import SigmaModel.Proofs.Grad.CoordinateMoments.Proof
import SigmaModel.Proofs.Grad.ResponseNorm.Proof
import SigmaModel.Proofs.Grad.ResponseMean.Proof

/-!
# GradVelocityExpansion
P2:L3329–3337,L3357–3379. The regular-law square loses one fewer direction than
the square of the mean. The pair correction comes from the same tangent covariance.
-/

public section

open MeasureTheory

namespace SigmaModel

open Bg Grad Compact Stiff GradVelocityExpansion GradVelocityPositiveForms

noncomputable section

private theorem local_readout {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {w : g.Y → Amb (d+1)}
    {u : EuclidCoords g.X d → EuclidCoords g.X d} {α ρ H Ct Cr Cc Cn Cm J Jg : ℝ}
    (hH : 1 ≤ H) (hc : 0 ≤ Ct) (hr : 0 ≤ Cr)
    (hn : 0 ≤ Cn) (hm : 0 ≤ Cm)
    (hCt : Ct+Cr ≤ H) (hCt' : Ct*J^3+Cr ≤ H) (hCc : Cc ≤ H)
    (hCn : Cn*Jg ≤ H) (hCm : Cm*Jg ≤ H)
    (hb : 0 ≤ D.b) (hα : α ≤ ρ) (x : g.X)
    (hsmall : localScale D α V x ≤ 1)
    (hnoise : D.b ^ (-(1/2 : ℝ)) ≤ D.tests.τ^3)
    (hedge : edgeAverage α (ambientConfig V) (g.index x) ≤ J*D.tests.τ)
    (hgen : edgeAverage ρ (generator V w) (g.index x) ≤ Jg*gradU D α V w x)
    (hframe : FrameBounds D α H V w x)
    (hZ : MomentBound (law D V E) 16 (coord x)
      (Ct*edgeAverage ρ (ambientConfig V) (g.index x)^3+Cr*D.b ^ (-(1/2 : ℝ))))
    (hmeanZ : ‖∫ z, coord x z ∂law D V E‖ ≤ Cc*localScale D ρ V x^3)
    (hR : MomentBound (law D V E) 4 (fun z => coord x (u z))
      (Cn*localScale D ρ V x*edgeAverage ρ (generator V w) (g.index x)))
    (hmeanR : ‖∫ z, coord x (u z) ∂law D V E‖ ≤
      Cm*localScale D ρ V x^2*edgeAverage ρ (generator V w) (g.index x)) :
    ReadoutInput D V E w u α H x := by
  set l := localScale D α V x
  set U := gradU D α V w x
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨hl, hU⟩ := scale_and_velocity_nonneg (D := D) (V := V) (w := w) (α := α) hb x
  have hlρ : 0 ≤ localScale D ρ V x :=
    add_nonneg (Real.rpow_nonneg hb _) (GradCoordinateMoments.edgeAverage_nonneg ..)
  have hτρ := edgeAverage_antitone hα (ambientConfig V) (g.index x)
  have hρl := scale_antitone D hα V x
  have he := GradCoordinateMoments.edgeAverage_nonneg ρ (ambientConfig V) (g.index x)
  have hel : edgeAverage ρ (ambientConfig V) (g.index x) ≤ l :=
    hτρ.trans (le_add_of_nonneg_left (Real.rpow_nonneg hb _))
  have hgl : D.b ^ (-(1/2 : ℝ)) ≤ l :=
    le_add_of_nonneg_right (GradCoordinateMoments.edgeAverage_nonneg ..)
  have hgen0 := GradCoordinateMoments.edgeAverage_nonneg ρ (generator V w) (g.index x)
  refine ⟨hframe, hZ.mono ?_, hmeanZ.trans ?_, hR.mono ?_, hmeanR.trans ?_⟩
  · rw [mul_min_of_nonneg _ _ hH0]
    refine le_min ?_ ?_
    · have h₁ := (pow_le_pow_left₀ he hel 3).trans
        (by simpa only [pow_one] using pow_le_pow_of_le_one hl hsmall (show 1 ≤ 3 by decide))
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hc, mul_le_mul_of_nonneg_left hgl hr,
        mul_le_mul_of_nonneg_right hCt hl]
    · have h₁ := pow_le_pow_left₀ he (hτρ.trans hedge) 3
      have hτ : 0 ≤ D.tests.τ^3 := (Real.rpow_nonneg hb _).trans hnoise
      have h₂ := mul_le_mul_of_nonneg_right hCt' hτ
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hc, mul_le_mul_of_nonneg_left hnoise hr, h₂]
  · gcongr
  · calc
      _ ≤ Cn*l*(Jg*U) := by gcongr
      _ = (Cn*Jg)*(l*U) := by ring
      _ ≤ H*(l*U) := mul_le_mul_of_nonneg_right hCn (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ Cm*l^2*(Jg*U) := by gcongr
      _ = (Cm*Jg)*(l^2*U) := by ring
      _ ≤ H*(l^2*U) := mul_le_mul_of_nonneg_right hCm (by positivity)
      _ = _ := by ring

private theorem final_estimates {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {w : g.Y → Amb (d+1)}
    {u : EuclidCoords g.X d → EuclidCoords g.X d} {α α' δ ε K : ℝ}
    [IsProbabilityMeasure (law D V E)] (hh : LocalData D V E w u α δ K)
    (hα' : α' ≤ α) (hδε : 4*δ ≤ ε) :
    let C := siteErrorConstant d K+pairErrorConstant d K
    let μ := law D V E
    let v := liftVelocity D V E w u
    let Cmat := g.C D.φ D.incoming.K
    let pred := g.predict D.φ D.incoming.K V
    ∀ x, Integrable (fun z => ‖v z x‖^2) μ ∧
      |(∫ z, ‖v z x‖^2 ∂μ) -
        (‖dotT D V w x‖^2 - (d-1 : ℝ)*D.b⁻¹*Cmat x x*‖w (g.index x)‖^2)| ≤
        C*gradError D α' V w x ∧
      ∀ y, Integrable (fun z => area (v z x) (D.q V E z y-D.q V E z x)) μ ∧
        |(∫ z, area (v z x) (D.q V E z y-D.q V E z x) ∂μ) -
          (area (w (g.index x)) (pred y-pred x) +
            (d-1 : ℝ)*D.b⁻¹*‖w (g.index x)‖^2*
              (Cmat x x+Cmat y y-2*Cmat x y))| ≤
          C*Real.exp (ε*siteDist (g.index x) (g.index y))*gradError D α' V w x := by
  intro Cout μ v Cmat pred
  have hK := hh.constant_ge_one
  have hsp := siteErrorConstant_pos d hK
  have hpp := pairErrorConstant_pos d hK
  intro x
  obtain ⟨hi, hb₁⟩ := hh.one_site x
  have hmon := gradError_antitone D hh.strength hα' V w x
  refine ⟨hi, ?_, fun y => ?_⟩
  · dsimp only [Cmat]
    rw [show (d-1 : ℝ)*D.b⁻¹*g.C D.φ D.incoming.K x x*‖w (g.index x)‖^2 =
      (d-1 : ℝ)*coefficient D x x*‖w (g.index x)‖^2 by unfold coefficient; ring]
    refine hb₁.trans ?_
    exact mul_le_mul (by dsimp [Cout]; linarith) hmon
      (GradVelocityMassPair.error_nonneg hh.strength _) (by dsimp [Cout]; positivity)
  · obtain ⟨hi', hb₂⟩ := hh.pair x y
    refine ⟨hi', ?_⟩
    dsimp only [Cmat]
    have hr : fineRate δ x y ^ 4 ≤ Real.exp (ε*siteDist (g.index x) (g.index y)) := by
      change Real.exp (δ*siteDist (g.index x) (g.index y))^4 ≤ _
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hδε
        (Nat.cast_nonneg (siteDist (g.index x) (g.index y)))]
    have hcoef : (d-1 : ℝ)*‖w (g.index x)‖^2*
        (coefficient D x x+coefficient D y y-2*coefficient D x y) =
        (d-1 : ℝ)*D.b⁻¹*‖w (g.index x)‖^2*
          (g.C D.φ D.incoming.K x x+g.C D.φ D.incoming.K y y-2*g.C D.φ D.incoming.K x y) := by
      unfold coefficient
      ring
    rw [← hcoef]
    refine hb₂.trans ?_
    exact mul_le_mul (mul_le_mul (by dsimp [Cout]; linarith) hr
      (pow_nonneg (Real.exp_nonneg _) _) (by dsimp [Cout]; positivity)) hmon
      (GradVelocityMassPair.error_nonneg hh.strength _) (by dsimp [Cout]; positivity)


private theorem jets_law_of_localTaylor (hTaylor : GradLocalTaylor.Stmt) :
    GradTaylorJetsLaw.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₀, c, _, τ₀, hα₀, hc, _, hτ₀, h⟩ :=
    hTaylor d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  refine ⟨α₀, c, τ₀, hα₀, hc, hτ₀, fun α hα hα₀' r hr => ?_⟩
  obtain ⟨Cr, hCr, h⟩ := h α hα hα₀' r hr
  refine ⟨Cr, hCr, fun τ hτ hτ₀' => ?_⟩
  obtain ⟨b₀, hb₀, h⟩ := h τ hτ hτ₀'
  refine ⟨b₀, hb₀, fun g D hL htests htrunc hb V hV E hin j hj hj' I x hx v hv => ?_⟩
  exact ((h g D hL htests htrunc hb V hV E hin).2.2.2 j hj hj' I x hx v hv).2.2

/-- The velocity expansion from local Taylor control and the bound on the response source. -/
theorem GradVelocityExpansion.proof_of (hTaylor : GradLocalTaylor.Stmt)
    (hSource : GradSourceBound.Stmt) : GradVelocityExpansion.Stmt := by
  have hMoments := GradCoordinateMoments.proof_of hTaylor
  have hNorm := GradResponseNorm.proof_of hSource
  have hMean := GradResponseMean.proof_of hSource hNorm hMoments
    (jets_law_of_localTaylor hTaylor)
  intro d L hd hL trunc M M' p a B γ csp ε ha hB hγ hcsp hε
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨ρT, _, Ct, τT, hρT, _, hCt, hτT, hT⟩ :=
    hTaylor d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨ρC, τC, Cc, hρC, hτC, hCc, hC⟩ :=
    hMoments d L hd hL trunc M M' p a B γ csp δ ha hB hγ hcsp hδ
  obtain ⟨ρN, τN, hρN, hτN, hN⟩ :=
    hNorm d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨ρM, τM, Cm, hρM, hτM, hCm, hM⟩ :=
    hMean d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  let ρ := min (min ρT ρC) (min ρN ρM)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρT' : ρ ≤ ρT := (min_le_left _ _).trans (min_le_left _ _)
  have hρC' : ρ ≤ ρC := (min_le_left _ _).trans (min_le_right _ _)
  have hρN' : ρ ≤ ρN := (min_le_right _ _).trans (min_le_left _ _)
  have hρM' : ρ ≤ ρM := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cr, hCr, hT⟩ := hT ρ hρ hρT' 16 (by norm_num)
  obtain ⟨Cn, hCn, hN⟩ := hN ρ hρ hρN' 4 (by norm_num)
  let α := min (ρ/8) (min (a/16) (δ/4))
  have hα : 0 < α := by dsimp [α]; positivity
  have hαρ : 8*α ≤ ρ := by dsimp [α]; linarith [min_le_left (ρ/8) (min (a/16) (δ/4))]
  have hαa : 8*α ≤ a/2 := by
    have h : α ≤ a/16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hαδ : 4*α ≤ δ := by
    have h : α ≤ δ/4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨S, hS, hsum⟩ := CompactLocalCentres.exp_siteDist_sum (a := a/2) (by positivity)
  obtain ⟨Sρ, hSρ, hsumρ⟩ := CompactLocalCentres.exp_siteDist_sum (a := ρ/2) (by positivity)
  obtain ⟨S₁, hS₁, hsum₁⟩ := CompactLocalCentres.exp_siteDist_sum (a := 1) one_pos
  obtain ⟨J, hJ, hedge⟩ := GradCoordinateMoments.exists_edgeAverage_le hα
  obtain ⟨Kcut, hKcut, hcut⟩ := chart_derivative_bounds (d := d) trunc
  obtain ⟨_, _, hfr⟩ := GradFrameRule.proof a B ha hB
  let Jg := 20*Real.exp (4*α)*Real.sqrt (Real.exp 1*S₁)*Sρ
  let Kp := 100*(1+B*S)^2
  let Kv := 2*(γ/(L : ℝ)^2)⁻¹
  let H := 1+Ct+Cr+(Ct*J^3+Cr)+Cc+Cn*Jg+Cm*Jg+Kp+Kcut+Kv
  let K := setupConstant d H
  have hJg : 0 ≤ Jg := by dsimp [Jg]; positivity
  have hKp : 0 ≤ Kp := by dsimp [Kp]; positivity
  have hKv : 0 ≤ Kv := by dsimp [Kv]; positivity
  have hpT := mul_nonneg hCt.le (pow_nonneg hJ.le 3)
  have hpN := mul_nonneg hCn.le hJg
  have hpM := mul_nonneg hCm.le hJg
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith
  have hK : 1 ≤ K := hH.trans (setupConstant_ge d hH)
  have hsp := siteErrorConstant_pos d hK
  have hpp := pairErrorConstant_pos d hK
  let τ₀ := min (min (min τT τC) (min τN τM)) (min α (1/(2*(J+1))))
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  let Cout := siteErrorConstant d K+pairErrorConstant d K
  refine ⟨α, τ₀, Cout, hα, hτ₀, by dsimp [Cout]; positivity, ?_⟩
  intro α' _ hα' _ τ hτ hτ' _
  have hcap : τ ≤ 1/(2*(J+1)) := hτ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτα : τ ≤ α := hτ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτs : (J+1)*τ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(J+1))).mp hcap
    nlinarith only [h]
  have hτ1 : τ ≤ 1 := by nlinarith only [hτs, mul_nonneg hJ.le hτ.le]
  have hτ'₀ : τ ≤ min (min τT τC) (min τN τM) := hτ'.trans (min_le_left _ _)
  simp only [le_min_iff] at hτ'₀
  obtain ⟨bT, hbT, hT⟩ := hT τ hτ hτ'₀.1.1
  obtain ⟨bC, -, hC⟩ := hC ρ hρ hρC' τ hτ hτ'₀.1.2
  obtain ⟨bN, -, hN⟩ := hN τ hτ hτ'₀.2.1
  obtain ⟨bM, -, hM⟩ := hM ρ hρ hρM' τ hτ hτ'₀.2.2
  refine ⟨max (max bT bC) (max (max bN bM) ((τ^3)⁻¹^2)), by
    exact hbT.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro g D hgL ht hχ hb V hV E hin w hw u hu hru
  simp only [max_le_iff] at hb
  have hb1 := hbT.trans hb.1.1
  have hb0 : 0 ≤ D.b := by linarith
  have hgn := noise_le_cube hτ hb1 hb.2.2
  obtain ⟨hprob, -, hZ, -⟩ := hT g D hgL ht hχ hb.1.1 V hV E hin
  let _ : IsProbabilityMeasure (law D V E) := hprob
  obtain ⟨hZm, hcov⟩ := hC g D hgL ht hχ hb.1.2 V hV E hin
  have hR := hN g D hgL ht hχ hb.2.1.1 V hV E hin w hw u hu hru
  have hRm := hM g D hgL ht hχ hb.2.1.2 V hV E hin w hw u hu hru
  obtain ⟨hg, -, -, -, hprec, -, -, -, -, -, hE, hpred, -, -⟩ := hin
  have hPb := hprec.2.2.2.2.2
  have hProw := hprec.2.2.2.2.1
  obtain ⟨-, hf⟩ := hfr (a/2) (by positivity) (by linarith) g d D hg hPb V hpred E hE w hw
  have hl (x : g.X) := (scale_and_velocity_nonneg (D := D) (V := V) (w := w) (α := α) hb0 x).1
  have hU (x : g.X) := (scale_and_velocity_nonneg (D := D) (V := V) (w := w) (α := α) hb0 x).2
  have he (x : g.X) := hedge g.coarse (d+1) τ hτ.le V hV (g.index x)
  have hsmall (x : g.X) : localScale D α V x ≤ 1 := by
    have hh := pow_le_pow_of_le_one hτ.le hτ1 (show 1 ≤ 3 by decide)
    rw [pow_one] at hh
    unfold localScale
    linarith only [hgn, he x, hh, hτs]
  have hBv (x : g.X) : FrameBounds D α Kp V w x :=
    frame_bounds D hB.le (by linarith) hα.le hαa hτ.le hτ1 hτα hb0
      (hsum g.coarse) hPb hProw V hV w hw x (hsmall x) (hpred x) (hE x).1
  have hgen (x : g.X) : edgeAverage ρ (generator V w) (g.index x) ≤ Jg*gradU D α V w x := by
    refine generator_average_le hτ.le hτ1 hα.le hτα hV hw hαρ (hsumρ g.coarse)
      (hsum₁ g.coarse) (g.index x) (l := localScale D α V x) ?_ (hsmall x)
    exact le_add_of_nonneg_left (Real.rpow_nonneg hb0 _)
  have hcMat : ∀ x y, |g.C D.φ D.incoming.K x y| ≤ Kv := by
    have hh := covariance_bound (D := D) ha hB.le hγ (by omega) hprec
    simpa only [hgL, Kv] using hh
  have hd₀ : SetupData D V E w α δ H := by
    refine ⟨hb0, hα.le, hαδ, hH, ht.symm ▸ hτ, ht.symm ▸ hτ1,
      ht.symm ▸ hτα, ht.symm ▸ hV, hsmall, hE, hw, fun x => (hf x).2.1, ?_, ?_⟩
    · intro x y
      have hKvH : Kv ≤ H := by dsimp [H]; linarith
      exact (bound_scaled_coefficient (α := α) hb0 hKv hcMat V x y).trans
        (mul_le_mul_of_nonneg_right hKvH (sq_nonneg _))
    · intro x y s t hs hst
      have hh := hcov x y s t hs hst
      refine hh.trans ?_
      have hCH : Cc ≤ H := by dsimp [H]; linarith
      have hsc := scale_antitone D (show α ≤ ρ by linarith) V x
      have hsc0 : 0 ≤ localScale D ρ V x :=
        add_nonneg (Real.rpow_nonneg hb0 _) (GradCoordinateMoments.edgeAverage_nonneg ..)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCH (Real.exp_nonneg _))
        (pow_le_pow_left₀ hsc0 hsc 4) (pow_nonneg hsc0 _) (by positivity)
  have hI (x : g.X) : ReadoutInput D V E w u α H x := by
    have Hpos := mul_nonneg hCt.le (pow_nonneg hJ.le 3)
    have Hpos' := mul_nonneg hCn.le hJg
    have Hpos'' := mul_nonneg hCm.le hJg
    have hHH : Kp ≤ H := by dsimp [H]; linarith
    exact local_readout (J := J) (Jg := Jg) hH hCt.le hCr.le hCn.le hCm.le
      (by dsimp [H]; linarith) (by dsimp [H]; linarith) (by dsimp [H]; linarith)
      (by dsimp [H]; linarith) (by dsimp [H]; linarith) hb0 (by linarith) x
      (hsmall x) (by rwa [ht]) (by rw [ht]; exact he x) (hgen x)
      ((hBv x).mono hHH (hl x) (hU x)) ⟨(hZ x).1, (hZ x).2⟩ (hZm x).2
      ⟨(hR x).1, (hR x).2⟩ (hRm x)
  have hh := localData_of_readouts hd₀ hI Kcut hKcut.le
    (by dsimp [H]; linarith)
    (by rw [ht, hχ]; exact hcut τ hτ hτ1)
  exact final_estimates hh hα' (by dsimp [δ]; linarith)

end
end SigmaModel
