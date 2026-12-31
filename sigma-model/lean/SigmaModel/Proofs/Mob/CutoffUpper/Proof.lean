module

public import SigmaModel.Proofs.Mob.CutoffUpper.Combine
public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import SigmaModel.Proofs.Mob.ConditionalLower.Scales
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! MobCutoffUpper, t.mob/ii, L5666–L5669. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open MobCutoffUpperProof

noncomputable section

private theorem margin_weaken {L N J R : ℕ} {B P : ℝ}
    (hB : 1 < B) (hP : 1 ≤ P) (h : MobRectWindow L N J R R B P) :
    MobRectWindow L N J R R B 1 := by
  obtain ⟨hj,hr,hw,hs,hs',j,hjj,hjn,ht,ht',hm⟩ := h
  exact ⟨hj,hr,hw,hs,hs',j,hjj,hjn,ht,ht',
    (Real.rpow_le_rpow_of_exponent_le hB.le hP).trans hm⟩

private theorem value_scale {B C r s : ℝ} (hB : 1 < B) (hC : 0 ≤ C)
    (h : s/r ≤ C/mobEpsilon B) :
    s/(r*B^(3/2:ℝ)) ≤ C*mobEpsilon B := by
  have hB0 : 0 < B := by linarith
  calc
    _ = (s/r)/B^(3/2:ℝ) := by ring
    _ ≤ (C/mobEpsilon B)/B^(3/2:ℝ) := div_le_div_of_nonneg_right h (by positivity)
    _ = C*B^(-7/6:ℝ) := by
      rw [mobEpsilon, div_div, ← Real.rpow_add hB0, div_eq_mul_inv, ← Real.rpow_neg hB0.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hB.le (by norm_num)) hC

private theorem smoothing_threshold {B c : ℝ} (hc : 0 < c) (hB : (6*c+1)^3 ≤ B) :
    1 < B ∧ 3*c*mobEpsilon B < 1/2 := by
  have hc1 : 1 < 6*c+1 := by linarith
  have hB1 : 1 < B := by nlinarith [pow_lt_pow_left₀ hc1 (by norm_num) (by norm_num : 3 ≠ 0)]
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (6*c+1)^3) hB
    (by norm_num : 0 ≤ (1/3:ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 6*c+1)] at h
  norm_num at h
  refine ⟨hB1, ?_⟩
  rw [mobEpsilon, Real.rpow_neg (by linarith : 0 ≤ B), ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < B) _)).mpr
  linarith

private theorem fixed_cutoff {n R L J k : ℕ} [NeZero R] [NeZero L] (hn : 3 ≤ n)
    {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r)
    (B : ℕ → ℝ) (hB : 1 < B J) (hsR : L^J ≤ R)
    (ρ : ℝ → ℝ) (c₀ scalar : ℝ) (a mom : Site R R) (ζ : ℝ → ℝ)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (Cp Cv Cg Cw : ℝ) (hCp : 0 ≤ Cp) (hCv : 0 ≤ Cv) (hCg : 0 ≤ Cg) (hCw : 0 ≤ Cw)
    (hsc : (L : ℝ)^J/r ≤ Cw/mobEpsilon (B J)) :
    let s := L^J
    let Q := square a s
    let u := r^2*torusSymbol mom
    let g := fun x => (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile mom s x
    let b := fun x => (((1+u)⁻¹*r^2 : ℝ) : ℂ) * mobWaveLaplacian g x
    let c := g-b
    Function.support c ⊆ Q →
    |(∑ x, ‖c x‖^2)-(1+u)⁻¹^2| ≤ Cp*mobEpsilon (B J) →
    |(β/r^2)/mobilityScale n β (B J)*(∫ q : Config (Site R R) n,
      ‖∑ x, b x*(firstCoord (q x : Amb n) : ℂ)‖^2 ∂torusLaw β R R n) -
      (((n : ℝ)-1)/n)*(1+u)⁻¹^2*u| ≤ Cp*mobEpsilon (B J) →
    MobExteriorBound (n := n) β Q 2 (Cv*((L : ℝ)^J/(r*(B J)^(3/2:ℝ))))
      (MobTrialEstimate.value.At (L := L) ρ c₀ β r scalar B J k a c c) →
    MobExteriorBound (n := n) β Q 2 (Cg*mobEpsilon (B J))
      (MobTrialEstimate.gradient.At (L := L) ρ c₀ β r scalar B J k a c c) →
    responseMin (torusLaw β R R n) (fun q => ∑ x, g x*(firstCoord (q x : Amb n) : ℂ))
      (β/r^2)/mobilityScale n β (B J) ≤
      (((n : ℝ)-1)/n)/(1+u)+(1+3*Cp+Cg+2*(Cv*Cw)^2)*mobEpsilon (B J) := by
  intro s Q u g b c hc hprof hvar hv hg
  let θ := mobilityScale n β (B J)
  let z := β/r^2
  let e := mobEpsilon (B J)
  have hθ : 0 < θ := by unfold θ mobilityScale; positivity
  have hz : 0 < z := by unfold z; positivity
  have he : 0 < e := Real.rpow_pos_of_pos (by linarith) _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB.le (by norm_num)
  have hu : 0 ≤ u := by unfold u torusSymbol; positivity
  let F := mobTrialDirection (n := n) (L := L) ρ c₀ B k (L^(J-k)) scalar a Q c
  have hF := direction_smooth hy (L^(J-k)) scalar a Q c
  have hv' : MobExteriorBound (n := n) β Q 2 ((Cv*Cw)*e)
      (MobTrialEstimate.value.At (L := L) ρ c₀ β r scalar B J k a c c) := by
    obtain ⟨E, hm, hext, hnorm, hE⟩ := hv
    refine ⟨E, hm, hext, hnorm.trans (ENNReal.ofReal_le_ofReal ?_), hE⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (value_scale hB hCw hsc) hCv
  have hh := cutoff_trial hn β z θ e Cp (Cv*Cw) Cg hz hθ he he1 hCp
    (mul_nonneg hCv hCw) hCg a s (pow_pos (NeZero.pos L) _) hsR b c hc u hu F hF
    hprof hvar hv' hg
  have hgc (x : Site R R) : b x + c x = g x := by
    simp only [c, Pi.sub_apply]
    ring
  simpa only [hgc] using hh

theorem MobCutoffUpper.proof_of (hprofile : MobUpperProfile.Stmt)
    (hvalue : MobTrialValue.Stmt) (hgradient : MobTrialGradient.Stmt)
    (hradial : MobTrialRadial.Stmt) : MobCutoffUpper.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lp,hLp,hp⟩ := hprofile n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lv,hLv,hv⟩ := hvalue n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg,hLg,hg⟩ := hgradient n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lr,hLr,hr⟩ := hradial n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Lp (max Lv (max Lg Lr)), hLp.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  have hL' : 2 ≤ L := by omega
  obtain ⟨Hp,hHp,hp⟩ := hp L (by omega) hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hv,hHv,hv⟩ := hv L (by omega) hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hg,hHg,hg⟩ := hg L (by omega) hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hr,hHr,hr⟩ := hr L (by omega) hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max Hp (max Hv (max Hg Hr)), hHp.trans (le_max_left _ _), ?_⟩
  intro H hH m hm ζ hζ
  simp only [max_le_iff] at hH
  obtain ⟨hHp',hHv',hHg',hHr'⟩ := hH
  obtain ⟨Cp,Pp,hCp,hPp,hp⟩ := hp H hHp' m hm ζ hζ
  obtain ⟨gap,hgap,coef,hcoef⟩ := hr H hHr'
  obtain ⟨ρ,hρ⟩ := MobNormalizer.proof.1
  obtain ⟨cv,hcv,hv⟩ := hv H hHv' m hm ρ hρ
  obtain ⟨cg',hcg',hg⟩ := hg H hHg' m hm ρ hρ
  let c₀ := max cv cg'
  let D₂ := 2*gap*Real.log L+1
  have hc₀ : 0 < c₀ := hcv.trans_le (le_max_left _ _)
  have hD₂ : 2*gap*Real.log L < D₂ := by dsimp [D₂]; linarith
  obtain ⟨Cv,Pv,hCv,hPv,hv⟩ := hv c₀ (le_max_left _ _) gap hgap coef hcoef D₂ hD₂
    (Cp+1) 2 (by linarith) le_rfl
  obtain ⟨Cg,Pg,hCg,hPg,hg⟩ := hg c₀ (le_max_right _ _) gap hgap coef hcoef D₂ hD₂
    (Cp+1) 2 (by linarith) le_rfl
  have hH2 : 2 ≤ H := hHp.trans hHp'
  obtain ⟨Cw,Bw,hCw,hBw,hw⟩ := MobLower.wave_scales MobWaveScales.proof hn hL' hH2 hm
    hgap hD₂ 1 zero_lt_one
  refine ⟨1+3*Cp+Cg+2*(Cv*Cw)^2, max 1 (max Pp (max Pv Pg)), by positivity,
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  simp only [max_le_iff] at hPper
  obtain ⟨hP1,hPp',hPv',hPg'⟩ := hPper
  obtain ⟨Bp,hBp,hp⟩ := hp Pper hPp'
  obtain ⟨Bv,hBv,hv⟩ := hv Pper hPv'
  obtain ⟨Bg,hBg,hg⟩ := hg Pper hPg'
  let Bmin := max Bp (max Bv (max Bg (max Bw ((6*c₀+1)^3))))
  refine ⟨Bmin, hBp.trans_le (le_max_left _ _), ?_⟩
  intro β b B Y setup hsetup R _ hR r Br hBr J hBJ hwin a mom
  simp only [Bmin,max_le_iff] at hBJ
  obtain ⟨hBpp,hBvv,hBgg,hBww,hBsm⟩ := hBJ
  have hB := hBp.trans_le hBpp
  have hrem : ∀ i ≤ gridTop n L H β, IsRemaining n β ((L:ℝ)^i) (B i) :=
    fun i hi => (hsetup.strength i hi).2.1
  let i := mobWaveMiddleLevel L r (B J)
  let k := mobWaveFineLevel L i (B J) D₂
  obtain ⟨hwindow,_,hSr⟩ := hw β r Br B R hsetup.beta_ge hR hBr hrem hBww
    (margin_weaken hB hP1 hwin)
  obtain ⟨hR',hBr',hBJ',hD',hJ',hi',hk',hki,hiJ,_⟩ := hwindow
  have hwindow' : MobTrialWindow n L m H β r D₂ Br Pper B R J i k :=
    ⟨hR',hBr',hBJ',hD',hJ',hi',hk',hki,hiJ,hwin⟩
  have hkJ : k ≤ J := hki.trans hiJ
  have hsm (l : ℕ) (hl : l ≤ k) : 1 < B l ∧ 3*c₀*mobEpsilon (B l) < 1/2 := by
    apply smoothing_threshold hc₀
    exact hBsm.trans (CostLabelOne.remaining_le hn (hrem l (hl.trans (hkJ.trans hwin.1)))
      (hrem J hwin.1) (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega))
        (hl.trans hkJ)))
  have hy := (MobDirectionSmooth.proof n L hL' ρ hρ c₀ hc₀ B k hsm).1
  let s := L^J
  let Q := square a s
  let u := r^2*torusSymbol mom
  let g := fun x => (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile mom s x
  let b' := fun x => (((1+u)⁻¹*r^2 : ℝ) : ℂ) * mobWaveLaplacian g x
  let c' := g-b'
  obtain ⟨_,hcsupp,_,hbound,hprof,hvar⟩ :=
    hp β b B Y hsetup R hR r Br hBr hBpp hwin a mom
  have hc : MobProfileBound Q r (Cp+1) ((L:ℝ)^J) c' := by
    have hb : MobProfileBound Q r Cp ((s:ℝ)) c' := hbound
    rw [show (s:ℝ) = (L:ℝ)^J by simp [s]] at hb
    exact ⟨fun x hx => (hb.1 x hx).trans (by linarith),
      fun x hx j hj => (hb.2 x hx j hj).trans (by linarith)⟩
  obtain ⟨_,hval⟩ := hv β b B Y hsetup R r Br J i k hwindow' hBvv
  obtain ⟨_,hgrad⟩ := hg β b B Y hsetup R r Br J i k hwindow' hBgg
  have hβ : 0 < β := by linarith [hsetup.beta_ge]
  have hsR : s ≤ R := by have := hwin.2.2.2.1; omega
  have hvar' : |(β/r^2)/mobilityScale n β (B J)*(∫ q : Config (Site R R) n,
      ‖∑ x, b' x*(firstCoord (q x : Amb n) : ℂ)‖^2 ∂torusLaw β R R n) -
      (((n : ℝ)-1)/n)*(1+u)⁻¹^2*u| ≤ Cp*mobEpsilon (B J) := by
    change |(β/r^2)/mobilityScale n β (B J)*(∫ q : Config (Site R R) n,
      ‖∑ x, b' x*(firstCoord (q x : Amb n) : ℂ)‖^2 ∂torusLaw β R R n) -
      (((n : ℝ)-1)/n)*(1+u)⁻¹^2*r^2*torusSymbol mom| ≤ Cp*mobEpsilon (B J) at hvar
    rw [mul_assoc] at hvar
    exact hvar
  exact fixed_cutoff hn hβ hBr.1 B hB hsR ρ c₀ (mobAmplitude n β (B k)/coef β k)
    a mom ζ hy Cp Cv Cg Cw hCp hCv hCg hCw.le hSr hcsupp hprof hvar'
    (hval a c' c' hc hc .value (by simp)) (hgrad a c' c' hc hc .gradient (by simp))

end

end SigmaModel
