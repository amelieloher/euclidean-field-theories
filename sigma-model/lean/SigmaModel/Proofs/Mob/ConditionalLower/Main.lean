module

public import SigmaModel.Proofs.Mob.ConditionalLower.Local
public import SigmaModel.Proofs.Mob.ConditionalLower.Scales
public import SigmaModel.Proofs.Mob.ConditionalLower.Envelope
public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! MobConditionalLower, L5598–L5631. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace SigmaModel

namespace MobLower

open FormCalc

private theorem margin_weaken {L N J R : ℕ} {B P : ℝ}
    (hB : 1 < B) (hP : 1 ≤ P) (h : MobRectWindow L N J R R B P) :
    MobRectWindow L N J R R B 1 := by
  obtain ⟨hj,hr,hw,hs,hs',j,hjj,hjn,ht,ht',hm⟩ := h
  exact ⟨hj,hr,hw,hs,hs',j,hjj,hjn,ht,ht',
    (Real.rpow_le_rpow_of_exponent_le hB.le hP).trans hm⟩

private theorem value_scale {B C r s : ℝ} (hB : 1 < B) (hC : 0 ≤ C)
    (_hr : 0 < r) (h : s/r ≤ C/mobEpsilon B) :
    s/(r*B^(3/2:ℝ)) ≤ C*mobEpsilon B := by
  have hB0 : 0 < B := by linarith
  have hε : 0 < mobEpsilon B := Real.rpow_pos_of_pos hB0 _
  have hpow : 0 < B^(3/2:ℝ) := Real.rpow_pos_of_pos hB0 _
  calc
    _ = (s/r)/B^(3/2:ℝ) := by ring
    _ ≤ (C/mobEpsilon B)/B^(3/2:ℝ) := div_le_div_of_nonneg_right h hpow.le
    _ = C*B^(-7/6:ℝ) := by
      rw [mobEpsilon, div_div, ← Real.rpow_add hB0, div_eq_mul_inv, ← Real.rpow_neg hB0.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hB.le (by norm_num)) hC

private theorem smoothing_threshold {B c : ℝ} (hc : 0 < c)
    (hB : (6*c+1)^3 ≤ B) : 1 < B ∧ 3*c*mobEpsilon B < 1/2 := by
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

private def scoreAt {R n : ℕ} [NeZero R] (β r B : ℝ) (a mom : Site R R)
    (s : ℕ) (ζ : ℝ → ℝ) (η : Config (Site R R) n) (E : ℝ) : Prop :=
  let Q := square a s
  let ν := condLaw β Q η
  let t := B/β
  let z := β/r^2
  let ε := mobEpsilon B
  let u := r^2*torusSymbol mom
  let α := (Real.sqrt (1+u))⁻¹
  let b := fun x => (α*mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile mom s x
  let e := mobRightDir a s η
  let A := mobTrialRotation e
  let U := boxCls β Q (rotArr b fun _ => A) η
  ∃ S : FormSp ℂ ν 0, Bg.GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) U S ∧
    RCLike.re ⟪S,(minPair (extGraph ℂ ν (fun _ => r*ε/Real.sqrt β) 0) S).fst⟫_ℂ /
      (z*t) ≤ α^2*u*‖Matrix.toEuclideanLin A e‖^2+E

private theorem combine_trials {R n L : ℕ} [NeZero R] [NeZero L] (hn : 3 ≤ n)
    {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r)
    (B : ℕ → ℝ) (J k : ℕ) (hB : 1 < B J)
    (ρ : ℝ → ℝ) (c₀ scalar : ℝ) (a mom : Site R R) (ζ : ℝ → ℝ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobTrialDirection (n := n) (L := L)
      ρ c₀ B k (L^(J-k)) scalar a (square a (L^J))
      (fun x => (Real.sqrt (1+r^2*torusSymbol mom))⁻¹ • mobWaveProfile mom (L^J) x)))
    (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 < Cw)
    (hsR : L^J < R) (hrS : r/(L:ℝ)^J ≤ Cw*mobEpsilon (B J))
    (hSr : (L:ℝ)^J/r ≤ Cw/mobEpsilon (B J))
    (hζ : IsMobWaveCutoff ζ) (Lip : ℝ) (hLip : 0 ≤ Lip)
    (hLip' : ∀ x y, |ζ x-ζ y| ≤ Lip*|x-y|) (Cs : ℝ) (hCs : 0 ≤ Cs) :
    let s : ℕ := L^J
    let Q : Finset (Site R R) := square a s
    let ε : ℝ := mobEpsilon (B J)
    let u : ℝ := r^2*torusSymbol mom
    let α : ℝ := (Real.sqrt (1+u))⁻¹
    let b : Site R R → ℂ := fun x => (α*mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile mom s x
    let c : Site R R → ℂ := fun x => α • mobWaveProfile mom s x
    MobExteriorBound (n := n) β Q 2 (C*((L:ℝ)^J/(r*(B J)^(3/2:ℝ))))
      (MobTrialEstimate.value.At (L := L) ρ c₀ β r scalar B J k a b c) →
    MobExteriorBound (n := n) β Q 2 (C*ε)
      (MobTrialEstimate.gradient.At (L := L) ρ c₀ β r scalar B J k a b c) →
    MobExteriorBound (n := n) β Q 2 (C*ε)
      (MobTrialEstimate.projected.At (L := L) ρ c₀ β r scalar B J k a b c) →
    MobExteriorBound (n := n) β Q 2 (C*ε)
      (MobTrialEstimate.pairing.At (L := L) ρ c₀ β r scalar B J k a b c) →
    MobExteriorBound (n := n) β Q 2 (Cs*ε) (scoreAt β r (B J) a mom s ζ) →
    MobExteriorBound (n := n) β Q 2 (28*(C*(Cw+3)+Cs+112*Cw+1)*ε) (fun η E =>
      let e := mobRightDir a s η
      mobilityScale n β (B J)*(‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2/(1+u)-E) ≤
        responseMin (condLaw β Q η) (mobTrialWave Q (mobWaveProfile mom s)) (β/r^2)) := by
  intro s Q ε u α b c hv hg hp hpair hscore
  have he : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
  have hs : 0 < s := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  have hscale := value_scale hB hCw.le (show 0 < r by linarith) hSr
  have hv := exterior_mono (P' := MobTrialEstimate.value.At (L := L)
      ρ c₀ β r scalar B J k a b c) hv
    (mul_le_mul_of_nonneg_left hscale hC) (fun _ _ _ h => h)
  have h₁ := exterior_add (by positivity : 0 ≤ C*(Cw*ε)) (by positivity : 0 ≤ C*ε) hv hg
  have h₂ := exterior_add (by positivity : 0 ≤ C*ε) (by positivity : 0 ≤ C*ε) hp hpair
  have h₃ := exterior_add (by positivity) (by positivity) h₁ h₂
  have h₄ := exterior_add (by positivity) (by positivity) h₃ hscore
  have hconst := exterior_const (β := β) (Q := Q) (show 0 < n by omega)
    (show 0 ≤ 112*r/s+ε by positivity)
  have h₅ := exterior_add (by positivity) (by positivity) h₄ hconst
  have h₆ := exterior_scale (c := 28) (by norm_num) h₅
  refine exterior_mono h₆ ?_ ?_
  · change r/(L:ℝ)^J ≤ Cw*ε at hrS
    have h := mul_le_mul_of_nonneg_left hrS (show 0 ≤ (112:ℝ) by norm_num)
    change 28*(C*(Cw*ε)+C*ε+(C*ε+C*ε)+Cs*ε+(112*r/s+ε)) ≤ _
    have hs' : (s:ℝ) = (L:ℝ)^J := by simp [s]
    rw [hs', mul_div_assoc]
    linarith only [h]
  · intro η E hE h
    obtain ⟨err,herr,herrEq,hrest⟩ := h
    obtain ⟨e4,econst,he4,heconst,he4eq,h4,hcst⟩ := hrest
    obtain ⟨e3,es,he3,hes,he3eq,h3,hsc⟩ := h4
    obtain ⟨e1,e2,he1,he2,he12eq,h1,h2⟩ := h3
    obtain ⟨ev,eg,hev,heg,he1eq,hv,hg⟩ := h1
    obtain ⟨ep,epa,hep,hepa,he2eq,hp,hpa⟩ := h2
    rw [herrEq,he4eq,he3eq,he12eq,he1eq,he2eq] at *
    obtain ⟨hb,hc,hbn,hcn,hbc⟩ := trial_profiles hζ hLip hLip' a mom hs hsR hr
    let error := ev+eg+(ep+epa)+es+112*r/s
    have herror : 0 ≤ error := by dsimp [error]; positivity
    have hi : error+ε ≤ ev+eg+(ep+epa)+es+econst := by dsimp [error]; linarith
    have hrS' : 0 ≤ 112*r/s := by positivity
    have hv' : ev ≤ error := by dsimp [error]; linarith
    have hg' : eg ≤ error := by dsimp [error]; linarith
    have hp' : ep ≤ error := by dsimp [error]; linarith
    have hs' : es ≤ error := by dsimp [error]; linarith
    dsimp only [MobTrialEstimate.At] at hv hg hp hpa
    let F₀ := mobTrialDirection (n := n) (L := L) ρ c₀ B k (L^(J-k)) scalar a Q c
    have hloc := local_lower hn β r (B J) hβ hr hB a mom s hs η ζ F₀ hF error epa herror
      hbn hcn hbc (by dsimp [error]; linarith) (hv.trans hv')
      (hg.trans hg') (hp.trans (by linarith)) hpa (by
        obtain ⟨S,hS,hSc⟩ := hsc
        exact ⟨S,hS,hSc.trans (by linarith)⟩)
    have hθ : 0 ≤ mobilityScale n β (B J) :=
      Real.rpow_nonneg (div_nonneg (by linarith) hβ.le) _
    exact (mul_le_mul_of_nonneg_left (by linarith only [hi]) hθ).trans hloc

end MobLower

open MobLower

theorem MobConditionalLower.proof_of (hscore : MobWaveScore.Stmt) (htrial : MobTrials.Stmt)
    (hrad : MobTrialRadial.Stmt) (hscales : MobWaveScales.Stmt) : MobConditionalLower.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₁,hL₁,hs⟩ := hscore n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₂,hL₂,ht⟩ := htrial n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₃,hL₃,hra⟩ := hrad n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  have hL1 := (le_max_left L₁ (max L₂ L₃)).trans hL
  have hL2 := ((le_max_left L₂ L₃).trans (le_max_right L₁ _)).trans hL
  have hL3 := ((le_max_right L₂ L₃).trans (le_max_right L₁ _)).trans hL
  have hL' : 2 ≤ L := by omega
  obtain ⟨H₁,hH₁,hs⟩ := hs L hL1 hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨H₂,hH₂,ht⟩ := ht L hL2 hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨H₃,hH₃,hra⟩ := hra L hL3 hdy K A σ hA hrules κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max H₁ (max H₂ H₃), hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH m hm ζ hζ
  have hH1 := (le_max_left H₁ (max H₂ H₃)).trans hH
  have hH2 := ((le_max_left H₂ H₃).trans (le_max_right H₁ _)).trans hH
  have hH3 := ((le_max_right H₂ H₃).trans (le_max_right H₁ _)).trans hH
  obtain ⟨Cs,Ps,hCs,hPs,hs⟩ := hs H hH1 m hm ζ hζ
  obtain ⟨gap,hgap,coef,hcoef⟩ := hra H hH3
  obtain ⟨ρ,hρ⟩ := MobNormalizer.proof.1
  obtain ⟨c₀,hc₀,ht⟩ := ht H hH2 m hm ρ hρ
  let D₂ := 2*gap*Real.log L+1
  have hD₂ : 2*gap*Real.log L < D₂ := by dsimp [D₂]; linarith
  obtain ⟨Lip,hLip,hLip'⟩ := cutoff_lipschitz hζ
  obtain ⟨Ct,Pt,hCt,hPt,ht⟩ := ht c₀ le_rfl gap hgap coef hcoef D₂ hD₂
    (4*Lip+1) 2 (by positivity) le_rfl
  obtain ⟨Cw,Bw,hCw,hBw,hw⟩ := wave_scales hscales hn hL' (hH₁.trans hH1) hm
    hgap hD₂ 1 zero_lt_one
  refine ⟨28*(Ct*(Cw+3)+Cs+112*Cw+1), max 1 (max Ps Pt), by positivity,
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  have hPs' := ((le_max_left Ps Pt).trans (le_max_right 1 _)).trans hPper
  have hPt' := ((le_max_right Ps Pt).trans (le_max_right 1 _)).trans hPper
  obtain ⟨Bs,hBs,hs⟩ := hs Pper hPs'
  obtain ⟨Bt,hBt,ht⟩ := ht Pper hPt'
  let Bmin := max (max Bs Bt) (max Bw ((6*c₀+1)^3))
  refine ⟨Bmin, hBs.trans_le ((le_max_left Bs Bt).trans (le_max_left _ _)), ?_⟩
  intro β b B Y setup hsetup R _ hR r Br hBr J hBJ hwin a mom
  have hBs' := ((le_max_left Bs Bt).trans (le_max_left _ _)).trans hBJ
  have hBt' := ((le_max_right Bs Bt).trans (le_max_left _ _)).trans hBJ
  have hBw' := ((le_max_left Bw _).trans (le_max_right _ _)).trans hBJ
  have hB := hBs.trans_le hBs'
  have hrem : ∀ i ≤ gridTop n L H β, IsRemaining n β ((L:ℝ)^i) (B i) :=
    fun i hi => (hsetup.strength i hi).2.1
  let i := mobWaveMiddleLevel L r (B J)
  let k := mobWaveFineLevel L i (B J) D₂
  obtain ⟨hwindow,hrS,hSr⟩ := hw β r Br B R hsetup.beta_ge hR hBr hrem hBw'
    (margin_weaken hB ((le_max_left _ _).trans hPper) hwin)
  obtain ⟨hR', hBr', hBJ', hD', hJ', hi', hk', hki, hiJ, _⟩ := hwindow
  have hwindow' : MobTrialWindow n L m H β r D₂ Br Pper B R J i k :=
    ⟨hR', hBr', hBJ', hD', hJ', hi', hk', hki, hiJ, hwin⟩
  have hkJ : k ≤ J := hki.trans hiJ
  have hbig : (6*c₀+1)^3 ≤ B J := ((le_max_right Bw _).trans (le_max_right _ _)).trans hBJ
  have hsm (l : ℕ) (hl : l ≤ k) : 1 < B l ∧ 3*c₀*mobEpsilon (B l) < 1/2 := by
    apply smoothing_threshold hc₀
    exact hbig.trans (CostLabelOne.remaining_le hn (hrem l (hl.trans (hkJ.trans hwin.1)))
      (hrem J hwin.1) (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega))
        (hl.trans hkJ)))
  have hy := (MobDirectionSmooth.proof n L hL' ρ hρ c₀ hc₀ B k hsm).1
  let s := L^J
  let Q := square a s
  let α := (Real.sqrt (1+r^2*torusSymbol mom))⁻¹
  let b' := fun x => (α*mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile mom s x
  let c' := fun x => α • mobWaveProfile mom s x
  have hs0 : 0 < s := pow_pos (by omega : 0 < L) _
  have hsR : s < R := by have := hwin.2.2.2.1; omega
  obtain ⟨hb,hc,_,_,_⟩ := trial_profiles hζ hLip hLip' a mom hs0 hsR hBr.1
  change MobProfileBound Q r (4*Lip+1) (s:ℝ) b' at hb
  change MobProfileBound Q r (4*Lip+1) (s:ℝ) c' at hc
  have hs_cast : (s:ℝ) = (L:ℝ)^J := by simp [s]
  rw [hs_cast] at hb hc
  obtain ⟨hcoefpos,htr⟩ := ht β b B Y hsetup R r Br J i k hwindow' hBt'
  let scalar := mobAmplitude n β (B k)/coef β k
  have hF := trial_direction_smooth hy (L^(J-k)) scalar a Q c'
  have hβ : 0 < β := by linarith [hsetup.beta_ge, hH₁.trans hH1]
  apply combine_trials hn hβ hBr.1 B J k hB ρ c₀ scalar a mom ζ hF Ct Cw hCt hCw
    hsR hrS hSr hζ Lip hLip hLip' Cs hCs
  · exact htr a b' c' hb hc .value (Set.mem_univ _)
  · exact htr a b' c' hb hc .gradient (Set.mem_univ _)
  · exact htr a b' c' hb hc .projected (Set.mem_univ _)
  · exact htr a b' c' hb hc .pairing (Set.mem_univ _)
  · exact hs β b B Y hsetup R hR r Br hBr hBs' hwin a mom

end SigmaModel
