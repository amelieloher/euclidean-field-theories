module

public import SigmaModel.Proofs.Mob.TrialProjected.Finish
public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof

/-! MobTrialProjected, L5512 and L5541–L5551. -/

public section

open MeasureTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel

open MobTrialProjectedProof MobTrialGradientProof MobTrialDifference

theorem MobTrialProjectedProof.from_estimates (hDifference : MobTrialProjectedDifference.Stmt)
    (hTrace : CostTraceRate.Stmt) (hDirection : MobDirectionCloseness.Stmt)
    (hGram : MobDirectionGram.Stmt) :
    MobTrialProjected.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld, hLd, hdif⟩ := hDifference n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lt, hLt, htr⟩ := hTrace n hn
  obtain ⟨Lc, hLc, hdir⟩ := hDirection n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg, hLg, hgram⟩ := hGram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, hmean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  let L₀ := max Ld (max Lt (max Lc (max Lg Lm)))
  have hLL : ∀ L ≥ L₀, Ld ≤ L ∧ Lt ≤ L ∧ Lc ≤ L ∧ Lg ≤ L ∧ Lm ≤ L := by
    intro L hL
    dsimp [L₀] at hL
    simpa only [max_le_iff] using hL
  refine ⟨L₀, hLd.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨hld,hlt,hlc,hlg,hlm⟩ := hLL L hL
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨Hd,hHd,hdif⟩ := hdif L hld hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Ht,_hHt,htr⟩ := htr L hlt hdy
  obtain ⟨Hc,_hHc,hdir⟩ := hdir L hlc hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hg,_hHg,hgram⟩ := hgram L hlg hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm,_hHm,hmean⟩ := hmean L hlm hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  let H₀ := max Hd (max Ht (max Hc (max Hg Hm)))
  refine ⟨H₀, hHd.trans (le_max_left _ _), ?_⟩
  intro H hH m hm ρ hρ
  have hHH : Hd ≤ H ∧ Ht ≤ H ∧ Hc ≤ H ∧ Hg ≤ H ∧ Hm ≤ H := by
    simpa only [H₀,max_le_iff] using hH
  obtain ⟨cd,hcd,hdif⟩ := hdif H hHH.1 m hm ρ hρ
  obtain ⟨cc,hcc,hdir⟩ := hdir H hHH.2.2.1
  obtain ⟨cg',hcg',hgram⟩ := hgram H hHH.2.2.2.1
  specialize hmean H hHH.2.2.2.2
  let cMin := max cd (max cc cg')
  refine ⟨cMin,hcd.trans_le (le_max_left _ _), ?_⟩
  intro c₀ hc₀ gap hgap α hα D₂ hD₂ C₁ p hC₁ hp
  have hc : cd ≤ c₀ ∧ cc ≤ c₀ ∧ cg' ≤ c₀ := by simpa only [cMin,max_le_iff] using hc₀
  obtain ⟨Cd,Pd,hCd,hPd,hdif⟩ := hdif c₀ hc.1 gap hgap α hα D₂ hD₂ C₁ (2*p)
    hC₁ (by linarith)
  obtain ⟨Ct,Bt,hCt,hBt,htr⟩ := htr H hHH.2.1 p 1 hp le_rfl
  obtain ⟨Cc,Pc,hCc,hPc,hdir⟩ := hdir c₀ hc.2.1 ρ hρ p 1 hp zero_lt_one
  obtain ⟨Cg,Pg,hCg,hPg,hgram⟩ := hgram c₀ hc.2.2 ρ hρ p hp
  obtain ⟨Cm,Pm,hCm,hPm,hmean⟩ := hmean p hp
  obtain ⟨Cw,Bw,hCw,hBw,hwave⟩ := wave_scale_comparison MobWaveScales.proof
    hn hL₂ (hHd.trans hHH.1) hm hgap hD₂
  obtain ⟨Cmat,hCmat,hmat⟩ := matrix_envelopes n hn
  let Cdir := 2*Cm + Real.sqrt (6*(Cm+4*Cw))
  let Cmx := Cmat*(Ct+Cc+Cm+Cg)
  let Cl := 4*Cw
  let Cf := (1+Cl)*C₁^2*(Cmx+8*Cdir)+4*Cl*C₁^2+32*C₁^2
  let C := 4*C₁^2+2*Cf+2*Cd^2
  let Pmin := max Pd (max Pc (max Pg Pm))
  refine ⟨C,Pmin,by dsimp [C,Cf,Cl,Cmx,Cdir]; positivity,
    hPd.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  have hPP : Pd ≤ Pper ∧ Pc ≤ Pper ∧ Pg ≤ Pper ∧ Pm ≤ Pper := by
    simpa only [Pmin,max_le_iff] using hPper
  obtain ⟨Bd,hBd,hdif⟩ := hdif Pper hPP.1
  obtain ⟨Bc,hBc,hdir⟩ := hdir Pper hPP.2.1
  obtain ⟨Bg,hBg,hgram⟩ := hgram Pper hPP.2.2.1
  obtain ⟨Bm,hBm,hmean⟩ := hmean Pper hPP.2.2.2
  have hlog : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  let Dmar := 2*stiffGamma n L*Pper/log L
  have hPper₀ : 0 < Pper := hPd.trans_le hPP.1
  have hDmar : 0 ≤ Dmar := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (SpinPredictionBounds.gamma_pos hn hL₂).le) hPper₀.le) hlog.le
  let Bs := (6*c₀+1)^3
  let Bmin := 2+Bd+Bt+Bc+Bg+Bm+Bw+Dmar+Bs
  have hcpos : 0 < c₀ := hcd.trans_le hc.1
  have hBs : 0 ≤ Bs := by dsimp [Bs]; positivity
  refine ⟨Bmin,by dsimp [Bmin]; linarith only [hBd,hBt,hBc,hBg,hBm,hBw,hDmar,hBs], ?_⟩
  intro β b B Y ss hsetup R _ r Bᵣ J i k hwin hbig
  have hwinCopy := hwin
  obtain ⟨hR,hr,hBJ,_,_,_,_,hki,hiJ,hrect⟩ := hwinCopy
  have hkJ := hki.trans hiJ
  have hJ : J ≤ gridTop n L H β := hrect.1
  have hrem (l : ℕ) (hl : l ≤ gridTop n L H β) : IsRemaining n β ((L : ℝ)^l) (B l) :=
    (hsetup.strength l hl).2.1
  have hβ : 0 < β := (zero_lt_two.trans_le hsetup.h_large).trans_le hsetup.beta_ge
  have hanti (l : ℕ) (hl : l ≤ J) : B J ≤ B l :=
    SpinPredictionBounds.remaining_anti hn hL₂ (hrem l (hl.trans hJ)) (hrem J hJ) hl
  have hBk := hanti k hkJ
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hBJpos : 0 < B J := zero_lt_one.trans hBJ
  have hBkpos : 0 < B k := (zero_lt_one.trans hBJ).trans_le hBk
  have hrectK := fine_rect_window hn hL₂ hkJ hrect hrem hBJ.le hPper₀.le
    ((div_le_iff₀ hlog).mp (show Dmar ≤ B J by
      dsimp [Bmin] at hbig
      linarith only [hbig,hBd,hBt,hBc,hBg,hBm,hBw,hDmar,hBs]))
  obtain ⟨hscale,_,hside⟩ := hwave hsetup.beta_ge hrem
    (by assumption : MobTrialWindow n L m H β r D₂ Bᵣ Pper B R J i k)
    (show Bw ≤ B J by dsimp [Bmin] at hbig; linarith)
  obtain ⟨hpos,hdif⟩ := hdif β b B Y hsetup R r Bᵣ J i k (by assumption)
    (show Bd ≤ B J by dsimp [Bmin] at hbig; linarith)
  refine ⟨hpos, ?_⟩
  intro a Q b' c' hb' hc' kind hkind
  have he : kind = MobTrialEstimate.projected := hkind
  subst kind
  let pNN : ℝ≥0 := ⟨p, by linarith⟩
  have hpNN : 1 ≤ pNN := by exact_mod_cast (show 1 ≤ p by linarith)
  have hε := epsilon_bounds hBJ.le
  have hsm (l : ℕ) (hl : l ≤ k) : 1 < B l ∧ 3*c₀*mobEpsilon (B l) < 1/2 :=
    ⟨hBJ.trans_le (hanti l (hl.trans hkJ)), smoothing_threshold hcpos
      ((show Bs ≤ B J by dsimp [Bmin] at hbig; linarith).trans (hanti l (hl.trans hkJ)))⟩
  obtain ⟨hy,hyrest⟩ := MobDirectionSmooth.proof n L hL₂ ρ hρ c₀ hcpos B k hsm
  have hfit := hrect.2.2.2.1
  have hdiv : L^k ∣ R := (pow_dvd_pow L (hkJ.trans hJ)).trans
    ((dvd_mul_left _ _).trans hR.2.2)
  have hmat' (a' : Site R R) :
      MobExteriorBound (n := n) β (square a' (L^k)) p (Cmx*mobEpsilon (B J))
        fun η E => ∀ A' : Matrix (Fin n) (Fin n) ℝ, A'.transpose = -A' →
          |squareCost β η a' (L^k) (β/((L : ℝ)^k*B k^(-(1:ℝ)))^2) A' /
              (B k/β) - ‖Matrix.toEuclideanLin A' (mobRightDir a' (L^k) η)‖^2|
              ≤ E*soNormSq A' := by
    have hCc' : Bc ≤ B k := (show Bc ≤ B J by dsimp [Bmin] at hbig; linarith).trans hBk
    have hCm' : Bm ≤ B k := (show Bm ≤ B J by dsimp [Bmin] at hbig; linarith).trans hBk
    have hCg' : Bg ≤ B k := (show Bg ≤ B J by dsimp [Bmin] at hbig; linarith).trans hBk
    have hCt' : Bt ≤ B k := (show Bt ≤ B J by dsimp [Bmin] at hbig; linarith).trans hBk
    exact hmat R L hR.1 k hrectK.2.2.2.1 ρ c₀ β B (B J) a' p Ct Cc Cm Cg
      hβ hBJ.le hBk hp hCt hCc hCm hCg hy (fun g q => (hyrest q).2 g)
      (hdir β b B Y hsetup k hCc' R R hrectK a')
      (hmean β b B Y hsetup k hCm' R R hrectK a').2
      (hgram β b B Y hsetup k hCg' R R hrectK a')
      (htr β hsetup.beta_ge k (hkJ.trans hJ) (B k)
        (hrem k (hkJ.trans hJ)) hCt' R hR.1 hdiv a')
  have hpow : L^k * L^(J-k) = L^J := by rw [← pow_add, Nat.add_sub_of_le hkJ]
  have hmean' (l : ℕ) (hl : l = J ∨ l = k) (a' : Site R R) := by
    have hle : l ≤ J := hl.elim (fun h => h ▸ le_rfl) (fun h => h.symm ▸ hkJ)
    have hrectL : MobRectWindow L ss.N l R R (B l) Pper := by
      rcases hl with rfl | rfl
      · exact hrect
      · exact hrectK
    exact mean_transfer (n := n) (L := L) β B pNN a' hCm hBJ.le (hanti l hle)
      (hmean β b B Y hsetup l
        ((show Bm ≤ B J by dsimp [Bmin] at hbig; linarith).trans (hanti l hle)) R R hrectL a')
  have hamp := amplitude_ratio hn hβ hBJ.le hBk hCw.le ((le_abs_self _).trans hscale)
  have hchord := cell_direction_moment hn β pNN hpNN a (pow_pos (NeZero.pos L) (n := k))
    (pow_pos (NeZero.pos L) (n := J-k)) (by rw [hpow]; omega)
    (u := mobAmplitude n β (B k)) (v := mobAmplitude n β (B J))
    (C := Cm) (Cs := 4*Cw) (ε := mobEpsilon (B J))
    (by unfold mobAmplitude spinAmplitude; positivity)
    (by unfold mobAmplitude spinAmplitude; positivity)
    hCm (by positivity) hε.1.le hamp.2.1 hamp.2.2
    (fun o => hmean' k (Or.inr rfl) (cellCorner a o))
    (by rw [hpow]; exact hmean' J (Or.inl rfl) a)
  rw [hpow] at hchord
  have hfine := fine_bound SigmaModel.Bg.FormComplexify.proof hn (s := L^k) (d := L^(J-k))
    (pow_pos (NeZero.pos L) _) (pow_pos (NeZero.pos L) _)
    (by rw [← pow_add, Nat.add_sub_of_le hkJ]; exact hfit)
    hdiv β (B J/β) (B k/β) ((L : ℝ)^k*B k^(-(1:ℝ))) r hβ
    (by positivity) (by positivity) (by positivity) (zero_lt_one.trans_le hr.1)
    pNN hpNN a b' (C := C₁) (Cd := Cdir) (Cm := Cmx) (Cl := Cl) (ε := mobEpsilon (B J))
    hC₁.le (by dsimp [Cdir]; positivity) (by dsimp [Cmx]; positivity)
    (by dsimp [Cl]; positivity) hε.1.le hε.2.1
    (scale_ratio hβ hBJ.le hBk hCw.le hscale)
    (fine_profile_side (zero_lt_one.trans_le hr.1) hBJ.le hside)
    (by simpa only [← pow_add, Nat.add_sub_of_le hkJ, Nat.cast_pow] using hb')
    (fun o => hmat' (cellCorner (s := L^k) a o))
    (by rw [hpow]; exact hchord)
  rw [hpow] at hfine
  have hdiff := hdif a b' c' hb' hc' MobTrialEstimate.projectedDifference (by rfl)
  exact fixed_finish hn (pow_pos (NeZero.pos L) _) hfit β (B J/β) (B J) p hp hBJ a b'
    hC₁.le (by dsimp [Cf,Cl,Cmx,Cdir]; positivity) hCd
    (by simpa only [Nat.cast_pow] using hb'.1) hfine hdiff

end SigmaModel





