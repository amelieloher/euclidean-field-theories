module

public import SigmaModel.Proofs.Mob.DirectionGram.TrialRestore
public import SigmaModel.Proofs.Mob.DirectionGram.TrialDirection
public import SigmaModel.Proofs.Mob.DirectionGram.PairScale
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.WaveScales.Proof

/-! MobTrialPairing, l.mob.trials/iv, L5513 and L5553–L5559.
The remaining inputs are the smooth direction error, the gradient bound and
the projected profile difference. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open MobTrialGradientProof MobTrialPairing

noncomputable section

private theorem MobTrialPairing.fixed_pair {n R L J k : ℕ} [NeZero R] [NeZero L]
    (hn : 3 ≤ n) (hkJ : k ≤ J) (hR : 2*L^J ≤ R) (hdiv : L^k ∣ R)
    (β r p : ℝ) (hp : 2 ≤ p) (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ)
    (scalar C₁ Cc Cm Cw Cl Cg Cd : ℝ) (hC₁ : 0 ≤ C₁) (hCc : 0 ≤ Cc) (hCm : 0 ≤ Cm)
    (hCw : 0 ≤ Cw) (hCl : 0 ≤ Cl) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hβ : 0 < β) (hBJ₁ : 1 ≤ B J) (hBk : B J ≤ B k) (hr : 0 < r)
    (hgap : B k-B J ≤ Cw*(1+Real.log (B J)))
    (hside : (L^k-1 : ℕ)/r ≤ mobEpsilon (B J))
    (hlam : 0 ≤ scalar / (Real.sqrt (mobilityScale n β (B J))*Real.sqrt (B J/β)))
    (hLam : |scalar / (Real.sqrt (mobilityScale n β (B J))*Real.sqrt (B J/β))-1| ≤
      Cl*mobEpsilon (B J))
    (a : Site R R) (b' c' : Site R R → ℂ)
    (hb : MobProfileBound (square a (L^J)) r C₁ (L^J : ℕ) b')
    (hc : MobProfileBound (square a (L^J)) r C₁ (L^J : ℕ) c')
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (hyn : ∀ q : Config (MobOffset (L^k)) n, ‖mobDirection (L := L) ρ c₀ B k (ambient q)‖ ≤ 1 ∧
      ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, mobDirection (L := L) ρ c₀ B k (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c₀ B k (ambient q)))
    (hmean : ∀ l : ℕ, l = J ∨ l = k → ∀ a : Site R R,
      eLpNorm (fun q => mobMean (mobAmplitude n β (B l)) (square a (L^l)) q -
        meanDir q (square a (L^l))) (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal (Cm*mobEpsilon (B J)^2) ∧
      eLpNorm (fun q => meanDir q (square a (L^l)) - mobRightDir a (L^l) q)
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (Cm*mobEpsilon (B J)))
    (hclose : ∀ a : Site R R,
      eLpNorm (fun q => mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a q)) -
        meanDir q (square a (L^k))) (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal (Cc*mobEpsilon (B J)^2))
    (hg : MobExteriorBound (n := n) β (square a (L^J)) (2*p) (Cg*mobEpsilon (B J))
      (MobTrialEstimate.gradient.At (L := L) ρ c₀ β r scalar B J k a b' c'))
    (hd : MobExteriorBound (n := n) β (square a (L^J)) (2*p) (Cd*(B J)^(-2 : ℝ))
      (MobTrialEstimate.projectedDifference.At (L := L) ρ c₀ β r scalar B J k a b' c')) :
    let Cy := 2*Cm+Real.sqrt (6*(Cm+Cc+4*Cw))
    let Cf := 2*(1+Cl)*C₁^2*Cy+(Cl+8)*C₁^2
    MobExteriorBound (n := n) β (square a (L^J)) p ((Cf+Cd*(C₁+1+Cg))*mobEpsilon (B J))
      (MobTrialEstimate.pairing.At (L := L) ρ c₀ β r scalar B J k a b' c') := by
  let pNN : ℝ≥0 := ⟨p, by linarith⟩
  have hpNN : 1 ≤ pNN := by exact_mod_cast (show 1 ≤ p by linarith)
  have hpcoe : (pNN : ℝ≥0∞) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  let Cy := 2*Cm+Real.sqrt (6*(Cm+Cc+4*Cw))
  let Cf := 2*(1+Cl)*C₁^2*Cy+(Cl+8)*C₁^2
  have hCy : 0 ≤ Cy := by dsimp [Cy]; positivity
  have hCf : 0 ≤ Cf := by dsimp [Cf]; positivity
  have hε := epsilon_bounds hBJ₁
  have hu := amplitude_ratio hn hβ hBJ₁ hBk hCw hgap
  have hsD : L^k * L^(J-k) = L^J := by rw [← pow_add, Nat.add_sub_of_le hkJ]
  have hBk₀ : 0 < B k := by linarith
  have hBJ₀ : 0 < B J := by linarith
  have hchord := direction_moment hn β pNN hpNN a
    (Nat.pow_pos (NeZero.pos L) (n := k)) (Nat.pow_pos (NeZero.pos L) (n := J-k))
    (show L^k * L^(J-k) ≤ R by rw [hsD]; omega)
    (mobDirection (L := L) ρ c₀ B k) hy.continuous (fun q => (hyn q).1)
    (u := mobAmplitude n β (B k)) (v := mobAmplitude n β (B J))
    (Cm := Cm) (Cy := Cc) (Cs := 4*Cw) (ε := mobEpsilon (B J))
    (by unfold mobAmplitude spinAmplitude; positivity)
    (by unfold mobAmplitude spinAmplitude; positivity)
    hCm hCc (by positivity) hε.1.le hu.2.1 hu.2.2
    (fun o => by rw [hpcoe]; exact (hmean k (Or.inr rfl) _).1)
    (fun o => by rw [hpcoe]; exact hclose _)
    (by rw [hsD,hpcoe]; exact (hmean J (Or.inl rfl) a).1)
    (by rw [hsD,hpcoe]; exact (hmean J (Or.inl rfl) a).2)
  rw [hsD] at hchord
  have hf := fine_pair_error hn hkJ hR hdiv β r pNN hpNN ρ c₀ B
    scalar C₁ Cl Cy (mobEpsilon (B J)) hC₁ hCl hCy hε.1.le hε.2.1 hside hr
    hlam hLam a b' c' hb hc hy (fun q => (hyn q).1) (fun g q => (hyn q).2 g) hchord
  exact finish_pair hn hR β r p hp ρ c₀ B scalar C₁ Cf Cg Cd
    hC₁ hCf hCg hCd hβ hBJ₁ a b' c' hc hg hd hf

theorem MobTrialPairing.proof_of (hGradient : MobTrialGradient.Stmt)
    (hDifference : MobTrialProjectedDifference.Stmt) (hClose : MobDirectionCloseness.Stmt) :
    MobTrialPairing.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg,hLg,hg⟩ := hGradient n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld,hLd,hd⟩ := hDifference n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc,hLc,hclose⟩ := hClose n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm,hLm,hm⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨Lg+Ld+Lc+Lm, by omega, ?_⟩
  intro L _ hL hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨Hg,hHg,hg⟩ := hg L (by omega) hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hd,hHd,hd⟩ := hd L (by omega) hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hc,hHc,hclose⟩ := hclose L (by omega) hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm,hHm,hm⟩ := hm L (by omega) hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  refine ⟨Hg+Hd+Hc+Hm, by linarith, ?_⟩
  intro H hH m hm₁ ρ hρ
  obtain ⟨cg₀,hcg₀,hg⟩ := hg H (by linarith) m hm₁ ρ hρ
  obtain ⟨cd₀,hcd₀,hd⟩ := hd H (by linarith) m hm₁ ρ hρ
  obtain ⟨cc₀,hcc₀,hclose⟩ := hclose H (by linarith)
  specialize hm H (by linarith)
  refine ⟨cg₀+cd₀+cc₀, by positivity, ?_⟩
  intro c₀ hc₀ gap hgap α hrad D₂ hD₂ C₁ p hC₁ hp
  obtain ⟨Cg,Pg,hCg,hPg,hg⟩ := hg c₀ (by linarith) gap hgap α hrad D₂ hD₂ C₁ (2*p)
    hC₁ (by linarith)
  obtain ⟨Cd,Pd,hCd,hPd,hd⟩ := hd c₀ (by linarith) gap hgap α hrad D₂ hD₂ C₁ (2*p)
    hC₁ (by linarith)
  obtain ⟨Cc,Pc,hCc,hPc,hclose⟩ := hclose c₀ (by linarith) ρ hρ p 1 hp zero_lt_one
  obtain ⟨Cm,Pm,hCm,hPm,hm⟩ := hm p hp
  obtain ⟨hαzero,Ca,hCa,hrad⟩ := hrad
  obtain ⟨Cr,Pr,hCr,hPr,hrad⟩ := hrad p hp
  obtain ⟨Cw,Bw,hCw,hBw,hw⟩ := wave_scale_comparison MobWaveScales.proof hn hL₂
    (by linarith : 2 ≤ H) hm₁ hgap hD₂
  let Cy := 2*Cm + Real.sqrt (6*(Cm+Cc+4*Cw))
  let Cl := 8*Cw+2*Ca
  let Cf := 2*(1+Cl)*C₁^2*Cy+(Cl+8)*C₁^2
  let C := Cf+Cd*(C₁+1+Cg)
  have hCy : 0 ≤ Cy := by dsimp [Cy]; positivity
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hCf : 0 ≤ Cf := by dsimp [Cf]; positivity
  refine ⟨C, Pg+Pd+Pc+Pm+Pr, by dsimp [C]; positivity, by positivity, ?_⟩
  intro Pper hPper
  obtain ⟨Bg,hBg,hg⟩ := hg Pper (by linarith)
  obtain ⟨Bd,hBd,hd⟩ := hd Pper (by linarith)
  obtain ⟨Bc,hBc,hclose⟩ := hclose Pper (by linarith)
  obtain ⟨Bm,hBm,hm⟩ := hm Pper (by linarith)
  obtain ⟨Br,hBr,hrad⟩ := hrad Pper (by linarith)
  have hPp : 0 < Pper := by linarith
  have hc₀' : 0 < c₀ := by linarith
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  let Dmar := 2*stiffGamma n L*Pper/Real.log L
  have hDmar : 0 ≤ Dmar := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (SpinPredictionBounds.gamma_pos hn hL₂).le) hPp.le)
    hlog.le
  let Bsmooth := (6*c₀+1)^3
  have hBsmooth : 0 ≤ Bsmooth := by dsimp [Bsmooth]; positivity
  let Bmin := 2+Bg+Bd+Bc+Bm+Br+Bw+2*Ca+Bsmooth+Dmar
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  clear * - hn hL₂ hCg hCd hCc hCm hCa hCw hBw hBg hBd hBc hBm hBr
    hPp hc₀' hC₁ hp hlog hDmar hBsmooth hCy hCl hCf
    hg hd hclose hm hrad hw hρ Bmin
  intro β b B Y s hsetup R _ r Bᵣ J i k hwin hBJ
  have hrem (l : ℕ) (hl : l ≤ gridTop n L H β) :
      IsRemaining n β ((L : ℝ)^l) (B l) := (hsetup.strength l hl).2.1
  have hβ : 0 < β := by linarith [hsetup.beta_ge, hsetup.h_large]
  have hrect := hwin.2.2.2.2.2.2.2.2.2
  have hki := hwin.2.2.2.2.2.2.2.1
  have hiJ := hwin.2.2.2.2.2.2.2.2.1
  have hkJ : k ≤ J := hki.trans hiJ
  have hJ : J ≤ gridTop n L H β := hrect.1
  have hBJ₁ : 1 ≤ B J := by dsimp [Bmin] at hBJ; linarith
  have hanti (l : ℕ) (hl : l ≤ J) : B J ≤ B l :=
    SpinPredictionBounds.remaining_anti hn hL₂ (hrem l (hl.trans hJ)) (hrem J hJ) hl
  have hBk := hanti k hkJ
  have hmargin : 2*stiffGamma n L*Pper ≤ B J * Real.log L :=
    (div_le_iff₀ hlog).mp (show Dmar ≤ B J by dsimp [Bmin] at hBJ; linarith)
  have hrectK := fine_rect_window hn hL₂ hkJ hrect hrem hBJ₁ hPp.le hmargin
  obtain ⟨hscale,hgapK,hside⟩ := hw hsetup.beta_ge hrem hwin
    (show Bw ≤ B J by dsimp [Bmin] at hBJ; linarith)
  have hgapJ : k = 0 ∨ gap * Real.log (B k) ≤ (J-k : ℕ) := by
    rcases hgapK with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (by exact_mod_cast Nat.sub_le_sub_right hiJ k))
  have hα := (hrad β b B Y hsetup R J k hkJ
    (show Br ≤ B J by dsimp [Bmin] at hBJ; linarith) hrect hgapJ).1
  have hgap' := (le_abs_self (B k-B J)).trans hscale
  have hnorm := scalar_ratio hn hβ hBJ₁ hBk hCw.le hgap' hCa hα
    (show 2*Ca ≤ B J by dsimp [Bmin] at hBJ; linarith)
  have hε := epsilon_bounds hBJ₁
  have hLam : |mobAmplitude n β (B k)/α β k /
      (Real.sqrt (mobilityScale n β (B J))*Real.sqrt (B J/β))-1| ≤ Cl*mobEpsilon (B J) :=
    hnorm.2.2.trans (by change Cl*mobEpsilon (B J)^2 ≤ Cl*mobEpsilon (B J); gcongr; nlinarith)
  have hsm : ∀ l ≤ k, 1 < B l ∧ 3*c₀*mobEpsilon (B l) < 1/2 := by
    intro l hl
    have hBl := hanti l (hl.trans hkJ)
    have hlarge : Bsmooth ≤ B l :=
      (show Bsmooth ≤ B J by dsimp [Bmin] at hBJ; linarith).trans hBl
    exact ⟨(show 1 < B J by dsimp [Bmin] at hBJ; linarith).trans_le hBl,
      smoothing_threshold hc₀' hlarge⟩
  obtain ⟨hy,hyn⟩ := MobDirectionSmooth.proof n L hL₂ ρ hρ c₀ hc₀' B k hsm
  have hr : 0 < r := zero_lt_one.trans_le hwin.2.1.1
  have hR := hrect.2.2.2.1
  have hdiv : L^k ∣ R :=
    (pow_dvd_pow L (hkJ.trans hJ)).trans ((dvd_mul_left _ _).trans hwin.1.2.2)
  refine ⟨hnorm.1, ?_⟩
  intro a Q b' c' hb' hc' kind hkind
  have hkind' : kind = MobTrialEstimate.pairing := Set.mem_singleton_iff.mp hkind
  subst kind
  clear * - hn hCg hCd hCc hCm hCw hCy hCl hCf hp hC₁
    hg hd hclose hm hsetup hwin hrect hrectK hJ hkJ hR hdiv hβ hBJ₁ hanti hBk
    hBJ hBg hBd hBc hBm hBr hBw hCa hBsmooth hDmar hnorm hLam hε hr hside hgap'
    hy hyn hb' hc' Q
  have hmean (l : ℕ) (hl : l = J ∨ l = k) (a : Site R R) :
      eLpNorm (fun q => mobMean (mobAmplitude n β (B l)) (square a (L^l)) q -
        meanDir q (square a (L^l))) (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal (Cm*mobEpsilon (B J)^2) ∧
      eLpNorm (fun q => meanDir q (square a (L^l)) - mobRightDir a (L^l) q)
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (Cm*mobEpsilon (B J)) := by
    have hle : l ≤ J := hl.elim (fun h => h ▸ le_rfl) (fun h => h.symm ▸ hkJ)
    have hrectL : MobRectWindow L s.N l R R (B l) Pper := by
      rcases hl with rfl | rfl
      · exact hrect
      · exact hrectK
    have hh := hm β b B Y hsetup l
      ((show Bm ≤ B J by dsimp [Bmin] at hBJ; linarith).trans (hanti l hle)) R R hrectL a
    have hsc := finer_error_scales hBJ₁ (hanti l hle)
    refine ⟨?_,?_⟩
    · exact hh.1.trans (ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; gcongr; exact hsc.1))
    · exact hh.2.trans (ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; gcongr; exact hsc.2.1))
  have hclose' (a : Site R R) := by
    have hh := hclose β b B Y hsetup k
      ((show Bc ≤ B J by dsimp [Bmin] at hBJ; linarith).trans hBk) R R hrectK a
    rw [Real.rpow_neg_one] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (finer_error_scales hBJ₁ hBk).1 hCc))
  have hg' := (hg β b B Y hsetup R r Bᵣ J i k hwin
    (show Bg ≤ B J by dsimp [Bmin] at hBJ; linarith)).2 a b' c' hb' hc'
    .gradient (Set.mem_singleton _)
  have hd' := (hd β b B Y hsetup R r Bᵣ J i k hwin
    (show Bd ≤ B J by dsimp [Bmin] at hBJ; linarith)).2 a b' c' hb' hc'
    .projectedDifference (Set.mem_singleton _)
  have hb'' : MobProfileBound (square a (L^J)) r C₁ (L^J : ℕ) b' := by
    simpa only [Nat.cast_pow, Q] using hb'
  have hc'' : MobProfileBound (square a (L^J)) r C₁ (L^J : ℕ) c' := by
    simpa only [Nat.cast_pow, Q] using hc'
  exact MobTrialPairing.fixed_pair hn hkJ hR hdiv β r p hp ρ c₀ B
    (mobAmplitude n β (B k)/α β k) C₁ Cc Cm Cw Cl Cg Cd hC₁.le hCc hCm hCw.le
    hCl hCg hCd hβ hBJ₁ hBk hr hgap' (fine_profile_side hr hBJ₁ hside) hnorm.2.1 hLam
    a b' c' hb'' hc'' hy hyn hmean hclose' hg' hd'

end

end SigmaModel


