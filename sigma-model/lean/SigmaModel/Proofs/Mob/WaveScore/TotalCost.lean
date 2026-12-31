module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Mob.WeakPeriod.Setup
public import SigmaModel.Proofs.Mob.WeakPeriod.Bounds
public import SigmaModel.Proofs.Mob.Matrix.Proof
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import SigmaModel.Proofs.Mob.ConditionalLower.Scales
public import SigmaModel.Proofs.Mob.TrialDifference.Rotation
public import SigmaModel.Proofs.Mob.Boundary.PlaneEnergy

/-! Total cost envelope for MobWaveScore from the matrix estimate, L5580 and L5593. -/

public section

namespace SigmaModel.MobWaveScore

open MeasureTheory MobWeakPeriod
open scoped ENNReal

private theorem close_moment {n R L j : ℕ} [NeZero R] [NeZero L]
    {β : ℝ} (B : ℕ → ℝ) (a : Site R R) (ρ : ℝ → ℝ) (c : ℝ)
    {C₁ C₂ C : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : C₁+C₂ ≤ C)
    (hB : 1 ≤ B j)
    (hclose : eLpNorm (fun q => mobDirection (n := n) (L := L) ρ c B j
      (ambient (mobCellSpins a q)) - meanDir q (square a (L^j))) 2
        (torusLaw β R R n) ≤ ENNReal.ofReal (C₁*(B j)^(-(1:ℝ))))
    (hmean : eLpNorm (fun q => meanDir q (square a (L^j)) - mobRightDir a (L^j) q) 2
      (torusLaw β R R n) ≤ ENNReal.ofReal (C₂/Real.sqrt (B j))) :
    eLpNorm (fun q => mobDirection (n := n) (L := L) ρ c B j
      (ambient (mobCellSpins a q)) - mobRightDir a (L^j) q) 2
      (torusLaw β R R n) ≤ ENNReal.ofReal (C*mobEpsilon (B j)) := by
  have hBp : 0 ≤ B j := by linarith
  have hm := directionMoment (μ := torusLaw β R R n) (p := 2) (by norm_num)
    (mul_nonneg h₁ (Real.rpow_nonneg hBp _)) (div_nonneg h₂ (Real.sqrt_nonneg _))
    (fun q => mobDirection (L := L) ρ c B j (ambient (mobCellSpins a q)))
    (fun q => meanDir q (square a (L^j))) (mobRightDir a (L^j))
    (by simpa using hclose) (by simpa using hmean)
  rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num] at hm
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁' := mul_le_mul_of_nonneg_left (inv_le_epsilon hB) h₁
  have h₂' := mul_le_mul_of_nonneg_left (invSqrt_le_epsilon hB) h₂
  have h₃ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hBp (-(1/3:ℝ)))
  rw [Real.rpow_neg_one, div_eq_mul_one_div]
  change C₁ * (B j)⁻¹ + C₂ * (1/Real.sqrt (B j)) ≤ C * mobEpsilon (B j)
  change (C₁+C₂)*mobEpsilon (B j) ≤ C*mobEpsilon (B j) at h₃
  nlinarith only [h₁',h₂',h₃]

private theorem radius_le {s : ℕ} {r B C : ℝ} (hr : 0 < r) (hB : 1 ≤ B)
    (hC : 0 < C) (hbig : C^3 ≤ B) (hSr : (s:ℝ)/r ≤ C/mobEpsilon B) :
    (s:ℝ)/B ≤ r*mobEpsilon B := by
  have hBp : 0 < B := by linarith
  have hε : 0 < mobEpsilon B := Real.rpow_pos_of_pos hBp _
  have hεsq : B * mobEpsilon B ^ 2 = B^(1/3:ℝ) := by
    unfold mobEpsilon
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBp.le]
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hBp]
    congr 1
    norm_num
  have hC' : C ≤ B^(1/3:ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ C^3) hbig
      (by norm_num : 0 ≤ (1/3:ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le] at hp
    norm_num at hp
    simpa using hp
  apply (div_le_iff₀ hBp).mpr
  have hs' := (div_le_iff₀ hr).mp (show (s:ℝ)/r ≤ B*mobEpsilon B from by
    apply (le_of_mul_le_mul_right _ hε)
    calc
      _ ≤ C := (le_div_iff₀ hε).mp hSr
      _ ≤ B^(1/3:ℝ) := hC'
      _ = B*mobEpsilon B*mobEpsilon B := by rw [← hεsq]; ring)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hs'

/-- The matrix bound at the score radius, uniformly over exterior configurations
up to a measurable moment error. -/
theorem total_cost (htrace : CostTraceRate.Stmt) (hclose : MobDirectionCloseness.Stmt)
    (hgram : MobDirectionGram.Stmt) :
    MobLocalWaveStatement fun n R [_iR : NeZero R] β r B C s a _ _ =>
      let Q := square a s
      let h := r * mobEpsilon B
      MobExteriorBound (n := n) β Q 2 (C * mobEpsilon B) fun η E =>
        let e := mobRightDir a s η
        let A := mobTrialRotation e
        squareCost β η a s (β/h^2) A / (B/β) ≤ ‖Matrix.toEuclideanLin A e‖^2 + E := by
  classical
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨ρ,hρ⟩ := MobNormalizer.proof.1
  obtain ⟨CM,hCM,hmatrix⟩ := MobMatrix.proof n hn
  obtain ⟨Lm,hLm,hm⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc,hLc,hc⟩ := hclose n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg,hLg,hg⟩ := hgram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lt,hLt,ht⟩ := htrace n hn
  refine ⟨Lm+Lc+Lg+Lt, by omega, ?_⟩
  intro L _ hL hd K A σ hA hreg κ C₀ O ε P D M₀ hP hM
  have hL2 : 2 ≤ L := by omega
  obtain ⟨Hm,hHm,hm⟩ := hm L (by omega) hd K A σ hA hreg κ C₀ O ε P D M₀ hP hM
  obtain ⟨Hc,hHc,hc⟩ := hc L (by omega) hd K A σ hA hreg κ C₀ O ε P D M₀ hP hM
  obtain ⟨Hg,hHg,hg⟩ := hg L (by omega) hd K A σ hA hreg κ C₀ O ε P D M₀ hP hM
  obtain ⟨Ht,hHt,ht⟩ := ht L (by omega) hd
  refine ⟨Hm+Hc+Hg+Ht, by linarith, ?_⟩
  intro H hH m hhm ζ hζ
  have hH2 : 2 ≤ H := by linarith
  have hm := hm H (by linarith)
  obtain ⟨cc,hcc,hc⟩ := hc H (by linarith)
  obtain ⟨cg',hcg',hg⟩ := hg H (by linarith)
  let c := cc+cg'
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hc := hc c (by dsimp [c]; linarith) ρ hρ
  have hg := hg c (by dsimp [c]; linarith) ρ hρ
  obtain ⟨Bsmooth,hBsmooth,hSmooth⟩ := smoothThreshold c hcpos
  obtain ⟨Cc,Pc,hCc,hPc,hc⟩ := hc 2 1 le_rfl zero_lt_one
  obtain ⟨Cg,Pg,hCg,hPg,hg⟩ := hg 2 le_rfl
  obtain ⟨Cm,Pm,hCm,hPm,hm⟩ := hm 2 le_rfl
  obtain ⟨Ct,Bt,hCt,hBt,ht⟩ := ht H (by linarith) 2 1 le_rfl le_rfl
  let C := Cc+Cg+Cm+Ct
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let Pmin := Pc+Pg+Pm
  refine ⟨CM*C,Pmin,mul_nonneg hCM hC,by dsimp [Pmin]; positivity,?_⟩
  intro Pper hPper
  have hPp : 0 < Pper := (by dsimp [Pmin]; positivity : 0 < Pmin).trans_le hPper
  obtain ⟨Bc,hBc,hc⟩ := hc Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Bg,hBg,hg⟩ := hg Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Bm,hBm,hm⟩ := hm Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Cs,Bs,hCs,hBs,hsc⟩ := MobLower.wave_scales MobWaveScales.proof
    hn hL2 hH2 hhm (gap := 1) (D₂ := 2*Real.log L+1) zero_lt_one (by linarith) Pper hPp
  let Bmin := Bsmooth+Bc+Bg+Bm+Bt+Bs+Cs^3
  refine ⟨Bmin,by dsimp only [Bmin]; linarith only [pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs],?_⟩
  intro β b B Y scales hsetup R _ hR r Br hr J hbig hw a k
  change Bsmooth + Bc + Bg + Bm + Bt + Bs + Cs^3 ≤ B J at hbig
  have hJ : J ≤ gridTop n L H β := hw.1
  have hrem i (hi : i ≤ gridTop n L H β) :
      IsRemaining n β ((L:ℝ)^i) (B i) := (hsetup.strength i hi).2.1
  have hβ : 0 < β := by linarith [hsetup.beta_ge]
  have hB : 1 < B J := by
    linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs]
  have hBpos : 0 < B J := by linarith
  have hε : 0 ≤ mobEpsilon (B J) := Real.rpow_nonneg hBpos.le _
  have hBs' : Bs ≤ B J := by
    linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs]
  obtain ⟨_,_,hSr⟩ := hsc β r Br B R hsetup.beta_ge hR hr hrem hBs' hw
  let h₀ := (L:ℝ)^J / B J
  let h := r * mobEpsilon (B J)
  have hh₀ : 0 < h₀ := by dsimp [h₀]; positivity
  have hh : h₀ ≤ h := by
    have he := radius_le (s := L^J) (zero_lt_one.trans_le hr.1) hB.le hCs
      (by linarith only [hbig,hBsmooth,hBc,hBg,hBm,hBt,hBs])
      (by simpa only [Nat.cast_pow] using hSr)
    simpa only [h₀,h,Nat.cast_pow] using he
  have hdJ : L^J ∣ R := (pow_dvd_pow L hJ).trans
    ((dvd_mul_left (L^gridTop n L H β) m).trans hR.2.2)
  have hbs i (hi : i ≤ J) : 1 < B i ∧ 3*c*mobEpsilon (B i) < 1/2 := by
    have hmono := earlierRemaining hn hL2 hi (hrem i (hi.trans hJ)) (hrem J hJ)
    have hlarge : Bsmooth ≤ B J := by
      linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs]
    exact ⟨hBsmooth.trans_le (hlarge.trans hmono),hSmooth _ (hlarge.trans hmono)⟩
  have hsmooth := MobDirectionSmooth.proof n L hL2 ρ hρ c hcpos B J hbs
  have hclose' := hc β b B Y hsetup J (by
    linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs])
    R R hw a
  have hmean' := (hm β b B Y hsetup J
    (by
    linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs]) R R hw a).2
  have hgram' := hg β b B Y hsetup J (by
    linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs])
    R R hw a
  have hdir : MobCostDirectionBounds (n := n) (L := L) ρ c β B J a 2
      (C*mobEpsilon (B J)) := by
    refine ⟨hsmooth.1,fun g q => (hsmooth.2 q).2 g, ?_, ?_⟩
    · have hd := close_moment (C := C) B a ρ c hCc hCm
        (by dsimp [C]; linarith) hB.le (by simpa using hclose') (by simpa using hmean')
      simpa using hd
    · exact hgram'.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε))
  have htr := ht β hsetup.beta_ge J hJ (B J) (hrem J hJ)
    (by
    linarith only [hbig,pow_pos hCs 3,hBsmooth,hBc,hBg,hBm,hBt,hBs]) R hR.1 hdJ a
  have htrace' : TraceBound (n := n) β (B J) a (L^J) h₀ 2 (C*mobEpsilon (B J)) := by
    obtain ⟨G,hGm,hGn,hGa⟩ := htr
    refine ⟨G,hGm,hGn.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε
    · simpa only [h₀,Real.rpow_neg_one,div_eq_mul_inv] using hGa
  have henv := traceEnvelope hn (pow_pos (NeZero.pos L) J) hβ hh₀ a htrace'
  obtain ⟨E,hEm,hEext,hEn,hEa⟩ :=
    hmatrix R L hR.1 J hw.2.2.2.1 ρ c β B a h₀ 2 (C*mobEpsilon (B J))
      hβ hBpos hh₀ le_rfl (mul_nonneg hC hε) hdir henv
  refine ⟨E,hEm,hEext,(by simpa only [mul_assoc] using hEn),?_⟩
  have hhpos : 0 < h := hh₀.trans_le hh
  have hw' : β/h^2 ≤ β/h₀^2 := by
    apply div_le_div_of_nonneg_left hβ.le (sq_pos_of_pos hh₀)
    exact pow_le_pow_left₀ hh₀.le hh 2
  filter_upwards [hEa] with η hη
  let e := mobRightDir a (L^J) η
  let A := mobTrialRotation e
  have hA : A.transpose = -A := by
    ext i j
    simp [A,mobTrialRotation,Matrix.vecMulVec,mul_comm,sub_eq_add_neg,add_comm]
  have hN := MobTrialDifference.trial_rotation_norm (by omega : 0 < n) e
    (MobBoundary.meanDir_norm_le ..)
  have hb := hη.2 (β/h^2) (by positivity) hw' A hA
  refine ⟨hη.1, ?_⟩
  have he := mul_le_of_le_one_right hη.1 hN
  linarith [le_abs_self (squareCost β η a (L^J) (β/h^2) A/(B J/β) -
    ‖Matrix.toEuclideanLin A e‖^2)]

end SigmaModel.MobWaveScore
