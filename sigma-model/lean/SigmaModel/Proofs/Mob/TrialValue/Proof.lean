module

public import SigmaModel.Proofs.Mob.TrialValue.ValueBound
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! MobTrialValue, the first estimate of l.mob.trials (L5510), proved at L5521–L5531.
The radial control in the statement is used at an even integer moment. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open MobTrialValueTools

private theorem normalizer_small {B c : ℝ} (hc : 0 < c) (hB : 1 < B)
    (hlarge : (6*c+1)^3 ≤ B) : 3*c*mobEpsilon B < 1/2 := by
  have hpos : 0 < B := zero_lt_one.trans hB
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (6*c+1)^3) hlarge
    (by norm_num : 0 ≤ (1/3 : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 6*c+1)] at h
  norm_num at h
  unfold mobEpsilon
  rw [Real.rpow_neg hpos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hpos _)]
  linarith

/-- Lemma l.mob.trials/i, L5510. The inputs are the scalar wave-scale
comparison and the high-accuracy smooth direction approximation. -/
theorem MobTrialValue.proof_of (hwaves : MobWaveScales.Stmt)
    (hDir : MobDirectionCloseness.Stmt) : MobTrialValue.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₀, hL₀, hdir⟩ := hDir n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hd K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  have hLlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  obtain ⟨H₀, hH₀, hdir⟩ := hdir L hL hd K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH m hm ρ hρ
  obtain ⟨cMin, hcMin, hdir⟩ := hdir H hH
  refine ⟨cMin, hcMin, ?_⟩
  intro c₀ hc₀ gap hgap α hα D₂ hD₂ C₁ p hC₁ hp
  have hc : 0 < c₀ := hcMin.trans_le hc₀
  obtain ⟨_, Ca, hCa, hrad⟩ := hα
  let q : ℕ := 2 * ⌈p⌉₊
  have hpm : p ≤ (q : ℝ) := by
    have h := Nat.le_ceil p
    simp [q]
    linarith
  have hqp : 2 ≤ (q : ℝ) := hp.trans hpm
  have hq : 0 < q := by
    by_contra! h
    have he : q = 0 := by omega
    simp [he] at hqp
    linarith
  have hqe : Even q := ⟨⌈p⌉₊, by unfold q; omega⟩
  obtain ⟨Cr, Pr, hCr, hPr, hrad⟩ := hrad (q : ℝ) hqp
  obtain ⟨Cd, Pd, hCd, hPd, hdir⟩ := hdir c₀ hc₀ ρ hρ (q : ℝ) 4 hqp (by norm_num)
  obtain ⟨G, T, hG, hT, hsc⟩ := trial_scales hwaves hn hL₂ (hH₀.trans hH) hm hgap hD₂
  refine ⟨16*C₁*(1+(Cr+Cd))*G, max Pr Pd, by positivity,
    hPr.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Br, hBr, hrad⟩ := hrad Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bd, hBd, hdir⟩ := hdir Pper ((le_max_right _ _).trans hPper)
  let threshold := max 2 (max T (max Br (max Bd (max (2*Ca)
    (max ((6*c₀+1)^3) (2*stiffGamma n L*Pper/Real.log L))))))
  refine ⟨threshold, (by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro β b B Y s hsetup R _ r Bᵣ J i k hw hBmin
  have hβ : 0 < β := zero_lt_one.trans (one_lt_two.trans_le
    (hH₀.trans (hH.trans hsetup.beta_ge)))
  have hrem (l : ℕ) (hl : l ≤ gridTop n L H β) :
      IsRemaining n β ((L : ℝ)^l) (B l) := (hsetup.strength l hl).2.1
  have hPper' : 0 ≤ Pper := hPr.le.trans ((le_max_left _ _).trans hPper)
  have hwin : MobRectWindow L (gridTop n L H β) J R R (B J) Pper := hw.2.2.2.2.2.2.2.2.2
  have hki : k ≤ i := hw.2.2.2.2.2.2.2.1
  have hiJ : i ≤ J := hw.2.2.2.2.2.2.2.2.1
  have hkJ := hki.trans hiJ
  have hr : 0 < r := zero_lt_one.trans_le hw.2.1.1
  have hBJ : 1 < B J := hw.2.2.1
  simp only [threshold, max_le_iff] at hBmin
  obtain ⟨hB2,hBT,hBBr,hBBd,hBCa,hBsmooth,hBmargin⟩ := hBmin
  obtain ⟨hanti, hcomp, hsize, hgap'⟩ := hsc β r Bᵣ Pper B R J i k
    hsetup.beta_ge hw hrem hBT
  have hmargin : 2*stiffGamma n L*Pper ≤ B J*Real.log L :=
    (div_le_iff₀ hLlog).mp hBmargin
  have hdown (l : ℕ) (hl : l ≤ J) : MobRectWindow L (gridTop n L H β) l R R (B l) Pper :=
    trial_window_down hn hL₂ hrem hwin hl hBJ.le hPper' hmargin
  obtain ⟨hαnear, hrad'⟩ := hrad β b B Y hsetup R i k hki
    (hBBr.trans (hanti i hiJ)) (hdown i hiJ) hgap'
  have hBk : 1 < B k := hBJ.trans_le (hanti k hkJ)
  have hαhalf : 1/2 ≤ α β k := by
    have h : Ca / B k ≤ 1/2 := (div_le_iff₀ (zero_lt_one.trans hBk)).mpr (by
      linarith [hBCa.trans (hanti k hkJ)])
    linarith [(abs_le.mp (hαnear.trans h)).1]
  refine ⟨by linarith, ?_⟩
  intro a Q b' c' hb' hc' kind hkind
  have hkind' : kind = MobTrialEstimate.value := hkind
  subst kind
  have hSm := MobDirectionSmooth.proof n L hL₂ ρ hρ c₀ hc B k
    (fun l hl => ⟨hBJ.trans_le (hanti l (hl.trans hkJ)),
      normalizer_small hc (hBJ.trans_le (hanti l (hl.trans hkJ)))
        (hBsmooth.trans (hanti l (hl.trans hkJ)))⟩)
  have hY (a' : Site R R) : eLpNorm (fun q =>
      mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a' q)) -
        meanDir q (square a' (L^k))) (q : ℝ≥0∞) (torusLaw β R R n) ≤
      ENNReal.ofReal (Cd/(B k)^4) := by
    have h := hdir β b B Y hsetup k (hBBd.trans (hanti k hkJ)) R R (hdown k hkJ) a'
    rw [ENNReal.ofReal_natCast] at h
    rwa [Real.rpow_neg (zero_lt_one.trans hBk).le, Real.rpow_ofNat, ← div_eq_mul_inv] at h
  have hradial (a' : Site R R) : eLpNorm (fun q =>
      α β k • mobMean (mobAmplitude n β (B k)) (square a' (L^i)) q -
        mobAverage a' (L^k) (L^(i-k)) (fun a'' =>
          mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a'' q))))
      (q : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal ((Cr+Cd)/(B J)^4) := by
    have hpq : (1 : ℝ≥0∞) ≤ q := by
      exact_mod_cast (show 1 ≤ q by omega)
    have hLpower : L^k * L^(i-k) = L^i := by rw [← pow_add, Nat.add_sub_of_le hki]
    have hR : L^k * L^(i-k) ≤ R := by rw [hLpower]; exact (hdown i hiJ).2.2.2.2.1
    have hz := mobAmplitude_pos (n := n) hβ (zero_lt_one.trans hBk)
    have hrad'' := hrad' a'
    rw [ENNReal.ofReal_natCast] at hrad''
    have h := radial_average_bound β a' (Nat.pow_pos (NeZero.pos L))
      (Nat.pow_pos (NeZero.pos L)) hR hz hpq
      (fun a'' q => mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a'' q)))
      (Cr/(B k)^4) (Cd/(B k)^4) (by positivity) (by positivity) hrad'' hY
    rw [hLpower] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← add_div]
    gcongr
    exact hanti k hkJ
  exact local_value_estimate hn hki hiJ hwin.2.2.2.2.1 β r hβ hr B hBJ.le
    (hanti k hkJ) G hG hcomp hsize ρ c₀ (α β k) C₁ (Cr+Cd) p hαhalf hC₁
    (add_nonneg hCr hCd) hp hq hqe hpm hSm.1.continuous (fun q => (hSm.2 q).1)
    hradial a c' b' (by simpa only [Nat.cast_pow] using hc')

end SigmaModel
