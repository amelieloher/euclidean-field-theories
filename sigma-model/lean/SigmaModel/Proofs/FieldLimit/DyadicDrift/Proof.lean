module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Inputs
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Fixed
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Profile
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Smooth
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Weights
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Geometry
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Chords
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.MomentComparison
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.TowerTransfer
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Restriction
public import SigmaModel.Proofs.FieldLimit.KineticWeight.Proof
public import SigmaModel.Proofs.FieldLimit.KineticScore.Proof
public import SigmaModel.Proofs.FieldLimit.ObservedSymmetry.Average
public import SigmaModel.Proofs.FieldLimit.Observed.Closed.FieldObservedAverage
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Proof
public import SigmaModel.Proofs.Lift.ProductError.Closed.LiftProductError
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! FieldDyadicDrift, L7978–L8082. Combine the local lift, the stopped transport
score, the planar kinetic comparison, and two conditional Jensen estimates. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel
open FieldDyadicDrift

theorem FieldDyadicDrift.proof_of (hLift : FieldLiftLocal.Stmt) : FieldDyadicDrift.Stmt := by
  classical
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₁,hL₁,hmain⟩ := Inputs.dyadic_inputs hLift LiftProductError.proof
    FieldKineticScore.proof FieldObservedAverage.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₂,hL₂,hch⟩ := SpinPredictionBounds.spatial_chords n hn φ Ag F
  obtain ⟨L₃,hpred⟩ := FieldAveragePred.proof φ hφ F Ag
  let L₀ := max L₁ (max L₂ L₃)
  refine ⟨L₀, hL₁.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hru κ Cf O ε P Dlog M₀ hP hM
  have hl1 : L₁ ≤ L := by exact (le_max_left _ _).trans hL
  have hl2 : L₂ ≤ L := by exact ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hl3 : L₃ ≤ L := by exact ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL4 : 4 ≤ L := hL₁.trans hl1
  have hL2' : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  obtain ⟨H₁,hH₁,hmain⟩ := hmain L hl1 hdy K A σ hA hru κ Cf O ε P Dlog M₀ hP hM
  refine ⟨H₁,hH₁, ?_⟩
  intro H hH d c₁ C₁ hc₁ hcC₁
  have hH2 : 2 ≤ H := hH₁.trans hH
  obtain ⟨c₀,hc₀,hmain⟩ := hmain H hH d c₁ C₁ hc₁ hcC₁
  obtain ⟨Kc,cc,Pch,hKc,hcc,hPch,hch⟩ := hch L hl2 hdy K A σ hru P Dlog M₀ H hP hM hH2
  obtain ⟨Cp,hCp,hpred⟩ := hpred L hL2' hl3 hru.1
  obtain ⟨Ce,hCe,hsum⟩ := PointReturn.error_sum n L hn hL2'
  refine ⟨c₀,hc₀, ?_⟩
  intro c hc ρ ζ h hρ hζ hh p hp
  have hc' : 0 < c := hc₀.trans_le hc
  obtain ⟨Be,hBe,hsmall⟩ := MobTelescope.small_epsilon c hc'
  obtain ⟨Cw,hCw,hweights⟩ := weight_budgets ζ h hζ hh
  obtain ⟨Ck,hCk,hkin⟩ := FieldKineticWeight.proof ζ h hζ hh
  obtain ⟨Cl,hCl,hlap⟩ := lap_jet_uniform
  obtain ⟨Ms,q,Jmin,hMs,hq,hmain⟩ := hmain c hc ρ ζ h hρ hζ hh p hp
  let pn := 2 * (⌈p⌉₊ + 1)
  have hpn : p ≤ (pn : ℝ) := by
    have h := Nat.le_ceil p
    dsimp [pn]
    push_cast
    linarith
  have hpn2 : 2 ≤ pn := by dsimp [pn]; omega
  have hpnEven : Even pn := ⟨⌈p⌉₊+1, by dsimp [pn]; omega⟩
  let Dch := 4 * Kc * (Real.sqrt pn + 1)
  have hDch : 0 ≤ Dch := by dsimp [Dch]; positivity
  let W := Cw * (1+Cl)
  have hW : 0 < W := by dsimp [W]; positivity
  let Kf := 120 / F.rate^5 * Real.exp F.rate * max F.upper 0
  have hKf : 0 ≤ Kf := by
    have := F.rate_pos
    have := le_max_right F.upper (0 : ℝ)
    dsimp [Kf]
    positivity
  let Ak := Ck * (1+Kf)
  have hAk : 0 ≤ Ak := by dsimp [Ak]; positivity
  refine ⟨Ms,q,Jmin,hMs,hq, ?_⟩
  intro Jo hJo Cjet Cs hCs
  obtain ⟨Cmain,Pmain,hCmain,hPmain,hmain⟩ := hmain Jo hJo Cjet Cs hCs
  obtain ⟨Bsm,hBsm,hsm⟩ := PointReturn.smooth_range_family hn hL2' hru hc₁ hcC₁
    (P := P) (D := Dlog) hH2 hM Jo Cjet
  let Ebudget := 2*(n : ℝ)^2*Cmain*W*Ce
  let Ccmp := (L : ℝ)^3*Cmain*W + Dch*Ak + Cmain*W*(1+L) + W*Dch/2*Cp
  let C := 1 + Cmain + n*(Cmain+(L : ℝ)^3*Ebudget+Ccmp)
  let P₀ := max 31 (max Pmain Pch)
  have hEbudget : 0 ≤ Ebudget := by dsimp [Ebudget]; positivity
  have hCcmp : 0 ≤ Ccmp := by dsimp [Ccmp]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCm : Cmain ≤ C := by dsimp [C]; linarith only [show 0 ≤ (n : ℝ) *
    (Cmain + (L : ℝ)^3*Ebudget+Ccmp) by positivity]
  refine ⟨C,P₀,hC,by dsimp [P₀]; linarith [le_max_left (31 : ℝ) (max Pmain Pch)], ?_⟩
  intro Pper hPper
  have hPmain' : Pmain ≤ Pper := by exact (show Pmain ≤ P₀ by simp [P₀, le_max_iff]).trans hPper
  have hPch' : Pch ≤ Pper := by exact (show Pch ≤ P₀ by simp [P₀, le_max_iff]).trans hPper
  have hP31 : 31 ≤ Pper := (le_max_left _ _).trans hPper
  obtain ⟨Bmain,hBmain,hmain⟩ := hmain Pper hPmain'
  obtain ⟨Bch,hBch,hch⟩ := hch Pper hPch'
  let B₀ := max Bmain (max Bch (max Bsm (max Be
    (max H (max (8*(L : ℝ)^2+2) (2*M₀+2*Real.exp (pn+2)))))))
  have hB₀ : 1 < B₀ := hBmain.trans_le (le_max_left _ _)
  refine ⟨B₀,hB₀, ?_⟩
  intro β r B b S Y J T _ s hs hrem hB k m X hist D hfam hscore o a j hSj hmj pad hcells
    V hV hVeq f hf hj
  -- The constants that were enlarged before the period and strength were fixed.
  have hBmainB : Bmain ≤ B := (le_max_left _ _).trans hB
  have hBmainj : Bmain ≤ S j := (le_max_left _ _).trans hSj
  have hBsmj : Bsm ≤ S j := (show Bsm ≤ B₀ by simp [B₀, le_max_iff]).trans hSj
  have hkN : k ≤ s.N := hmj.1.le.trans hmj.2.1
  have hkJ : k < J := hist.2.2.2.2.1
  have hB1 : 1 ≤ B := hB₀.le.trans hB
  have hBk : B ≤ S k := Inputs.level_strength hn hL4 hB1 hrem (hs.strength k hkN).2.1
  have hSk : 1 ≤ S k := hB1.trans hBk
  have hSpos : 0 < S k := by linarith
  have hβ : 0 < β := by linarith only [hs.beta_ge, hH2]
  have hr : 0 < r := by linarith [hrem.1]
  obtain ⟨hfm, hmr, hmupper, _⟩ := FieldScaleAux.field_rounding
    (show 1 < (L : ℝ) by exact_mod_cast (by omega : 1 < L)) hrem.1 hB1
  have hm1 : 1 ≤ m := hfm.trans hmr
  have hmpos : 0 < m := by linarith
  have hscale : m ≤ (L : ℝ)* (S k)^(1/6 : ℝ) := hmupper.le.trans
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (Real.rpow_le_rpow (by linarith) hBk (by norm_num))) (by positivity))
  have hscales := discrete_scale hm1 hSk (by exact_mod_cast (by omega : 1 ≤ L)) hscale
  have hSi (i : ℕ) (hi : i ≤ k) : S k ≤ S i :=
    SpinPredictionBounds.remaining_anti hn hL2' (hs.strength i (hi.trans hkN)).2.1
      (hs.strength k hkN).2.1 hi
  have hreg (i : ℕ) (hi : i < J) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
    refine ⟨by rw [hru.2.1]; exact hru.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH2
      (hs.strength i (hi.le.trans hist.2.1.le)).1)
  have hcomp := hist.2.1.compatible
  have hcompk : X.IsCompatible K.grid k := fun i hi => hcomp i (hi.trans hkJ)
  have hcompo : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hru.2.1]
    exact hcomp
  have hadm := hist.2.1.mono hkJ.le
  have hmargin : LocMargin L s.N k (T 0) (T 0) (S k) Pper := ⟨j, hmj⟩
  have hpad : L^k*(20+⌈Cmain*Real.log (2+S k)^18⌉₊) ≤ pad :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hCm (Even.pow_nonneg (by decide) _))) _)
  have hcmain (z : Lattice) (hz : Bg.latticeRadius z ≤ 4*m^2) :=
    (hcells z hz).trans (collar_mono a hpad)
  obtain ⟨hLift, hErr, htow, hscore', hobs⟩ :=
    hmain β r B b S Y J T hs hrem hBmainB hist D hfam hscore o a j hBmainj hmj hcmain
  have hsmooth := fun i hi => (hsm hP31 hBsmj hist hmj D hfam i hi).1
  have hBchK : Bch ≤ S k := ((show Bch ≤ B₀ by simp [B₀, le_max_iff]).trans hB).trans hBk
  have hbcmp : S k / 2 ≤ b k := by
    have hBbig := ((show 2*M₀+2*Real.exp (pn+2) ≤ B₀ by simp [B₀,le_max_iff]).trans hB).trans hBk
    linarith [(abs_le.mp (hs.strength k hkN).2.2).1, Real.exp_pos ((pn : ℝ)+2)]
  have hblog : (pn : ℝ)+2 ≤ Real.log (b k) := by
    have hBbig := ((show 2*M₀+2*Real.exp (pn+2) ≤ B₀ by simp [B₀,le_max_iff]).trans hB).trans hBk
    have hbe : Real.exp ((pn : ℝ)+2) ≤ b k := by
      linarith [(abs_le.mp (hs.strength k hkN).2.2).1]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbe
  have hpnlog : (pn : ℝ) ≤ Real.log (b k) ^ (3/2 : ℝ) := by
    have hlog1 : 1 ≤ Real.log (b k) := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hlog1 (show (1 : ℝ) ≤ 3/2 by norm_num)
    rw [Real.rpow_one] at hpow
    exact (by linarith : (pn : ℝ) ≤ Real.log (b k)).trans hpow
  have hch' := hch β s.N b S Y κ Cf hs.liftSpinActionInput hist.1 hs.form hs.tower
    k T T hadm hmargin hBchK
  let ν := X.locHistoryLaw (n := n) K.grid b β k
  let μ := torusLaw β (T 0) (T 0) n
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn K.grid Ag b β k X
    hcompk (fun i hi => hreg i (hi.trans hkJ))).1
  let pp : ℝ≥0 := p.toNNReal
  have hpp : 1 ≤ pp := by
    exact_mod_cast (by rw [Real.coe_toNNReal p (by linarith)]; linarith : 1 ≤ (pp : ℝ))
  have hpp' : (pp : ℝ≥0∞) = ENNReal.ofReal p := rfl
  have hbroot : (Real.sqrt (b k))⁻¹ ≤ 2 / Real.sqrt (S k) := by
    have hbpos : 0 < b k := by linarith
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hbpos)
      (Real.sqrt_pos.mpr hSpos), one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hSpos.le, mul_pow, Real.sq_sqrt hbpos.le]
    linarith
  have hnearest (z : Lattice) (d : Fin 2) : eLpNorm (fun q : Config (X.Grp k) n =>
      (q ((X.per k).proj (z + unitStep d)) : Amb n) - q ((X.per k).proj z))
      (pp : ℝ≥0∞) (X.locMarginal K.grid b β k) ≤
      ENNReal.ofReal (Dch / 2 / Real.sqrt (S k)) := by
    have hprob := (LocHistoryMarginals.proof n hn K.grid Ag b β k X hcompk
      (fun i hi => hreg i (hi.trans hkJ))).2 (Fin.last k)
    let : IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β k) := hprob.2.2.1
    rw [hpp']
    refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpn)).trans
      ((hch' z d pn hpnEven hpn2 hpnlog).trans (ENNReal.ofReal_le_ofReal ?_))
    unfold Dch spinNoise
    calc
      _ ≤ Kc*(Real.sqrt pn+1)*(2/Real.sqrt (S k)) := by gcongr
      _ = _ := by ring
  have hpath := observed_chords hn K.grid Ag b β hcompk (fun i hi => hreg i (hi.trans hkJ))
    pp hpp o (Dch/2/Real.sqrt (S k)) (by positivity) hnearest
  let Obs := X.fieldObserved (n := n) (Fin.last k) o
  have hchord (z v : Lattice) : eLpNorm (fun q => Obs q (z+v)-Obs q z)
      (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (Dch*Bg.latticeRadius v/Real.sqrt (S k)) := by
    rw [← hpp']
    exact (hpath z v).trans_eq (by congr 1; ring)
  have hperiod : 8*m^2 < T k := by
    have hh := period_lower hLpos hkJ.le hcompo hmj
    have hh₂ := (Real.rpow_le_rpow_of_exponent_le hSk
      (show (2 : ℝ) ≤ Pper by linarith only [hP31])).trans hh
    rw [Real.rpow_two] at hh₂
    have hBbig := ((show 8*(L : ℝ)^2+2 ≤ B₀ by simp [B₀,le_max_iff]).trans hB).trans hBk
    calc
      _ ≤ 8*((L : ℝ)^2*S k) := by linarith only [hscales.2.2]
      _ < (S k)^2 := by
        nlinarith only [mul_pos hSpos (show 0 < S k-8*(L : ℝ)^2 by linarith only [hBbig])]
      _ ≤ _ := hh₂
  obtain ⟨hPe,hPm,hPs,hPb⟩ := hpred κ Cf (fun i => hs.form i)
    (by rw [← hru.2.1]; exact hs.tower) k
  rw [← hru.2.1] at hPe hPm hPs hPb
  have hdw := hkin m hm1 (κ k) (form_weight (hs.form k)).1
    (ObsEdgeLift.form_even (hs.form k)) (form_zero (hs.form k)) (form_second (hs.form k)) f hf hj
  have hy := (MobDirectionSmooth.proof n L hL2' ρ hρ c hc' S k
    (fun i hi => by
      have hBe' := ((show Be ≤ B₀ by simp [B₀,le_max_iff]).trans hB).trans (hBk.trans (hSi i hi))
      exact ⟨hBe.trans_le hBe', hsmall _ hBe'⟩)).1
  have herrsum := hsum β k S hSk (fun i hi => (hs.strength i (hi.trans hkN)).2.1) 2 (by norm_num)
  have herrsum' : (∑ i : Fin k, (S i)^(-4 : ℝ)) ≤ Ce := by
    have heq : (-(2+2) : ℝ) = -4 := by norm_num
    rw [heq] at herrsum
    exact herrsum.trans (mul_le_of_le_one_right hCe.le
      (Real.rpow_le_one_of_one_le_of_nonpos hSk (by norm_num : (-2 : ℝ) ≤ 0)))
  let Q := square a (L^j)
  have hcellQ (z : Lattice) (hz : Bg.latticeRadius z ≤ 4*m^2) :
      square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆ Q :=
    (hcells z hz).trans (by
      simpa [Q, show ((0 : ZMod (T 0)), (0 : ZMod (T 0))) = 0 from rfl] using
        collar_mono (s := L^j) a (Nat.zero_le pad))
  have hfin := finish_fixed hn hL2' hist.2.2.1 hkJ.le hβ hr hp hm1 rfl K.grid Ag b S
    hcomp hreg hSk hSi hscale hperiod D hsmooth o Q ρ c ζ h f hy hζ hh hf hj V hV hVeq
    hcellQ F (κ k) (hs.form k) (fieldAveragePred K.grid Cf L k) Cp Cmain Cw Cl Ck Ce Dch
    hCp hCmain hCw hCl hCk hCe hDch hweights (hlap f hf hj) hdw hPe hPm hPs hPb hchord
    (fun i α => by
      have he := hErr (Fin.castLE hkJ.le i) k i.isLt le_rfl α
      simp only [TorusChain.pointLiftedArray, single_eq_classical, Fin.val_castLE] at he ⊢
      exact he)
    herrsum' htow hscore' (hobs o) (fun u hu => hLift f u hf hj hu)
  refine hfin.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  apply div_le_div_of_nonneg_right _ hmpos.le
  dsimp [C,Ebudget,Ccmp,W,Ak,Kf]
  linarith only [hCmain]

end SigmaModel




