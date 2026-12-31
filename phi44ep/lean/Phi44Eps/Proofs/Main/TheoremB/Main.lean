module

public import Phi44Eps.Statements.P1a.TwoPoint
import Phi44Eps.Proofs.Main.TheoremB.Pointwise
import Phi44Eps.Proofs.Main.TheoremB.BlockBounds
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S8.Profile.Pointwise
import Phi44Eps.Proofs.S8.BlockSpin.Main
import Phi44Eps.Proofs.S8.Response.Main
import Phi44Eps.Proofs.S7.Weak.Proof
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S5.Sources.Symmetric

/-! Theorem B of the paper (`t.twopoint`, lines 269–281, proof at lines 2633–2665 and 2705–2716). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open TheoremB Present

/-- **Theorem B**, the critical two-point function and block spins. -/
theorem criticalTwoPoint : Phi44Eps.CriticalTwoPoint.Stmt := by
  obtain ⟨Cw, ⟨Cm, hm⟩, ⟨Cp, hp⟩, ⟨Cb, hb⟩, hs, hw⟩ :=
    (criticalMassFlowCritical.and (profileComparisonPointwise.and (blockCutoffRemoval.and (slowVariation.and weakRegionTheorem)))).exists
  obtain ⟨r₁, Ck, Cnk, Cinit, hw⟩ := hw.exists
  have hstatic := forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => 1)
  have hall := hm.and (hp.and (hb.and (hs.and hstatic)))
  unfold ForStaticConstants at hall
  obtain ⟨δ, hδ, hδrange⟩ := (hall.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num))).exists
  obtain ⟨gw, hgw, hw'⟩ := (hδ.and (hw δ hδrange.1 hδrange.2)).exists
  obtain ⟨Rmin, hRmin⟩ := eventually_atTop.1 (hgw.and hw')
  obtain ⟨c₀, hc₀, X, hX, hstrip⟩ := exists_strip_bounds
  obtain ⟨a, cb, U, ha, hcb, hU, hblock⟩ := exists_block_bounds (P := max Cw 0) (M := max Cw 0) (le_max_right _ _) (le_max_right _ _) hc₀
  refine ⟨max Rmin 1, by positivity, fun Rstar hRstar => ?_⟩
  have hR1 : 1 ≤ Rstar := (le_max_right _ _).trans hRstar
  have hRpos := one_pos.trans_le hR1
  obtain ⟨⟨⟨e₁, he₁, K1⟩, ⟨e₂, he₂, K2⟩, ⟨e₃, he₃, K3⟩, ⟨e₄, he₄, K4⟩, hδ0, hgw0, -⟩, -, cinit, hcinit, e₅, he₅, K5⟩ := hRmin Rstar ((le_max_left _ _).trans hRstar)
  obtain ⟨A, hA, hpoint⟩ := exists_pointwise_bound (P := max (Ck 4) 0) (M := max (Cnk 2 4) 0) (X := X) (C := max (Cp 4) 0)
    (le_max_right _ _) (le_max_right _ _) hX.le (le_max_right _ _) hR1
  let c := min cb (1 / 4)
  let C := A + a + U + 2 * |Cb| + 1
  have hc : 0 < c := lt_min hcb (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCa : a ≤ C := by dsimp [C]; linarith [abs_nonneg Cb]
  have hCA : A ≤ C := by dsimp [C]; linarith [abs_nonneg Cb]
  have hCU : U ≤ C := by dsimp [C]; linarith [abs_nonneg Cb]
  have hCb : 2 * Cb ≤ C := by dsimp [C]; linarith [le_abs_self Cb]
  refine ⟨c, C, min (min e₁ e₂) (min (min e₃ e₄) (min e₅ (1 / 10))), hc, hC, by positivity, fun ε he0 he g hg => ?_⟩
  obtain ⟨⟨he1, he2⟩, ⟨he3, he4⟩, he5, he6⟩ : (ε < e₁ ∧ ε < e₂) ∧ (ε < e₃ ∧ ε < e₄) ∧ ε < e₅ ∧ ε < 1 / 10 := by
    simpa only [lt_min_iff] using he
  obtain ⟨hwd, hgb, hweak, hmass, -⟩ := K1 ε he0.le he1 g hg
  let lam := criticalMass ε g
  let G := runningCoupling ε g lam
  have hpar : IsFlowParam ε g lam := ⟨he0.le, he6.le, hgb⟩
  have hstrip' (r : ℝ) (hr : Rstar ≤ r) : |runningMass ε g lam r - 1| ≤ 1 / 10 := (hweak r hr).mass.trans hδ0.2
  have hslow := K4 ε he0.le he4 g lam hgb
  have hslow' (r R : ℝ) (hr : Rstar ≤ r) (h : r ≤ R) : G r ≤ (R / r) ^ (1 / 8 : ℝ) * G R ∧ G R ≤ (R / r) ^ (1 / 8 : ℝ) * G r :=
    hslow.2 r R hr h (hweak.mono fun t ht => hr.trans ht.1)
  have hmoment (r : ℝ) (hr : Rstar ≤ r) : MomentBounds Ck Cnk ε g lam r :=
    (K5 ε he0.le he5 g lam hgb r hr ((hweak.mono Set.Icc_subset_Ici_self).inStrip)).2.1 r ⟨hr, le_rfl⟩
  have hX' (r : ℝ) (hr : Rstar ≤ r) := hstrip ε g lam r hpar (hstrip' r hr)
  have hG (r : ℝ) (hr : Rstar ≤ r) : 0 < G r := (hslow.1 r hr (hweak r hr)).2.1
  have htraj (r : ℝ) (hr : Rstar ≤ r) : cutSusceptibility ε g lam r < ⊤ ∧ scaledChi ε g lam r ≤ X ∧
      alphaExp ε * runningMass ε g lam r ≤ 7 / 4 ∧
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂runningProfile ε g lam r ≤ ENNReal.ofReal (max (Ck 4) 0)) ∧
      (∫⁻ z, ENNReal.ofReal (1 + pairDistSum 4 z) ∂runningShape ε g lam r 2 ≤ ENNReal.ofReal (max (Cnk 2 4) 0 * G r)) := by
    have hw := hweak r hr
    have hrun := runningEquations ε g lam r hpar (hRpos.trans_le hr) hw.chi_lt_top
    have hrate := (hslow.1 r hr hw).2.2.2.2.2
    refine ⟨hw.chi_lt_top, (hX' r hr).2.1, by linarith [hrun.2.1], ?_, ?_⟩
    · exact ((hmoment r hr).1 4).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact ((by simpa only [Nat.reduceSub, pow_one] using (hmoment r hr).2 2 4 (by norm_num)) : _ ≤ ENNReal.ofReal (Cnk 2 4 * G r)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hG r hr).le))
  have hcomp (r : ℝ) (hr : Rstar ≤ r) (x : Site) : |siteConv (smoothingKernel r) (fun y =>
      siteConvPow (fun z => cutMass ε r * twoPoint (criticalCutLaw ε g r 0) z) 2 y -
      siteConvPow (fun z => cutMass ε r * gaussianCutKernel ε r z) 2 y) x| ≤
      max (Cp 4) 0 * (G r + (r / Rstar) ^ (-(1 / 4 : ℝ))) * r ^ (-3 : ℝ) * (1 + siteNorm x / r) ^ (-(4 : ℝ)) := by
    have h := ((K2 ε he0.le he2 g hg).2 r hr 4 2 x (by decide) (by decide)).2.2.1
    norm_num only [Nat.cast_ofNat] at h
    refine h.trans ?_
    have hg' := (hG r hr).le
    have hrp := hRpos.trans_le hr
    have hx0 : 0 ≤ siteNorm x := norm_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hg' (Real.rpow_nonneg (div_nonneg hrp.le hRpos.le) _))) (Real.rpow_nonneg hrp.le _)) (Real.rpow_nonneg (by positivity) _)
  refine ⟨hwd, fun x hx => ?_, fun R hR => ?_⟩
  · have h := hpoint ε g hpar htraj hslow' hcomp x hx
    refine h.trans ?_
    have hpow : (siteNorm x / Rstar) ^ (-(1 / 4 : ℝ)) ≤ (siteNorm x / Rstar) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div hRpos).2 hx) (neg_le_neg (min_le_right _ _))
    have hgg := (hG (siteNorm x) hx).le
    exact mul_le_mul hCA (add_le_add le_rfl hpow) (add_nonneg hgg (Real.rpow_nonneg (div_nonneg (hRpos.trans_le hx).le hRpos.le) _)) hC.le
  · let r := R / a
    have ha0 : 0 < a := by linarith
    have hr : Rstar ≤ r := (le_div_iff₀ ha0).2 (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hCa hRpos.le).trans hR)
    have hR' : Rstar ≤ R := le_trans (le_mul_of_one_le_left hRpos.le (by linarith : 1 ≤ C)) hR
    have hR0 : 0 < R := hRpos.trans_le hR'
    have hRa : a ≤ R := (le_mul_of_one_le_right ha0.le hR1).trans ((mul_le_mul_of_nonneg_right hCa hRpos.le).trans hR)
    have hrR : r ≤ R := (div_le_iff₀ ha0).2 (le_mul_of_one_le_right hR0.le (by linarith))
    have hB := hblock ε g hpar R hRa (hweak r hr).chi_lt_top (hX' r hr).1
      ((hweak r hr).bounds.profile.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      ((hweak r hr).bounds.quartic.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hG r hr).le)))
      (hslow' r R hr hrR).2
    have hJneg : (criticalLaw ε g).map (fun φ => -φ) = criticalLaw ε g :=
      Sources.freeState_map_neg hg (hwd.latticeLawExists lam hwd.criticalIsingMass)
    have hquart := blockQuartic_moments (ε := ε) (R := R) hJneg
    obtain ⟨⟨-, hcut⟩, hrem⟩ := (K3 ε he0.le he3 g hg).2 R hR'
    have hrem' := (hrem R le_rfl).2
    rw [div_self hR0.ne', mul_one] at hrem'
    have hupper : blockQuartic ε R (criticalLaw ε g) ≤ C * G R := by
      calc _ ≤ 2 * Cb * G R := by linarith only [hcut, hrem']
        _ ≤ _ := mul_le_mul_of_nonneg_right hCb (hG R hR').le
    rw [hquart] at hupper
    have hlow := hB.2.2
    rw [hquart] at hlow
    exact ⟨(min_le_left _ _).trans hB.1, hB.2.1.trans hCU, (mul_le_mul_of_nonneg_right (min_le_left _ _) (hG R hR').le).trans hlow, hupper⟩

end Phi44Eps.Proofs
