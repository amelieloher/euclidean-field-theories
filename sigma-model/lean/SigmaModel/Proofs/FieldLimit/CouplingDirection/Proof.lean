module

public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Window
public import SigmaModel.Statements.FieldLimit.Values

/-! # FieldCouplingDirection, L8181–L8185

The shifted initial direction is uniform. The value estimates control its
distance to the smooth mean, and reversal controls the smooth mean throughout
the window. The sixth-root cell scale absorbs the time and norm-deficit costs.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace SigmaModel

open FieldCouplingDirection

private theorem range_weaken {n R : ℕ} {a b b' M M' β r B : ℝ}
    (hb : b ≤ b') (hM : M ≤ M') (H : IsFieldRange n a b' M' β R r B) :
    IsFieldRange n a b M β R r B :=
  ⟨hb.trans H.1, H.2.1, H.2.2.1, hM.trans H.2.2.2.1,
    hM.trans H.2.2.2.2.1, H.2.2.2.2.2⟩

theorem FieldCouplingDirection.proof_of (value : FieldValueApprox.Stmt)
    (anchorValue : FieldValueAnchor.Stmt) (gammaValue : FieldValueGamma.Stmt) :
    FieldCouplingDirection.Stmt := by
  intro n hn
  obtain ⟨Lv, hLv, hv⟩ := value n hn
  obtain ⟨La, hLa, ha⟩ := anchorValue n hn
  obtain ⟨Lg, hLg, hg⟩ := gammaValue n hn
  refine ⟨Lv + La + Lg, by omega, ?_⟩
  intro L _ hL hdy a hapos
  have hL4 : 4 ≤ L := by omega
  obtain ⟨bv, cv, hbv, hcv, hv⟩ := hv L (by omega) hdy a hapos
  obtain ⟨ba, ca, hba, hca, ha⟩ := ha L (by omega) hdy a hapos
  obtain ⟨bg, cg, hbg, hcg, hg⟩ := hg L (by omega) hdy a hapos
  let β₀ := bv + ba + bg
  let c₀ := cv + ca + cg
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨β₀, c₀, hβ₀, hc₀, ?_⟩
  intro c hc ρ ζ h hρ hζ hh T hT
  have hc' : 0 < c := hc₀.trans_le hc
  obtain ⟨Cv, Mv, hCv, hMv, hv⟩ :=
    hv c (by dsimp [c₀] at hc; linarith) ζ h ρ hζ hh hρ 2 le_rfl
  obtain ⟨Ca, Ma, hCa, hMa, ha⟩ :=
    ha c (by dsimp [c₀] at hc; linarith) ζ h ρ hζ hh hρ 2 le_rfl
  obtain ⟨Cg, Mg, hCg, hMg, hg⟩ :=
    hg c (by dsimp [c₀] at hc; linarith) ζ h ρ hζ hh hρ 2 le_rfl
  obtain ⟨D, hD, hrev⟩ := FieldReverse.proof n n 1 hn le_rfl
  let J := (fieldJet 1 h).toReal
  let I : ℝ := ∫ x, h x * h x
  let A := Cv * J
  let K := 2 * Ca * (L : ℝ) ^ 2
  let H := (n : ℝ) * (I + Cg * J ^ 2)
  let C := 1 + 2 * (2 * A + K) + D * Real.sqrt H * (1 + T) * (L : ℝ) ^ 2
  let M := Mv + Ma + Mg + 2 + (6 * c + 1) ^ 3
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hI : 0 ≤ I := integral_nonneg fun x => mul_self_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [show 0 ≤ (6 * c + 1) ^ 3 by positivity]
  refine ⟨C, M, by dsimp [C]; positivity, hM, ?_⟩
  intro β R _ r B hRange S hS
  let k := fieldLevel L r B
  let m := fieldSide L r B
  have hβ : 0 < β := hβ₀.trans_le hRange.1
  have hr : 0 < r := by linarith [hRange.2.2.2.1]
  have hR := hRange.2.1
  have hrem := hRange.2.2.2.2.2
  have hMr := hRange.2.2.2.1
  have hMB := hRange.2.2.2.2.1
  have hthreshold : 0 ≤ (6 * c + 1) ^ 3 := by positivity
  obtain ⟨hm, hb, hmb, hprefix⟩ := scale_bounds hn hL4 hc'
    (by dsimp [M] at hMr; linarith) (by dsimp [M] at hMB; linarith)
    (by dsimp [M] at hMB; linarith) hrem S hS
  have hm0 : 0 < m := by linarith
  have hb0 : 0 < S k := by linarith
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hroot : 1 ≤ Real.sqrt (S k) := by simpa using Real.sqrt_le_sqrt hb
  have hv := hv β R r B (range_weaken (by dsimp [β₀]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  have ha := ha β R r B (range_weaken (by dsimp [β₀]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  have hg := hg β R r B (range_weaken (by dsimp [β₀]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  dsimp only at hv ha hg
  simp only [ENNReal.ofReal_ofNat] at hv ha hg
  have hsmooth := (MobDirectionSmooth.proof n L (by omega) ρ hρ c hc' S k hprefix).1
  let X : Config (Site R R) n → Amb n := fun η => anchor β r B h (fun _ => η)
  let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let G := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h h
  let μ := torusLaw β R R n
  let τ := pointTime β r
  have hτ : 0 ≤ τ := by dsimp [τ, pointTime]; positivity
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have hX : Continuous X := FieldAnchor.continuous_config_anchor hh
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := smooth_anchor_ambient hζ hh hm ρ c S k hsmooth
  have hEq (η : Config (Site R R) n) : G (ambient η) = Real.sqrt (S k) • e η :=
    smooth_anchor_eq ρ c S k m ζ h η
  have hh1 : ContDiff ℝ 1 h := hh.smooth.of_le (by simp)
  have hjet := anchor_jet_finite hh
  have hjet' : fieldJet 1 h = ENNReal.ofReal J := (ENNReal.ofReal_toReal hjet.ne).symm
  have hval : eLpNorm (fun η => X η - G (ambient η)) 2 μ ≤ ENNReal.ofReal (A / m) := by
    have h := hv h hh1 hjet
    rw [localized_anchor hζ hh hm, hjet', ← ENNReal.ofReal_mul (by positivity)] at h
    rw [show Cv / m * J = A / m by dsimp [A]; ring] at h
    exact h
  have hgam : eLpNorm (fun η => fieldGamma τ G G η - I • mobProjection (e η)) 2 μ ≤
      ENNReal.ofReal (Cg * J ^ 2) := by
    have h := hg h h hh1 hh1 hjet hjet
    rw [hjet', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have hquot : Cg / m ^ 2 ≤ Cg := div_le_self hCg.le (by nlinarith)
    calc
      _ ≤ Cg * J * J := by gcongr
      _ = _ := by ring
  have henergy := trace_energy_bound hG hτ e I (Cg * J ^ 2) hI (by positivity) hgam
  dsimp only
  intro Ω _ P _ q hq s hs hs'
  have hdef : eLpNorm (fun η => 1 - ‖e η‖ ^ 2) 2 μ ≤ ENNReal.ofReal (K / m) := by
    have hw := (window_bounds hm hb hl hmb hs' hT
      (u := 0) ⟨le_rfl, by linarith⟩).2.1
    apply ha.2.1.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Ca * (Real.log (2 * m) / S k) := by ring
      _ ≤ Ca * (2 * (L : ℝ) ^ 2 / m) := mul_le_mul_of_nonneg_left hw hCa.le
      _ = _ := by dsimp [K]; ring
  have Hbounds : AnchorBounds μ X e G (Real.sqrt (S k)) A K H m τ :=
    ⟨hG, hEq, ha.1, hval, hdef, henergy⟩
  have Hrev := hrev R hR β r hβ hr Ω P q hq
  have Hrev' := window_estimate hn hR hβ hX hroot hA hK hH hm hl hmb hs hs' hT
    Hbounds q hq D hD (by simpa only [Nat.cast_one, mul_one] using Hrev)
  dsimp only at Hrev'
  have hcoef : ENNReal.ofReal ((2 * (2 * A + K) +
      D * Real.sqrt H * (1 + T) * (L : ℝ) ^ 2) / m) ≤ ENNReal.ofReal (C / m) := by
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hm0.le
    dsimp [C]
    linarith
  refine ⟨FieldAnchorUniform.proof n hn h hh β R r B hR hrem Ω P q hq, ?_, ?_⟩
  · simpa only [X, anchorDir, anchor, rescaledField, zero_mul, zero_div,
      Real.toNNReal_zero, zero_add, Pi.sub_def] using Hrev'.1.trans hcoef
  · intro u hu
    simpa only [X, e, anchorDir, anchor, rescaledField, zero_mul, zero_div,
      Real.toNNReal_zero, zero_add] using (Hrev'.2 u hu).trans hcoef

end SigmaModel
