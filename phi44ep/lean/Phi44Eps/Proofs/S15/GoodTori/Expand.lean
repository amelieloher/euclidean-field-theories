module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S15.GoodTori.Quadratic
import Phi44Eps.Proofs.S15.GoodTori.Source
import Phi44Eps.Proofs.S15.GoodTori.ZeroSource
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The expansion of the covariance in the source on one torus

Paper `paper/phi44eps.tex`, lines 5565–5601 (Steps 4 and 5 of the proof of Theorem 15.3). `CloseTorus` collects what the comparison with the critical field gives at one length `r`. If `g_r (1+|h|)⁸ ≥ 1`, the bounds
of part (ii) of Definition 15.2 follow from `0 ≤ G_r(h) ≤ G_r`; otherwise the amplitude is bounded, and the bounds are those of Proposition 9.6 for the critical field.

* `CloseTorus.source_bounds`: part (ii) at one length, for all sources and all points of view.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GoodTori

variable {ε : ℝ} {g : ℝ≥0∞} {N : ℕ} [NeZero N] {lam r : ℝ}

/-! ### Translations -/

section Translation

private theorem law_translate (h : TorusField N) (a : TorusSite N) :
    (torusCutLaw N ε g lam r h).map (fun φ x => φ (x + a)) = torusCutLaw N ε g lam r fun x => h (x + a) := by
  refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) h).trans ?_
  have e : (torusMatrix N ε lam (torusCutKernel N ε r)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam (torusCutKernel N ε r) := by
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
  rw [e]
  rfl

private theorem fieldCov_translate (h : TorusField N) (a x y : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam r h) (x + a) (y + a) = fieldCov (torusCutLaw N ε g lam r fun z => h (z + a)) x y := by
  rw [← law_translate, fieldCov, fieldCov, covariance_map (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
    (by fun_prop : Measurable fun (φ : TorusField N) x => φ (x + a)).aemeasurable]
  rfl

private theorem cumulant_translate (a : TorusSite N) (x : Fin 4 → TorusSite N) :
    signedCumulant (torusCutLaw N ε g lam r 0) (fun i => x i + a) = signedCumulant (torusCutLaw N ε g lam r 0) x := by
  have h := law_translate (ε := ε) (g := g) (lam := lam) (r := r) (0 : TorusField N) a
  have h1 : (fun z => (0 : TorusField N) (z + a)) = 0 := rfl
  rw [h1] at h
  conv_rhs => rw [← h]
  exact (FreeLaws.signedCumulant_map _ (fun z : TorusSite N => z + a) x).symm

omit [NeZero N] in
private theorem amplitude_translate (h : TorusField N) (a : TorusSite N) : torusSourceAmplitude N ε r 0 (fun z => h (z + a)) = torusSourceAmplitude N ε r a h := by
  rw [torusSourceAmplitude, torusSourceAmplitude, amplitudeFrom, amplitudeFrom]
  refine (Equiv.addRight a).iSup_congr fun z => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sub_zero]

end Translation

/-! ### The two cases -/

/-- The arithmetic of the two cases: `q = g_r (1+a)⁸` is at least one or smaller than one. -/
private theorem two_cases {S₁ S₂ T p gr a u v w : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ gr) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h1 : S₁ ≤ u * p) (hT : T ≤ v * a ^ 2 * gr * p)
    (h12 : S₁ ≤ S₂ + T) (h21 : S₂ ≤ S₁ + T) (h2 : gr * (1 + a) ^ 8 < 1 → S₂ ≤ w * gr ^ 2 * p * (1 + a) ^ 16) :
    S₁ ≤ (u + v + w) * gr * p * (1 + a) ^ 8 ∧ S₂ ≤ (u + v + w) * gr ^ 2 * p * (1 + a) ^ 16 := by
  have hb : a ^ 2 ≤ (1 + a) ^ 8 := (pow_le_pow_left₀ ha (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  set q := gr * (1 + a) ^ 8 with hq
  have hq0 : 0 ≤ q := by positivity
  have hT' : T ≤ v * q * p := by
    refine hT.trans ?_
    calc v * a ^ 2 * gr * p ≤ v * (1 + a) ^ 8 * gr * p := by gcongr
      _ = _ := by rw [hq]; ring
  have e1 : (u + v + w) * gr * p * (1 + a) ^ 8 = (u + v + w) * q * p := by rw [hq]; ring
  have e2 : (u + v + w) * gr ^ 2 * p * (1 + a) ^ 16 = (u + v + w) * q ^ 2 * p := by rw [hq]; ring
  rw [e1, e2]
  have up : 0 ≤ u * q * p := by positivity
  have wp : 0 ≤ w * q * p := by positivity
  have up' : 0 ≤ u * q ^ 2 * p := by positivity
  have vp' : 0 ≤ v * q ^ 2 * p := by positivity
  have wp' : 0 ≤ w * q ^ 2 * p := by positivity
  rcases lt_or_ge q 1 with hlt | hge
  · have h3 : S₂ ≤ w * q ^ 2 * p := (h2 hlt).trans_eq (by rw [hq]; ring)
    have h4 : w * q ^ 2 * p ≤ w * q * p := by
      gcongr
      exact pow_le_of_le_one hq0 hlt.le two_ne_zero
    exact ⟨by linarith, by linarith⟩
  · have h3 : u * p ≤ u * q * p := by
      gcongr
      exact le_mul_of_one_le_right hu hge
    have hqq : q ≤ q ^ 2 := le_self_pow₀ hge two_ne_zero
    have h4 : u * q * p ≤ u * q ^ 2 * p := by gcongr
    have h5 : v * q * p ≤ v * q ^ 2 * p := by gcongr
    exact ⟨by linarith, by linarith⟩

/-- What the comparison with the critical field gives at one length `r`: `c` is the rate, `γ` a lower bound for `g_r`. -/
structure CloseTorus (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r c γ C₀ : ℝ) : Prop where
  eps : ε ∈ Set.Icc (0 : ℝ) (1 / 5)
  param : IsFerroParam g (-lam)
  critical : IsFerroParam g (-criticalMass ε g)
  one_le : 1 ≤ r
  c_pos : 0 < c
  C_nonneg : 0 ≤ C₀
  γ_pos : 0 < γ
  γ_le : γ ≤ runningCoupling ε g (criticalMass ε g) r
  coupling_le : runningCoupling ε g (criticalMass ε g) r ≤ 1
  tail : ∑ x : TorusSite N, Real.exp (c * torusNorm x / r) * twoPoint (torusCutLaw N ε g lam r 0) x ≤ C₀ * r ^ alphaExp ε
  nonneg : ∀ x : PinnedFamily Site 4, 0 ≤ signedCumulant (criticalCutLaw ε g r 0) x.1
  cumulant : (Summable fun x : PinnedFamily Site 4 => Real.exp (3 * c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1|) ∧
    ∑' x : PinnedFamily Site 4, Real.exp (3 * c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1| ≤
        runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ (3 + 2 * alphaExp ε)
  cumulant_critical : (Summable fun x : PinnedFamily Site 4 => Real.exp (3 * c * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1) ∧
    ∑' x : PinnedFamily Site 4, Real.exp (3 * c * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1 ≤
      C₀ * runningCoupling ε g (criticalMass ε g) r * r ^ (3 + 2 * alphaExp ε)
  source : ∀ h : TorusField N, torusSourceAmplitude N ε r 0 h ≤ γ⁻¹ → ∑ y : TorusSite N, Real.exp (c * torusNorm y / r) *
    |fieldCov (torusCutLaw N ε g lam r h) 0 y - fieldCov (criticalCutLaw ε g r (torusToField N h)) 0 (torusRep y)| ≤
      runningCoupling ε g (criticalMass ε g) r ^ 2 / 2 * r ^ alphaExp ε

/-- The bound of Proposition 9.6 for the second order, for the power `k` and the critical field. -/
@[expose] def CriticalExpansion (ε : ℝ) (g : ℝ≥0∞) (r : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ h : Field, IsSource h →
    (Summable fun y : Site => (1 + siteNorm (0 - y) / r) ^ k *
      |twoPoint (criticalCutLaw ε g r 0) (0 - y) - fieldCov (criticalCutLaw ε g r h) 0 y - covarianceFirstTerm ε g (criticalMass ε g) r h 0 y|) ∧
    ∑' y : Site, (1 + siteNorm (0 - y) / r) ^ k *
      |twoPoint (criticalCutLaw ε g r 0) (0 - y) - fieldCov (criticalCutLaw ε g r h) 0 y - covarianceFirstTerm ε g (criticalMass ε g) r h 0 y| ≤
        C * runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε * (1 + sourceAmplitude ε r (siteToSpace 0) h) ^ 16

section Bounds

variable {c γ C₀ : ℝ}

private theorem fieldCov_zero (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (y : TorusSite N) : fieldCov (torusCutLaw N ε g lam r 0) 0 y = twoPoint (torusCutLaw N ε g lam r 0) y := by
  rw [SourceTangent.fieldCov_zero_eq_pairMoment hgb, ← torusTop_eq hr, FiniteSet.torus_pairMoment_eq, sub_zero]

private theorem critical_even (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-criticalMass ε g)) (hr : 0 < r) (y : Site) :
    twoPoint (criticalCutLaw ε g r 0) (0 - y) = twoPoint (criticalCutLaw ε g r 0) y := by
  have hD : cutKernelTop ε (ENNReal.ofReal r) = cutKernel ε r := by simp [cutKernelTop, ENNReal.toReal_ofReal hr.le]
  have hJ := Sources.isInteractionKernel_cut hε (criticalMass ε g) (ENNReal.ofReal_pos.2 hr)
  rw [hD] at hJ
  have h1 := Sources.pairMoment_freeState_eq hg hJ y 0
  have h2 := Sources.pairMoment_freeState_eq hg hJ 0 y
  rw [sub_zero] at h2
  refine h1.symm.trans (Eq.trans ?_ h2)
  simp only [pairMoment, mul_comm]

/-- Part (ii), seen from the origin. -/
private theorem bounds_zero (H : CloseTorus N ε g lam r c γ C₀) (hG : ∑ y : TorusSite N, Real.exp (c * torusNorm y / r) *
      |twoPoint (torusCutLaw N ε g lam r 0) y - twoPoint (criticalCutLaw ε g r 0) (torusRep y)| ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 / 2 * r ^ alphaExp ε)
    {k : ℕ} {P C : ℝ} (hP : 0 ≤ P) (hPk : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k * Real.exp (-(c * t)) ≤ P) (hC : 0 ≤ C) (hcr : CriticalExpansion ε g r k C) (h : TorusField N) :
    let W : TorusSite N → ℝ := fun y => (1 + torusNorm y / r) ^ k
    let D : TorusSite N → ℝ := fun y => fieldCov (torusCutLaw N ε g lam r 0) 0 y - fieldCov (torusCutLaw N ε g lam r h) 0 y
    let T : TorusSite N → ℝ := fun y => 1 / 2 * ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![0, y, z, w] * h z * h w
    let K := P * C₀ + P * ((1 + c⁻¹) ^ 2 * (1 + C₀)) + (P + C + P * (1 + c⁻¹) ^ 2)
    ∑ y, W y * |D y| ≤ K * runningCoupling ε g (criticalMass ε g) r * r ^ alphaExp ε * (1 + torusSourceAmplitude N ε r 0 h) ^ 8 ∧
    ∑ y, W y * |D y - T y| ≤ K * runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε * (1 + torusSourceAmplitude N ε r 0 h) ^ 16 := by
  intro W D T K
  have hr0 : 0 < r := one_pos.trans_le H.one_le
  have hc := H.c_pos
  have hC0 := H.C_nonneg
  have hgr : 0 < runningCoupling ε g (criticalMass ε g) r := H.γ_pos.trans_le H.γ_le
  have hg1 := H.coupling_le
  have ha := torusSourceAmplitude_nonneg (ε := ε) hr0 0 h
  have hh := torusSource_le (ε := ε) hr0 h
  have hp : 0 ≤ r ^ alphaExp ε := Real.rpow_nonneg hr0.le _
  obtain ⟨c1, c2⟩ := H.cumulant
  obtain ⟨c3, c4⟩ := H.cumulant_critical
  set gr := runningCoupling ε g (criticalMass ε g) r with hgr_def
  set a := torusSourceAmplitude N ε r 0 h with ha_def
  set p := r ^ alphaExp ε with hp_def
  have hs (y : TorusSite N) : 0 ≤ torusNorm y / r := div_nonneg (FiniteSet.torusNorm_nonneg y) hr0.le
  have hW0 (y : TorusSite N) : 0 ≤ W y := pow_nonneg (add_nonneg zero_le_one (hs y)) k
  have hWE (y : TorusSite N) : W y ≤ P * Real.exp (c * torusNorm y / r) := by
    have h1 := mul_le_mul_of_nonneg_right (hPk _ (hs y)) (Real.exp_nonneg (c * (torusNorm y / r)))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← mul_div_assoc] at h1
  -- a sum with the weight `W` is at most `P` times the sum with the exponential weight
  have hsum (f : TorusSite N → ℝ) {B : ℝ} (hB : ∑ y, Real.exp (c * torusNorm y / r) * |f y| ≤ B) : ∑ y, W y * |f y| ≤ P * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hP)
    rw [mul_sum]
    exact sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (hWE y) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hD (y : TorusSite N) : D y = twoPoint (torusCutLaw N ε g lam r 0) y - fieldCov (torusCutLaw N ε g lam r h) 0 y := by
    simp only [D]
    rw [fieldCov_zero H.param hr0]
  have b1 : ∑ y, W y * |D y| ≤ P * C₀ * p := by
    rw [mul_assoc]
    refine hsum D ((sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)).trans H.tail)
    have h1 := torus_dominated H.eps H.param hr0 h y
    rw [hD, abs_of_nonneg (by linarith [h1.2])]
    linarith [h1.1]
  have b2 : ∑ y, W y * |T y| ≤ P * ((1 + c⁻¹) ^ 2 * (1 + C₀)) * a ^ 2 * gr * p := by
    refine (hsum T (firstTerm_le hr0 hc ha hh H.nonneg c1 c2 c3 c4)).trans ?_
    have h1 : gr ^ 2 + C₀ * gr ≤ (1 + C₀) * gr := by nlinarith
    calc _ ≤ P * ((1 + c⁻¹) ^ 2 * a ^ 2 * ((1 + C₀) * gr) * p) := by gcongr
      _ = _ := by ring
  have h12 : ∑ y, W y * |D y| ≤ ∑ y, W y * |D y - T y| + ∑ y, W y * |T y| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by simpa using abs_add_le (D y - T y) (T y)) (hW0 y)
  have h21 : ∑ y, W y * |D y - T y| ≤ ∑ y, W y * |D y| + ∑ y, W y * |T y| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub (D y) (T y)) (hW0 y)
  refine two_cases hp hgr.le ha (by positivity) (by positivity) (by positivity) b1 b2 h12 h21 fun hsmall => ?_
  -- the amplitude is bounded
  have hA : a ≤ γ⁻¹ := by
    have h1 : a ≤ (1 + a) ^ 8 := (by linarith : a ≤ 1 + a).trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← one_div, le_div_iff₀ H.γ_pos]
    nlinarith [mul_le_mul H.γ_le h1 ha hgr.le]
  have hsrc : IsSource (torusToField N h) := ⟨_, hasGrowth_torusToField H.eps.1 H.one_le hA⟩
  obtain ⟨s1, s2⟩ := hcr _ hsrc
  set Dc : Site → ℝ := fun y => twoPoint (criticalCutLaw ε g r 0) (0 - y) - fieldCov (criticalCutLaw ε g r (torusToField N h)) 0 y with hDc
  set Tc : Site → ℝ := covarianceFirstTerm ε g (criticalMass ε g) r (torusToField N h) 0 with hTc
  have b3 : ∑ y, W y * |D y - Dc (torusRep y)| ≤ P * (gr ^ 2 * p) := by
    refine hsum (fun y => D y - Dc (torusRep y)) ?_
    have h1 : ∀ y : TorusSite N, Real.exp (c * torusNorm y / r) * |D y - Dc (torusRep y)| ≤
        Real.exp (c * torusNorm y / r) * |twoPoint (torusCutLaw N ε g lam r 0) y - twoPoint (criticalCutLaw ε g r 0) (torusRep y)| +
        Real.exp (c * torusNorm y / r) * |fieldCov (torusCutLaw N ε g lam r h) 0 y - fieldCov (criticalCutLaw ε g r (torusToField N h)) 0 (torusRep y)| := fun y => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [hD, hDc]
      simp only
      rw [critical_even H.eps H.critical hr0, sub_sub_sub_comm]
      exact abs_sub _ _
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [sum_add_distrib]
    linarith [H.source h hA]
  have b4 : ∑ y : TorusSite N, W y * |Dc (torusRep y) - Tc (torusRep y)| ≤ C * gr ^ 2 * p * (1 + a) ^ 16 := by
    have h1 : ∑ y : TorusSite N, W y * |Dc (torusRep y) - Tc (torusRep y)| ≤ ∑' y : Site, (1 + siteNorm (0 - y) / r) ^ k * |Dc y - Tc y| := by
      have e (y : TorusSite N) : W y = (1 + siteNorm (0 - torusRep y) / r) ^ k := by
        have e1 : siteNorm (0 - torusRep y) = torusNorm y := by rw [siteNorm_sub, norm_sub_rev, ← siteNorm_sub, sub_zero, torusNorm]
        rw [e1]
      simp only [e]
      rw [← tsum_fintype (L := .unconditional _)]
      exact tsum_comp_le_tsum_of_inj s1 (fun y => mul_nonneg (pow_nonneg (add_nonneg zero_le_one (div_nonneg (FiniteSet.siteNorm_nonneg _) hr0.le)) k) (abs_nonneg _))
        FiniteSet.torusRep_injective
    refine (h1.trans s2).trans ?_
    have h2 := sourceAmplitude_torusToField_le (ε := ε) hr0 h
    have h3 : 0 ≤ sourceAmplitude ε r (siteToSpace 0) (torusToField N h) := amplitudeFrom_nonneg hr0 fun _ => norm_nonneg _
    gcongr
  have b5 : ∑ y, W y * |T y - Tc (torusRep y)| ≤ P * ((1 + c⁻¹) ^ 2 * a ^ 2 * gr ^ 2 * p) :=
    hsum (fun y => T y - Tc (torusRep y)) (firstTerm_sub_le hr0 hc ha hh c1 c2)
  have b6 : ∑ y, W y * |D y - T y| ≤ ∑ y, W y * |D y - Dc (torusRep y)| + ∑ y, W y * |Dc (torusRep y) - Tc (torusRep y)| + ∑ y, W y * |T y - Tc (torusRep y)| := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hW0 y)
    have h1 := abs_sub_le (D y) (Dc (torusRep y)) (T y)
    have h2 := abs_sub_le (Dc (torusRep y)) (Tc (torusRep y)) (T y)
    rw [abs_sub_comm (Tc (torusRep y))] at h2
    linarith
  have q1 : 1 ≤ (1 + a) ^ 16 := one_le_pow₀ (by linarith)
  have q2 : a ^ 2 ≤ (1 + a) ^ 16 := (pow_le_pow_left₀ ha (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have b7 : P * (gr ^ 2 * p) ≤ P * (gr ^ 2 * p) * (1 + a) ^ 16 := le_mul_of_one_le_right (by positivity) q1
  have b8 : P * ((1 + c⁻¹) ^ 2 * a ^ 2 * gr ^ 2 * p) ≤ P * ((1 + c⁻¹) ^ 2 * (1 + a) ^ 16 * gr ^ 2 * p) := by gcongr
  calc _ ≤ P * (gr ^ 2 * p) * (1 + a) ^ 16 + C * gr ^ 2 * p * (1 + a) ^ 16 + P * ((1 + c⁻¹) ^ 2 * (1 + a) ^ 16 * gr ^ 2 * p) := by linarith
    _ = _ := by ring

/-- **Part (ii) of Definition 15.2** at one length, for the constant `K` that depends on `k` through `P` and `C` only. -/
theorem CloseTorus.source_bounds (H : CloseTorus N ε g lam r c γ C₀) (hG : ∑ y : TorusSite N, Real.exp (c * torusNorm y / r) *
      |twoPoint (torusCutLaw N ε g lam r 0) y - twoPoint (criticalCutLaw ε g r 0) (torusRep y)| ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 / 2 * r ^ alphaExp ε)
    {k : ℕ} {P C : ℝ} (hP : 0 ≤ P) (hPk : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k * Real.exp (-(c * t)) ≤ P) (hC : 0 ≤ C) (hcr : CriticalExpansion ε g r k C) (h : TorusField N) (x : TorusSite N) :
    let K := P * C₀ + P * ((1 + c⁻¹) ^ 2 * (1 + C₀)) + (P + C + P * (1 + c⁻¹) ^ 2)
    ∑ y, (1 + torusNorm (x - y) / r) ^ k * |fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r h) x y| ≤
      K * runningCoupling ε g (criticalMass ε g) r * r ^ alphaExp ε * (1 + torusSourceAmplitude N ε r x h) ^ 8 ∧
    ∑ y, (1 + torusNorm (x - y) / r) ^ k * |fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r h) x y -
        1 / 2 * ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![x, y, z, w] * h z * h w| ≤
      K * runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε * (1 + torusSourceAmplitude N ε r x h) ^ 16 := by
  intro K
  have key := bounds_zero H hG hP hPk hC hcr fun z => h (z + x)
  simp only [amplitude_translate] at key
  have hn (y : TorusSite N) : torusNorm (x - (y + x)) = torusNorm y := by rw [sub_add_cancel_right, ObsSize.torusNorm_neg]
  have hc (h : TorusField N) (y : TorusSite N) : fieldCov (torusCutLaw N ε g lam r h) x (y + x) = fieldCov (torusCutLaw N ε g lam r fun z => h (z + x)) 0 y := by
    rw [← fieldCov_translate, zero_add]
  have h0 : (fun z => (0 : TorusField N) (z + x)) = 0 := rfl
  have hT (y : TorusSite N) : ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![x, y + x, z, w] * h z * h w =
      ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![0, y, z, w] * h (z + x) * h (w + x) := by
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun w _ => ?_
    simp only [Equiv.coe_addRight]
    rw [← cumulant_translate x ![0, y, z, w]]
    congr 4
    funext i
    fin_cases i <;> simp
  constructor
  · rw [← Equiv.sum_comp (Equiv.addRight x)]
    simp only [Equiv.coe_addRight, hn, hc, h0]
    exact key.1
  · rw [← Equiv.sum_comp (Equiv.addRight x)]
    simp only [Equiv.coe_addRight, hn, hc, h0, hT]
    exact key.2

end Bounds

end Phi44Eps.Proofs.GoodTori
