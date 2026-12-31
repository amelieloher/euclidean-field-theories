module

public import Phi44Eps.Proofs.S10.LateLaw.Sums
public import Phi44Eps.Statements.S10.Comparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Phi44Eps.Proofs.S10.LateLaw.Bounds
import Phi44Eps.Proofs.S10.LateLaw.Evolution
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Proof
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.CouplingSize.Flow
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Phi44Eps.Proofs.S9.Derivatives.Norms

/-!
# Lemma 10.4, One late law

Paper `paper/phi44eps.tex`, lines 3432–3444 and 3656–3667. From the length `R_g'` on the coupling is of order `ε` (Lemma 8.5). So Lemma 7.11 and Theorem 9.10 bound the profile, the cumulants and the derivatives of `log Z`, and
the gap in the evolution of `E_{4,R}` on `[R_g',R]` with `R ≥ ε⁻² R_g'` gives `‖E_{4,R}‖ ≤ Cε²`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LateFixed

open Present

/-! ### The late lengths -/

/-- The number `log(1/ε) + log₊(ε/min(g,1))` of (e.Rg). -/
private noncomputable def lateExponent (ε : ℝ) (g : ℝ≥0∞) : ℝ := Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)

private theorem exp_neg_le_min {ε : ℝ} (hε : 0 < ε) {g : ℝ≥0∞} (hg : 0 < g) : Real.exp (-lateExponent ε g) ≤ (min g 1).toReal := by
  have hm := CouplingSize.min_toReal_pos hg
  have h1 : Real.log (ε / (min g 1).toReal) ≤ Real.posLog (ε / (min g 1).toReal) := le_max_right _ _
  have h2 : -lateExponent ε g ≤ Real.log (min g 1).toReal := by
    rw [Real.log_div hε.ne' hm.ne'] at h1
    rw [lateExponent, one_div, Real.log_inv]
    linarith only [h1]
  exact (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log hm)

private theorem one_le_log_inv {ε : ℝ} (hε : 0 < ε) (h : ε ≤ 1 / 4) : 1 ≤ Real.log (1 / ε) := by
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hε]
  have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp 1 * ε ≤ 4 * (1 / 4) := mul_le_mul h1.le h hε.le (by norm_num)
  linarith only [h2]

/-- The numbers of (e.crit.ginv) at the lengths from `R_g'` on. -/
private theorem at_late {ε Rstar S : ℝ} {g : ℝ≥0∞} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hg : 0 < g) (hR : 0 < Rstar) (hS : earlyLateLength Rstar ε g ≤ S) :
    Rstar ≤ S ∧ Real.exp (-(ε * Real.log (S / Rstar))) / (min g 1).toReal ≤ 1 ∧ 1 / (1 + Real.log (S / Rstar)) ≤ ε := by
  have hL := one_le_log_inv hε hε4
  have hΛ : Real.log (1 / ε) ≤ lateExponent ε g := le_add_of_nonneg_right Real.posLog_nonneg
  replace hS : Rstar * Real.exp (1 / ε * lateExponent ε g) ≤ S := (lateLengthWith_mono (C := 1) (C' := 2) g one_le_two hR.le hε (by linarith only [hε4])).trans hS
  have hS0 : 0 < S := (by positivity : 0 < Rstar * Real.exp (1 / ε * lateExponent ε g)).trans_le hS
  have hT : 1 / ε * lateExponent ε g ≤ Real.log (S / Rstar) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hR, mul_comm]
    exact hS
  have hT' : lateExponent ε g ≤ ε * Real.log (S / Rstar) := by
    calc lateExponent ε g = ε * (1 / ε * lateExponent ε g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hε.le
  generalize hTT : Real.log (S / Rstar) = T at *
  have hT0 : 0 ≤ T := by
    by_contra h
    have := mul_neg_of_pos_of_neg hε (not_le.1 h)
    linarith only [this, hT', hΛ, hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hTT] at hT0
    exact (one_le_div hR).1 (by by_contra h; exact absurd (Real.log_neg (by positivity) (not_le.1 h)) (not_lt.2 hT0))
  · rw [div_le_one (CouplingSize.min_toReal_pos hg)]
    exact (Real.exp_le_exp.2 (neg_le_neg hT')).trans (exp_neg_le_min hε hg)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hT', hΛ, hL, hε]

/-- **The coupling is of order `ε` from `R_g'` on** (Lemma 8.5). The lower constant depends on `R_*`. -/
private theorem exists_coupling : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ c > (0 : ℝ), ∃ B : ℝ, 1 ≤ B ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ S : ℝ, earlyLateLength K.Rstar ε g ≤ S → WeakOn K ε g lam (Set.Icc K.Rstar S) →
      K.Rstar ≤ S ∧ c * ε ≤ runningCoupling ε g lam S ∧ runningCoupling ε g lam S ≤ B * ε := by
  filter_upwards [couplingSize] with Cw ⟨_, _, C, h⟩
  refine (h.and (forStaticConstants_bounds Cw (δ₀ := 1) one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ ⟨⟨CR, ε₀, hε₀, H⟩, _, _, hK⟩ => ?_
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  refine ⟨(|CR| + |C| + 1)⁻¹, by positivity, |C| + 1, le_add_of_nonneg_left (abs_nonneg C), min ε₀ (1 / 4), by positivity, fun ε h0 hε g lam hf S hS hw => ?_⟩
  obtain ⟨e1, e2⟩ := lt_min_iff.1 hε
  obtain ⟨hKS, hE, hT⟩ := at_late h0 e2.le hf.1 hK0 hS
  obtain ⟨hγ, -, hup, hγ'⟩ := H ε h0.le e1 g lam hf S hKS hw
  have hT0 : 0 ≤ Real.log (S / K.Rstar) := Real.log_nonneg ((one_le_div hK0).2 hKS)
  have hG0 := inverseCouplingGrowth_nonneg h0.le hT0
  have hG := CouplingSize.growth_le (T := Real.log (S / K.Rstar)) h0
  have hE0 : 0 ≤ Real.exp (-(ε * Real.log (S / K.Rstar))) / (min g 1).toReal := div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have h1ε : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith only [e2]
  refine ⟨hKS, ?_, ?_⟩
  · have h1 : (runningCoupling ε g lam S)⁻¹ ≤ (|CR| + |C| + 1) * (1 / ε) := by
      calc _ ≤ _ := hup
        _ ≤ |CR| * 1 + |C| * (1 / ε) := add_le_add
            ((mul_le_mul_of_nonneg_right (le_abs_self _) hE0).trans (mul_le_mul_of_nonneg_left hE (abs_nonneg _)))
            ((mul_le_mul_of_nonneg_right (le_abs_self _) hG0).trans (mul_le_mul_of_nonneg_left hG (abs_nonneg _)))
        _ ≤ _ := by nlinarith [abs_nonneg CR, abs_nonneg C, mul_le_mul_of_nonneg_left h1ε (abs_nonneg CR)]
    have h2 := (inv_le_comm₀ hγ (by positivity)).1 h1
    refine le_trans (le_of_eq ?_) h2
    rw [mul_inv, one_div, inv_inv]
  · rw [max_eq_left hT] at hγ'
    exact hγ'.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) h0.le)

/-! ### All bounds at a late length -/

/-- The bounds of Lemma 10.4 at the length `R`, without the critical law, and the bounds that the distance of two laws needs. -/
structure LateBounds (c C ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  one_le : 1 ≤ R
  param : IsFlowParam ε g lam
  finite : cutSusceptibility ε g lam R < ⊤
  mass : |runningMass ε g lam R - 1| ≤ 1
  coupling_ge : c * ε ≤ runningCoupling ε g lam R
  coupling_le : runningCoupling ε g lam R ≤ C * ε
  profile : displacementNormOne (runningProfile ε g lam R) ≤ ENNReal.ofReal C
  shape : ∀ n ∈ Set.Icc 2 4, configNormOne (runningShape ε g lam R n) ≤ ENNReal.ofReal (C * ε ^ (n - 1))
  quartic : configNorm (latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)) ≤ ENNReal.ofReal (C * ε ^ 2)
  sextic : configNorm (latticeMeasure R (sexticRemainder ε g lam R)) ≤ ENNReal.ofReal (C * ε ^ 2)
  jet_low : ∀ l ∈ Set.Icc 1 2, jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal C
  jet_high : ∀ l ∈ Set.Icc 3 8, jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal (C * ε ^ ((l + 1) / 2 - 1))

private theorem mul_ofReal_le {K : ℝ≥0∞} (hK : K ≠ ⊤) {a b T : ℝ} (h : K.toReal * a ≤ T * b) : K * ENNReal.ofReal a ≤ ENNReal.ofReal (T * b) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hK]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h

theorem exists_lateBounds : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ c > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, WeakOn K ε g lam (Set.Icc K.Rstar R) → ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g ≤ R →
      earlyLateLength K.Rstar ε g ≤ R ∧ LateBounds c C ε g lam R := by
  obtain ⟨θ, hθ0, hθ1, hθ2, -⟩ := boundsByCoupling
  have hθ : SmallLoops θ := ⟨hθ1, hθ2⟩
  filter_upwards [exists_coupling, runningWNorms] with Cw h1 ⟨J, h2⟩
  refine ((h1.and h2).and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => θ) (fun _ _ => hθ0) fun _ _ => 1)).mono
    fun K _ ⟨⟨⟨c, hc, B, hB, ε₁, hε₁, H1⟩, ε₂, hε₂, H2⟩, ⟨hδ0, hδ⟩, ⟨hgw0, hgw⟩, hK⟩ => ?_
  obtain ⟨S, hS, hsize⟩ := exists_sizes hθ hK
  obtain ⟨D, hD, hgap⟩ := exists_quartic_gap hθ hK
  obtain ⟨N, hN, hnorm⟩ := exists_configNorm_lattice 6 (by norm_num)
  have hB0 : 0 < B := one_pos.trans_le hB
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  have hN0 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  set T : ℝ := B + S.toReal * B ^ 3 + D.toReal * (B + B ^ 2) + N.toReal * S.toReal * B ^ 2 + |J| * B ^ 3 with hT
  have t1 : 0 ≤ S.toReal * B ^ 3 := by positivity
  have t2 : 0 ≤ D.toReal * (B + B ^ 2) := by positivity
  have t3 : 0 ≤ N.toReal * S.toReal * B ^ 2 := by positivity
  have t4 : 0 ≤ |J| * B ^ 3 := by positivity
  have hpow (k : ℕ) (hk : k ≤ 3) : B ^ k ≤ B ^ 3 := pow_le_pow_right₀ hB hk
  refine ⟨c, hc, T, by positivity, min (min ε₁ ε₂) (1 / 10), by positivity, fun ε h0 hε g lam hf R hw hR => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hε
  have hp : IsFlowParam ε g lam := ⟨h0.le, e3.le, hf⟩
  set R₀ := earlyLateLength K.Rstar ε g with hR₀
  have hR00 : 0 < R₀ := mul_pos (one_pos.trans_le hK) (Real.exp_pos _)
  have h2 : 1 ≤ ε ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 (by linarith) (by norm_num)
  have hR0R : R₀ ≤ R := (le_mul_of_one_le_left hR00.le h2).trans hR
  have hlate {r : ℝ} (hr : r ∈ Set.Icc R₀ R) := H1 ε h0 e1 g lam hf r hr.1 (hw.mono (Set.Icc_subset_Icc_right hr.2))
  have hKR0 : K.Rstar ≤ R₀ := (hlate ⟨le_rfl, hR0R⟩).1
  obtain ⟨hKR, hlow, hup⟩ := hlate ⟨hR0R, le_rfl⟩
  have hRR : R ∈ Set.Icc K.Rstar R := ⟨hKR, le_rfl⟩
  have hh : InRange θ K.Rstar ε g lam R := ⟨hp, fun r hr => ⟨(hw r hr).chi_lt_top, (hw r hr).mass.trans hδ⟩, fun r hr => (hw r hr).coupling.trans hgw⟩
  have hs := hsize hh R hRR
  have hpos : 0 < R := hR00.trans_le hR0R
  have hG : ENNReal.ofReal (runningCoupling ε g lam R) ≤ ENNReal.ofReal (B * ε) := ENNReal.ofReal_le_ofReal hup
  have hGk (k : ℕ) : ENNReal.ofReal (runningCoupling ε g lam R) ^ k ≤ ENNReal.ofReal ((B * ε) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity)]
    gcongr
  have hγ0 : 0 ≤ runningCoupling ε g lam R := (by positivity : 0 ≤ c * ε).trans hlow
  obtain ⟨j1, j2⟩ := H2 ε h0.le e2 g lam hf R hKR hw
  refine ⟨hR0R, hK.trans hKR, hp, (hw R hRR).chi_lt_top, ((hw R hRR).mass.trans hδ).trans (by norm_num), hlow, hup.trans (mul_le_mul_of_nonneg_right (by linarith) h0.le), ?_, fun n hn => ?_, ?_, ?_, fun l hl => ?_,
    fun l hl => ?_⟩
  · have h3 : displacementNormOne (runningProfile ε g lam R) = siteSum R (profileWeight ε g lam R) := by
      rw [displacementNormOne, lintegral_runningProfile, siteSum]
      have hP := (shapeSeries ε g lam R hp hpos (hw R hRR).chi_lt_top).profile.1
      exact tsum_congr fun x => by rw [abs_of_nonneg (hP x)]; rfl
    rw [h3]
    refine hs.profile.trans ((ENNReal.ofReal_toReal hS).symm.le.trans (ENNReal.ofReal_le_ofReal ?_))
    have := le_mul_of_one_le_right hS0 hB3
    linarith
  · have hn1 : 2 ≤ n := hn.1
    have h3 : configNormOne (runningShape ε g lam R n) = shapeSum R (shapeWeight ε g lam R : (Fin (2 * n) → Site) → ℝ) := by
      rw [configNormOne, lintegral_runningShape, shapeSum]
      refine tsum_congr fun x => ?_
      rw [abs_of_nonneg (shapeWeight_nonneg hp hpos (one_le_two.trans hn1) (Fintype.card_fin _) _), shapeSize, KernelNorm.weight_eq]
    rw [h3]
    refine (hs.shape n hn1 hn.2).trans ((mul_le_mul' le_rfl (hGk _)).trans (mul_ofReal_le hS ?_))
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn4 : n ≤ 4 := hn.2
    have := mul_le_mul_of_nonneg_left (hpow (n - 1) (by omega)) hS0
    linarith
  · refine (hgap hh R₀ R (B * ε) hKR0 hR0R le_rfl fun r hr => (hlate hr).2.2).trans ?_
    have h3 : (R / R₀) ^ (-(1 / 2) : ℝ) ≤ ε := by
      have h4 : ε ^ (-2 : ℝ) ≤ R / R₀ := (le_div_iff₀ hR00).2 hR
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul h0.le]
      norm_num
    have h4 : ENNReal.ofReal ((R / R₀) ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (B * ε) + ENNReal.ofReal (B * ε) ^ 2 ≤ ENNReal.ofReal ((B + B ^ 2) * ε ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ B * ε)
      nlinarith
    refine (mul_le_mul' le_rfl h4).trans (mul_ofReal_le hD ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h3 := hs.sextic
    refine (hnorm R _ (ne_top_of_le_ne_top (by finiteness) h3)).trans ?_
    refine (mul_le_mul' le_rfl (h3.trans (mul_le_mul' le_rfl (hGk 2)))).trans ?_
    rw [← mul_assoc]
    refine mul_ofReal_le (by finiteness) ?_
    rw [ENNReal.toReal_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (j1 l hl).trans (ENNReal.ofReal_le_ofReal ?_)
    have := le_mul_of_one_le_right (abs_nonneg J) hB3
    have := le_abs_self J
    linarith
  · have hl1 : l ≤ 8 := hl.2
    refine (j2 l ⟨hl.1, by omega⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : runningCoupling ε g lam R ^ ((l + 1) / 2 - 1) ≤ B ^ 3 * ε ^ ((l + 1) / 2 - 1) := by
      refine (pow_le_pow_left₀ hγ0 hup _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hpow _ (by omega)) (by positivity)
    calc _ ≤ |J| * (B ^ 3 * ε ^ ((l + 1) / 2 - 1)) := mul_le_mul (le_abs_self J) h3 (pow_nonneg hγ0 _) (abs_nonneg J)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LateFixed

open LateFixed

/-- **Lemma 10.4, One late law** (`l.fix.late`, line 3432). -/
theorem lateLaw : Phi44Eps.LateLaw.Stmt := by
  filter_upwards [exists_lateBounds, lateCoupling] with Cw h1 ⟨A, h2⟩
  refine (h1.and h2).mono fun K _ ⟨⟨c, hc, C, hC, ε₁, hε₁, H1⟩, ε₂, hε₂, H2⟩ => ?_
  set b : ℝ := 9 / (2 * Real.pi ^ 2) with hb
  have hb0 : 0 < b := by positivity
  set T : ℝ := C + |A| + (|A| * C + b * |A|) with hT
  have t1 : 0 ≤ |A| := abs_nonneg A
  have t2 : 0 ≤ |A| * C + b * |A| := by positivity
  refine ⟨c, hc, T, min ε₁ ε₂, by positivity, fun ε h0 hε g lam hf R₁ hw R hR hR₁ => ?_⟩
  obtain ⟨e1, e2⟩ := lt_min_iff.1 hε
  have hw' : WeakOn K ε g lam (Set.Icc K.Rstar R) := hw.mono fun r hr => ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR₁⟩
  obtain ⟨hlate, H⟩ := H1 ε h0 e1 g lam hf R hw' hR
  have hCT : C ≤ T := by linarith
  have hle {a : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal (C * a) ≤ ENNReal.ofReal (T * a) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCT ha)
  refine ⟨⟨H.coupling_ge, H.coupling_le.trans (mul_le_mul_of_nonneg_right hCT h0.le)⟩, H.profile.trans (ENNReal.ofReal_le_ofReal hCT), fun n hn => (H.shape n hn).trans (hle (by positivity)),
    H.quartic.trans (hle (by positivity)), fun l hl => (H.jet_low l hl).trans (ENNReal.ofReal_le_ofReal hCT), fun l hl => (H.jet_high l hl).trans (hle (by positivity)), fun hlam => ?_⟩
  obtain ⟨hβ, hg⟩ := (H2 ε h0 e2 g hf.1).2 R hlate
  rw [← hlam] at hβ hg
  have h3 : |runningCoupling ε g lam R - 2 * Real.pi ^ 2 / 9 * ε| ≤ |A| * ε ^ 2 := hg.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
  refine ⟨h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  have h4 : b * (2 * Real.pi ^ 2 / 9) = 1 := by
    rw [hb]
    field_simp
  have h5 : runningBeta ε g lam R * runningCoupling ε g lam R - ε = (runningBeta ε g lam R - b) * runningCoupling ε g lam R + b * (runningCoupling ε g lam R - 2 * Real.pi ^ 2 / 9 * ε) := by
    linear_combination ε * h4
  have hg0 : 0 ≤ runningCoupling ε g lam R := (by positivity : 0 ≤ c * ε).trans H.coupling_ge
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_pos hb0]
  have h6 : |runningBeta ε g lam R - b| * runningCoupling ε g lam R ≤ |A| * ε * (C * ε) := mul_le_mul (hβ.trans (mul_le_mul_of_nonneg_right (le_abs_self A) h0.le)) H.coupling_le hg0 (by positivity)
  have h7 := mul_le_mul_of_nonneg_left h3 hb0.le
  calc _ ≤ |A| * ε * (C * ε) + b * (|A| * ε ^ 2) := add_le_add h6 h7
    _ = (|A| * C + b * |A|) * ε ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Phi44Eps.Proofs
