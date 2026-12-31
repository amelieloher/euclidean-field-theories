module

public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S1314.TwoGrad.Band
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.NormalizedNorm
import Phi44.Proofs.S1314.TwoGrad.ScaleBounds
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform gradient bound for the normalized response increment

Summing the increments one band at a time gives the square root
in (1 + k) in the setting of Lemma 14.4, lines 5228–5232.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem zero_wave_gradient_norm {L : ℕ} [NeZero L]
    (μ : Measure (TorusField L)) [IsProbabilityMeasure μ] :
    sqNormField μ (fun _ (x : TorusSite L) => waveCoeff 0 x) = 1 := by
  have hc : ∀ x : TorusSite L, waveCoeff 0 x = ((L : ℂ) ^ 2)⁻¹ := by
    intro x
    simp [waveCoeff, wavePhase]
  unfold sqNormField
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, ZMod.card, Finset.prod_const, lintegral_const, measure_univ, mul_one]
  have hL : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hp : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [← ofReal_norm, norm_inv, norm_pow, RCLike.norm_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hp _),
    ENNReal.ofReal_pow hp.le, ENNReal.ofReal_natCast]
  rw [← ENNReal.inv_pow, ← pow_mul]
  change ((L ^ 4 : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) ^ 4)⁻¹ = 1
  rw [Nat.cast_pow, ENNReal.mul_inv_cancel (pow_ne_zero _ hL) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top L))]

private theorem norm_bound_of_sq_le {V : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : V ≤ ENNReal.ofReal (B ^ 2)) : Real.sqrt V.toReal ≤ B := by
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h'
  exact (Real.sqrt_le_sqrt h').trans_eq (Real.sqrt_sq hB)

private theorem norm_normalized_increment {L : ℕ} [NeZero L]
    {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    (u v : TorusField L → TorusSite L → ℂ) (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ)
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    {a b gm B Cp : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) (hgm : 0 < gm)
    (hC : 0 < Cp) (hB : 0 < B) (ha₀ : a ≤ 1 + Cp) (_hb₀ : b ≤ 1 + Cp)
    (k : ℕ) (hinc : a - b ≤ (2 * k + 1 : ℝ) * B * gm ^ 2)
    (hdiff : sqNormField μ (fun φ i => u φ i - v φ i) ≤ ENNReal.ofReal (a - b))
    (hgrad : sqNormField μ (fun φ i => v φ i - waveCoeff 0 i) ≤ ENNReal.ofReal (b - 1)) :
    Real.sqrt (sqNormField μ (fun φ i => ((gm⁻¹ : ℝ) : ℂ) *
      (u φ i / (a : ℂ) - v φ i / (b : ℂ)))).toReal ≤
      Real.sqrt (2 * B * (2 + 4 * Cp * (1 + Cp))) * Real.sqrt (1 + k) := by
  let X : TorusField L → TorusSite L → ℂ := fun _ i => waveCoeff 0 i
  have hX (i) : MemLp (fun φ : TorusField L => X φ i) 2 μ := memLp_const _
  have hev : (fun φ i => v φ i) = fun φ i => (v φ i - X φ i) + X φ i := by
    funext φ i
    exact (sub_add_cancel _ _).symm
  have hvb : sqNormField μ v ≤ ENNReal.ofReal (2 * (1 + Cp)) := by
    calc
      _ = sqNormField μ (fun φ i => (v φ i - X φ i) + X φ i) := congrArg _ hev
      _ ≤ 2 * sqNormField μ (fun φ i => v φ i - X φ i) + 2 * sqNormField μ X :=
        sqNormField_add_le _ _ (fun i => (hv i).sub (hX i)) hX
      _ ≤ 2 * ENNReal.ofReal (b - 1) + 2 := by rw [zero_wave_gradient_norm, mul_one]; gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdiffm (i) : MemLp (fun φ => u φ i / (a : ℂ) - v φ i / (b : ℂ)) 2 μ := by
    simp only [div_eq_mul_inv]
    exact ((hu i).mul_const _).sub ((hv i).mul_const _)
  have hN := (sqNormField_normalized_sub_le u v hu hv ha hb hba).trans
    (add_le_add (by gcongr) (by gcongr) :
      2 * sqNormField μ (fun φ i => u φ i - v φ i) + ENNReal.ofReal (2 * (a - b) ^ 2) * sqNormField μ v ≤
        2 * ENNReal.ofReal (a - b) + ENNReal.ofReal (2 * (a - b) ^ 2) * ENNReal.ofReal (2 * (1 + Cp)))
  have hsc := sqNormField_const_mul (μ := μ) ((gm⁻¹ : ℝ) : ℂ) _ hdiffm
  rw [hsc]
  have hA : 0 ≤ a - b := sub_nonneg.mpr hba
  have htarget :
      sqNormField μ (fun φ i => u φ i / (a : ℂ) - v φ i / (b : ℂ)) ≤
      ENNReal.ofReal ((a - b) * (2 + 4 * Cp * (1 + Cp))) := by
    refine hN.trans ?_
    have he (n : ℝ) (hn : 0 ≤ n) : (2 : ℝ≥0∞) * ENNReal.ofReal n = ENNReal.ofReal (2 * n) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [he _ hA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_right (show a - b ≤ Cp by linarith) hA
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 4 * (1 + Cp) by positivity)]
  have he : ‖((gm⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (gm⁻¹ ^ 2) := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hgm.le)]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgm.le)]
  rw [he]
  have hb' : (a - b) * (2 + 4 * Cp * (1 + Cp)) * gm⁻¹ ^ 2 ≤
      2 * B * (2 + 4 * Cp * (1 + Cp)) * (1 + k) := by
    have hm : (a - b) * gm⁻¹ ^ 2 ≤ (2 * k + 1 : ℝ) * B := by
      have hh := mul_le_mul_of_nonneg_right hinc (sq_nonneg gm⁻¹)
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hgm.ne', one_pow, mul_one] at hh
    calc
      _ = ((a - b) * gm⁻¹ ^ 2) * (2 + 4 * Cp * (1 + Cp)) := by ring
      _ ≤ ((2 * k + 1 : ℝ) * B) * (2 + 4 * Cp * (1 + Cp)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := by
        have hK : (2 * (k : ℝ) + 1) ≤ 2 * (1 + k) := by linarith
        have hh := mul_le_mul_of_nonneg_right hK (show 0 ≤ B * (2 + 4 * Cp * (1 + Cp)) by positivity)
        linarith only [hh]
  apply norm_bound_of_sq_le (by positivity)
  calc
    _ ≤ ENNReal.ofReal (gm⁻¹ ^ 2) * ENNReal.ofReal ((a - b) * (2 + 4 * Cp * (1 + Cp))) :=
      by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      exact ENNReal.ofReal_le_ofReal hb'

/-- The uniform estimate (5152), with both denominator bounds. -/
public theorem response_gradient_bound (hUp : ResponseUpToWavelength.Stmt)
    (hComp : ResponseComparison.Stmt) (hTune : TunedMass.Stmt) (hExports : FlowExports.Stmt)
    (hLaw : LevelLawChain.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ m ≤ M, ∀ k : ℕ, 4 * k ≤ m →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
        let μ := T.gibbs M
        let r := D.ell (m - 2 * k)
        let a := responseCoeff μ (wave 0) (Z R)
        let a' := responseCoeff μ (wave 0) (Z r)
        0 < T.coup M m ∧ 1 ≤ a ∧ 1 ≤ a' ∧
          Real.sqrt (sqNormField μ (fun φ x => (((T.coup M m)⁻¹ : ℝ) : ℂ) *
            (G R φ x / (a : ℂ) - G r φ x / (a' : ℂ)))).toReal ≤ C * Real.sqrt (1 + k) := by
  have hbₛ : TunedSetup.Eventually fun D => 3 ≤ D.b := by
    unfold TunedSetup.Eventually
    refine Eventually.of_forall fun _ => ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
    exact fun _ _ => Eventually.of_forall fun _ _ _ _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => hb
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hbₛ
    (MobilityAux.tunedEventually_and (tuned_inputs hTune hExports)
      (MobilityAux.tunedEventually_and hUp hComp)))
  intro D hData
  obtain ⟨hb₃, ⟨c, hc, Ct, hCt, _, _, hTune⟩, ⟨Cu, hCu, hUp⟩, _, _, hComp⟩ := hData
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  have hb₀ : (0 : ℝ) < D.b := zero_lt_one.trans hb
  let B := ((D.b : ℝ) ^ 2 - 1) * (Cu * (2 * Ct / c)) ^ 2
  have hB : 0 < B := by
    have hh : (1 : ℝ) < (D.b : ℝ) ^ 2 := one_lt_pow₀ hb (by decide)
    exact mul_pos (sub_pos.mpr hh) (sq_pos_of_pos (by positivity))
  refine ⟨Real.sqrt (2 * B * (2 + 4 * Cu * (1 + Cu))), by positivity, ?_⟩
  filter_upwards [hTune, hUp, hComp, Ioo_mem_nhdsGT zero_lt_one] with g hTune hUp hComp hg₁
  intro hg T M hM m hm k hkm A Z G hResp R hR
  let μ := T.gibbs M
  let a (r : ℝ) := responseCoeff μ (wave 0) (Z r)
  let W (r : ℝ) := nonlinearResponse μ (wave 0) (Z r)
  let n₀ := m - 2 * k
  let gm := T.coup M m
  have hCoups := (hTune T M hM).1
  have hgm : 0 < gm := (div_pos hc (by positivity)).trans_le (hCoups m hm).1
  have hR₀ : 0 < R := (pow_pos hb₀ m).trans_le hR.1
  have hr₀ : 0 < D.ell n₀ := pow_pos hb₀ _
  have hμ : IsProbabilityMeasure μ := (hLaw D.b D.Q M (T.lam M) g hg).1.isProbabilityMeasure
  have hmono : Monotone D.ell := pow_right_mono₀ hb.le
  have hcomp (r s : ℝ) (hs : 0 < s) (hsr : s ≤ r) :=
    hComp T M hM 0 A Z G hResp r s hs hsr
  have hup (n : ℕ) (hn : n ≤ M) :
      ∀ r ∈ Set.Icc (D.ell n) (D.ell (n + 1)),
        sqNorm μ (W r) ≤ ENNReal.ofReal ((Cu * T.coup M n * r) ^ 2) ∧ a r ≤ 1 + Cu * g := by
    have ho : omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) = 0 := by
      simp [omegaSymbol, torusMomentum]
    have hω : omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) ≤ (D.ell n ^ 2)⁻¹ := by
      rw [ho]
      positivity
    exact (hUp T M hM n hn 0 hω A Z G hResp).2.1
  have hband (n : ℕ) : D.ell n ∈ Set.Icc (D.ell n) (D.ell (n + 1)) :=
    ⟨le_rfl, hmono (Nat.le_succ _)⟩
  have hinc (n : ℕ) (hn₀ : n₀ ≤ n) (hn : n ≤ m) (r : ℝ)
      (hr : r ∈ Set.Icc (D.ell n) (D.ell (n + 1))) :
      a r - a (D.ell n) ≤ B * gm ^ 2 := by
    have hn' := hn.trans hm
    have hgn : 0 ≤ T.coup M n := (div_nonneg hc.le (by positivity)).trans (hCoups n hn').1
    have hcle := coupling_compare_of_two_le hc hCt.le hg
      (show m ≤ 2 * n by dsimp [n₀] at hn₀; omega) (hCoups m hm).1 (hCoups n hn').2
    have hr' : r ≤ (D.b : ℝ) * D.ell n := by
      simpa only [TunedSetup.ell, pow_succ, mul_comm (D.b : ℝ)] using hr.2
    have hl := band_increment_le (pow_pos hb₀ n) hr.1 hr' (hup n hn' _ (hband n)).1
      (hcomp r _ (pow_pos hb₀ n) hr.1).2.2.2.2.1
    refine hl.trans ?_
    dsimp only [B]
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (one_le_pow₀ hb.le))
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcle hCu.le
  have hsum : a R - a (D.ell n₀) ≤ (2 * k + 1 : ℝ) * B * gm ^ 2 := by
    rw [mul_assoc]
    have hn : n₀ + 2 * k = m := Nat.sub_add_cancel (by omega)
    rw [← show ((2 * k : ℕ) : ℝ) = 2 * k by push_cast; rfl]
    apply sum_band_increments (a := fun n => a (D.ell n)) n₀ (2 * k)
    · intro l hl
      exact hinc (n₀ + l) (by omega) (by omega) _ ⟨hmono (Nat.le_succ _), le_rfl⟩
    · rw [hn]
      exact hinc m (by omega) le_rfl R hR
  have hRr : D.ell n₀ ≤ R := (hmono (Nat.sub_le ..)).trans hR.1
  have hmain := hcomp R (D.ell n₀) hr₀ hRr
  have hsub := hcomp (D.ell n₀) (D.ell n₀) hr₀ le_rfl
  have ha : 1 ≤ a R := hmain.2.2.2.2.2.1
  have har : 1 ≤ a (D.ell n₀) := hsub.2.2.2.2.2.1
  refine ⟨hgm, ha, har, ?_⟩
  have hg₁' : g ≤ 1 := hg₁.2.le
  apply norm_normalized_increment _ _ (hResp R hR₀).2.1.2.1
    (hResp (D.ell n₀) hr₀).2.1.2.1 ha har hmain.2.2.2.1 hgm hCu hB
    ((hup m hm R hR).2.trans (by nlinarith only [mul_le_mul_of_nonneg_left hg₁' hCu.le]))
    ((hup n₀ ((Nat.sub_le ..).trans hm) _ (hband n₀)).2.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hg₁' hCu.le]))
    k hsum hmain.2.2.1 hsub.2.2.2.2.2.2.1

end Phi44.Proofs.TwoGrad
