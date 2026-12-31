module

public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Small
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The norms of the derivatives of `log Z_R`

Paper `paper/phi44eps.tex`, lines 3087–3113. If `q` is a unit test at `p`, then `q^R` is a unit probe at `R p`, and `|h^R|_{R,Rp} ≤ [h]_p`. So Propositions 9.3 and 9.4, with the power `N = 432` of the diameter, bound the integrand
of (e.src.norm) by `(1 + diam a)^{-32}`, which is integrable over `a₂, …, a_ℓ` for `ℓ ≤ 9`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Derivatives

/-! ### The weight is integrable -/

private theorem sigmaFinite_pin {l : ℕ} (i : Fin l) : SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by
  split <;> infer_instance

private theorem inv_one_add_diam_le {k : ℕ} (hk : k ≤ 8) {a : Fin (k + 1) → Space} (h0 : a 0 = 0) :
    ((1 + configDiam a) ^ 32)⁻¹ ≤ ∏ i, (1 + ‖a i‖) ^ (-(4 : ℝ)) := by
  have hd := configDiam_nonneg a
  have h1 (i : Fin (k + 1)) : ((1 + configDiam a) ^ 4)⁻¹ ≤ (1 + ‖a i‖) ^ (-(4 : ℝ)) := by
    have h2 := norm_sub_le_configDiam a i 0
    rw [h0, sub_zero] at h2
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  rw [Fin.prod_univ_succ, h0, norm_zero, add_zero, Real.one_rpow, one_mul]
  calc ((1 + configDiam a) ^ 32)⁻¹ ≤ ((1 + configDiam a) ^ (4 * k))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    _ = ∏ _i : Fin k, ((1 + configDiam a) ^ 4)⁻¹ := by rw [prod_const, card_univ, Fintype.card_fin, inv_pow, pow_mul]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1 i.succ

/-- `∫ (1 + diam a)^{-32} da₂ ⋯ da_ℓ < ∞` for `ℓ ≤ 9`. -/
private theorem lintegral_diam_lt_top {k : ℕ} (hk : k ≤ 8) : ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 32)⁻¹ ∂pinnedVolume (k + 1) < ⊤ := by
  have := fun i : Fin (k + 1) => sigmaFinite_pin i
  have hint : Integrable (fun a : Fin (k + 1) → Space => ∏ i, (1 + ‖a i‖) ^ (-(4 : ℝ))) (pinnedVolume (k + 1)) := by
    refine Integrable.fintype_prod (f := fun (_ : Fin (k + 1)) (z : Space) => (1 + ‖z‖) ^ (-(4 : ℝ))) fun i => ?_
    split_ifs
    · exact integrable_dirac (by simp)
    · exact integrable_one_add_norm (by simp; norm_num)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
  have h0 : ∀ᵐ a ∂pinnedVolume (k + 1), a 0 = 0 := by
    have h1 : ∀ᵐ z ∂(if (0 : Fin (k + 1)).val = 0 then Measure.dirac (0 : Space) else volume), z = 0 := by
      simp only [Fin.val_zero, ite_true]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact (Measure.tendsto_eval_ae_ae (μ := fun i : Fin (k + 1) => if i.val = 0 then Measure.dirac (0 : Space) else volume) (i := 0)).eventually h1
  filter_upwards [h0] with a ha
  exact ENNReal.ofReal_le_ofReal (inv_one_add_diam_le hk ha)

/-! ### Unit tests and unit probes -/

variable {ε R : ℝ}

private theorem coordDeriv_zero (h : Space → ℝ) (z : Space) (i : Fin 0 → Fin 3) : coordDeriv i h z = h z := by
  rw [coordDeriv, iteratedFDeriv_zero_apply]

private theorem scaled_sub (hR : 0 < R) (z : Site) (p : Space) : ‖siteToSpace z - R • p‖ = R * ‖scaledSite R z - p‖ := by
  have h : siteToSpace z - R • p = R • (scaledSite R z - p) := by rw [scaledSite, smul_sub, smul_inv_smul₀ hR.ne']
  rw [h, norm_smul, Real.norm_of_nonneg hR.le]

private theorem unitSource_probe (hR : 0 < R) {p : Space} {q : Space → ℝ} (hq : IsUnitTest p q) : IsUnitProbe ε R (R • p) (unitSource ε R q) := by
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR _
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · have h1 := hq.bound 0 (by norm_num) Fin.elim0 (scaledSite R z)
    rw [coordDeriv_zero] at h1
    rw [unitSource, abs_mul, abs_of_pos hν]
    exact mul_le_of_le_one_right hν.le h1
  · rw [scaled_sub hR] at hz
    rw [unitSource, hq.eq_zero _ (by nlinarith), mul_zero]

private theorem unitSource_isSource (hR : 1 ≤ R) {h : Space → ℝ} (hh : IsC2Source h) : IsSource (unitSource ε R h) := by
  have hR0 : 0 < R := by linarith
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, a, ha⟩ := hh
  have h0 (z : Space) : |h z| ≤ a * (1 + ‖z‖) := by
    have := ha 0 (by norm_num) Fin.elim0 z
    rwa [coordDeriv_zero] at this
  have ha0 : 0 ≤ a := by simpa using (abs_nonneg _).trans (h0 0)
  refine ⟨R ^ (-((3 + alphaExp ε) / 2)) * a, fun z => ?_⟩
  rw [unitSource, abs_mul, abs_of_pos hν, mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_left ((h0 _).trans (mul_le_mul_of_nonneg_left ?_ ha0)) hν.le
  have h1 : ‖scaledSite R z‖ ≤ siteNorm z := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
  linarith

/-- `|h^R|_{R,Rp} ≤ [h]_p` (line 3091). -/
private theorem amplitude_unitSource_le (hR : 0 < R) {h : Space → ℝ} (hh : IsC2Source h) (p : Space) : sourceAmplitude ε R (R • p) (unitSource ε R h) ≤ c2Amplitude h p := by
  obtain ⟨-, M, hM⟩ := hh
  have h0 (z : Space) : |h z| ≤ M * (1 + ‖z‖) := by
    have := hM 0 (by norm_num) Fin.elim0 z
    rwa [coordDeriv_zero] at this
  have hM0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (h0 0)
  have hν : 0 < R ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hR _
  have hbdd : BddAbove (Set.range fun z : Space => |h z| / (1 + ‖z - p‖)) := by
    refine ⟨M * (1 + ‖p‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    refine (div_le_iff₀ (by positivity)).2 ((h0 z).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have h1 : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by simpa using norm_add_le (z - p) p
    linarith [mul_nonneg (norm_nonneg p) (norm_nonneg (z - p))]
  refine ciSup_le fun z => ?_
  have h1 : R ^ ((3 + alphaExp ε) / 2) * |unitSource ε R h z| / (1 + ‖siteToSpace z - R • p‖ / R) = |h (scaledSite R z)| / (1 + ‖scaledSite R z - p‖) := by
    rw [scaled_sub hR, mul_div_cancel_left₀ _ hR.ne', unitSource, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _), Real.rpow_neg hR.le, mul_inv_cancel_left₀ hν.ne']
  rw [h1]
  refine (le_ciSup hbdd (scaledSite R z)).trans ?_
  let F : (k : Fin 3) × (Fin k → Fin 3) → ℝ := fun p' => ⨆ z : Space, |coordDeriv p'.2 h z| / (1 + ‖z - p‖)
  have h2 : (⨆ z : Space, |h z| / (1 + ‖z - p‖)) = F ⟨0, Fin.elim0⟩ := by
    refine iSup_congr fun z => ?_
    exact congrArg (fun r => |r| / (1 + ‖z - p‖)) (coordDeriv_zero h z _).symm
  rw [h2]
  exact le_ciSup (Set.finite_range F).bddAbove _

/-! ### The bound of the norm -/

/-- All orders `1 ≤ ℓ ≤ 9` in one form. -/
private theorem exists_point_bound {c : ℝ} (hc : 0 < c) (C : ℝ) (Cnk : ℕ → ℕ → ℝ) (k : ℕ) (hk : k ≤ 8) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ h : Field, IsSource h →
      ∀ (x : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| ≤ B * runningCoupling ε g lam R ^ ((k + 1 + 1) / 2 - 1) * (1 + sourceAmplitude ε R (x 0) h) ^ 40 / (1 + configDiam x / R) ^ 432 := by
  have ha {ε g lam R} (H : WeakData c C Cnk ε g lam R) (h : Field) (x : Space) : 0 ≤ sourceAmplitude ε R x h := amplitudeFrom_nonneg H.pos fun _ => norm_nonneg _
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · refine ⟨27 * |C| * (2 + c⁻¹), by positivity, fun {ε g lam R} H h hh x q hq => ?_⟩
      have h0 : configDiam x = 0 := by
        obtain ⟨i, j, hij⟩ := exists_configDiam_le x
        rw [Subsingleton.elim (α := Fin 1) i j, sub_self, norm_zero] at hij
        exact le_antisymm hij (configDiam_nonneg x)
      have h1 : logZDeriv (cutLaw ε g lam R h) q = ∫ φ, fieldPairing (q 0) φ ∂cutLaw ε g lam R h := jointCumulant_fin_one _ _
      have h2 := H.toDecaying.mean_bound hc hh (hq 0)
      have h3 := ha H h (x 0)
      rw [h0, zero_div, add_zero, one_pow, div_one, show (0 + 1 + 1) / 2 - 1 = 0 by norm_num, pow_zero, mul_one, h1, abs_of_nonneg H.const_nonneg]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) H.const_nonneg) (by positivity)))
      exact (by linarith : sourceAmplitude ε R (x 0) h ≤ 1 + sourceAmplitude ε R (x 0) h).trans (le_self_pow₀ (by linarith) (by norm_num))
    · obtain ⟨K, c₁, hK, hc₁, hlocal⟩ := exists_diam_decay hc C 2 le_rfl
      obtain ⟨P, hP, h1⟩ := exists_pow_mul_exp_le hc₁ 432
      refine ⟨K * P, by positivity, fun {ε g lam R} H h hh x q hq => ?_⟩
      have ht : 0 ≤ configDiam x / R := div_nonneg (configDiam_nonneg x) H.pos.le
      have h2 := hlocal H.toDecaying h hh x q hq
      rw [mul_div_assoc] at h2
      rw [show (1 + 1 + 1) / 2 - 1 = 0 by norm_num, pow_zero, mul_one, le_div_iff₀ (by positivity)]
      calc _ ≤ K * Real.exp (-(c₁ * (configDiam x / R))) * (1 + configDiam x / R) ^ 432 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = K * ((1 + configDiam x / R) ^ 432 * Real.exp (-(c₁ * (configDiam x / R)))) := by rw [mul_assoc, mul_comm (Real.exp _)]
        _ ≤ K * P := mul_le_mul_of_nonneg_left (h1 _ ht) hK
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [ha H h (x 0)]))
  · exact exists_small hc C Cnk k 432 (by omega) (by omega)

/-- A pointwise bound gives a bound of the norm. -/
private theorem jetNorm_le {g : ℝ≥0∞} {lam : ℝ} (hR : 1 ≤ R) {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (key : ∀ h : Field, IsSource h → ∀ (x : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
      |logZDeriv (cutLaw ε g lam R h) q| ≤ B * (1 + sourceAmplitude ε R (x 0) h) ^ 40 / (1 + configDiam x / R) ^ 432) :
    jetNorm ε R (logZJet ε g lam R) (k + 1) ≤ ENNReal.ofReal B * ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 32)⁻¹ ∂pinnedVolume (k + 1) := by
  have hR0 : 0 < R := by linarith
  rw [jetNorm, formNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  have hd := configDiam_nonneg a
  have hsup : formSup (jetForm ε R (logZJet ε g lam R) (k + 1)) a ≤ ENNReal.ofReal (B / (1 + configDiam a) ^ 432) := by
    refine iSup_le fun x => iSup_le fun h => iSup_le fun hh => iSup_le fun q => iSup_le fun hq => ENNReal.ofReal_le_ofReal ?_
    have hamp (i : Fin (k + 1)) : 0 ≤ c2Amplitude h (x + a i) := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
    set A := ⨆ i, c2Amplitude h (x + a i) with hA
    have hA0 : c2Amplitude h (x + a 0) ≤ A := le_ciSup (Set.finite_range fun i => c2Amplitude h (x + a i)).bddAbove 0
    have hA1 : 0 ≤ A := (hamp 0).trans hA0
    have h1 := key (unitSource ε R h) (unitSource_isSource hR hh) (fun i => R • (x + a i)) (fun i => unitSource ε R (q i)) fun i => unitSource_probe hR0 (hq i)
    have h2 : configDiam a ≤ configDiam (fun i => R • (x + a i)) / R := by
      obtain ⟨i, j, hij⟩ := exists_configDiam_le a
      refine hij.trans ((le_div_iff₀ hR0).2 ?_)
      have h3 := norm_sub_le_configDiam (fun i => R • (x + a i)) i j
      simp only [← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg hR0.le] at h3
      rwa [mul_comm]
    have h4 : 0 ≤ sourceAmplitude ε R (R • (x + a 0)) (unitSource ε R h) := amplitudeFrom_nonneg hR0 fun _ => norm_nonneg _
    have h5 : (1 + sourceAmplitude ε R (R • (x + a 0)) (unitSource ε R h)) ^ 40 ≤ (1 + A) ^ (40 * (k + 1)) :=
      (pow_le_pow_left₀ (by linarith) (by linarith [amplitude_unitSource_le (ε := ε) hR0 hh (x + a 0)]) 40).trans (pow_le_pow_right₀ (by linarith) (by omega))
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div]
    refine h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h5 hB) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 432))
  refine (mul_le_mul_right hsup _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hp : (1 + configDiam a) ^ 400 ≠ 0 := by positivity
  rw [show 432 = 400 + 32 by norm_num, pow_add, mul_div_assoc', mul_div_mul_left _ _ hp, div_eq_mul_inv]

end Derivatives

open Derivatives

/-- **The norms of the derivatives of `log Z_R`** (line 3113). -/
theorem runningWNorms : Phi44Eps.RunningWNorms.Stmt := by
  filter_upwards [exists_weakData] with Cw ⟨c, hc, C, Cnk, h⟩
  have key (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ (k ≤ 8 → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R →
      jetNorm ε R (logZJet ε g lam R) (k + 1) ≤ ENNReal.ofReal (B * runningCoupling ε g lam R ^ ((k + 1 + 1) / 2 - 1))) := by
    by_cases hk : k ≤ 8
    · obtain ⟨B, hB, h1⟩ := exists_point_bound hc C Cnk k hk
      refine ⟨B * (∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 32)⁻¹ ∂pinnedVolume (k + 1)).toReal, by positivity, fun _ {ε g lam R} H => ?_⟩
      have hG := H.coupling_pos
      refine (jetNorm_le H.one_le (B := B * runningCoupling ε g lam R ^ ((k + 1 + 1) / 2 - 1)) (by positivity) (h1 H)).trans_eq ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal (lintegral_diam_lt_top hk).ne]
      rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm]
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose B hB hbound using key
  refine ⟨∑ k ∈ range 9, B k, h.mono fun K _ ⟨εstar, hε, h1⟩ => ⟨εstar, hε, fun ε hε0 hε1 g lam hg R hR hw => ?_⟩⟩
  have H := h1 ε hε0 hε1 g lam hg R hR hw
  have hG := H.coupling_pos
  have hall (l : ℕ) (hl1 : 1 ≤ l) (hl9 : l ≤ 9) :
      jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal ((∑ k ∈ range 9, B k) * runningCoupling ε g lam R ^ ((l + 1) / 2 - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
    refine (hbound k (by omega) H).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact single_le_sum (f := B) (fun k _ => hB k) (mem_range.2 (by omega))
  refine ⟨fun l hl => ?_, fun l hl => hall l (by linarith [hl.1]) hl.2⟩
  have h2 := hall l hl.1 (by linarith [hl.2])
  have h3 := hl.1
  have h4 := hl.2
  rwa [show (l + 1) / 2 - 1 = 0 by omega, pow_zero, mul_one] at h2

end Phi44Eps.Proofs
