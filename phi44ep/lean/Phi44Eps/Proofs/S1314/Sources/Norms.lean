module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S9.Transfer.Trace
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Phi44Eps.Proofs.S9.Transfer.Values
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds of the norms of functions of the source

Paper `paper/phi44eps.tex`, lines 3087–3113 and 5165: "So the norms are finite, and bounded for `R` in compact intervals."

* `exists_normConst`: a bound of a function of the source at unit probes, with a sufficiently large power of the diameter, bounds the norm of e.src.norm. This is the argument of `S9/Derivatives/Norms.lean` for every order and every function.
* `exists_jetNorm_lt_top`: a translation invariant function whose values at `δ_x` decay with a sufficiently large power of the diameter has a finite norm, uniformly for the lengths in a compact interval.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed Derivatives

/-! ### The weight is integrable -/

private theorem sigmaFinite_pin {l : ℕ} (i : Fin l) : SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by
  split <;> infer_instance

private theorem inv_one_add_diam_le {k : ℕ} {a : Fin (k + 1) → Space} (h0 : a 0 = 0) :
    ((1 + configDiam a) ^ (4 * k))⁻¹ ≤ ∏ i, (1 + ‖a i‖) ^ (-(4 : ℝ)) := by
  have hd := configDiam_nonneg a
  have h1 (i : Fin (k + 1)) : ((1 + configDiam a) ^ 4)⁻¹ ≤ (1 + ‖a i‖) ^ (-(4 : ℝ)) := by
    have h2 := norm_sub_le_configDiam a i 0
    rw [h0, sub_zero] at h2
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  rw [Fin.prod_univ_succ, h0, norm_zero, add_zero, Real.one_rpow, one_mul]
  calc ((1 + configDiam a) ^ (4 * k))⁻¹ = ∏ _i : Fin k, ((1 + configDiam a) ^ 4)⁻¹ := by rw [prod_const, card_univ, Fintype.card_fin, inv_pow, pow_mul]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1 i.succ

/-- `∫ (1 + diam a)^{-4(ℓ-1)} da₂ ⋯ da_ℓ < ∞`. -/
private theorem lintegral_diam_lt_top (k : ℕ) : ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ (4 * k))⁻¹ ∂pinnedVolume (k + 1) < ⊤ := by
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
  exact ENNReal.ofReal_le_ofReal (inv_one_add_diam_le ha)

/-! ### Unit tests and unit probes -/

variable {ε R : ℝ}

private theorem coordDeriv_zero (h : Space → ℝ) (z : Space) (i : Fin 0 → Fin 3) : coordDeriv i h z = h z := by
  rw [coordDeriv, iteratedFDeriv_zero_apply]

private theorem scaled_sub (hR : 0 < R) (z : Site) (p : Space) : ‖siteToSpace z - R • p‖ = R * ‖scaledSite R z - p‖ := by
  have h : siteToSpace z - R • p = R • (scaledSite R z - p) := by rw [scaledSite, smul_sub, smul_inv_smul₀ hR.ne']
  rw [h, norm_smul, Real.norm_of_nonneg hR.le]

theorem unitSource_probe (hR : 0 < R) {p : Space} {q : Space → ℝ} (hq : IsUnitTest p q) : IsUnitProbe ε R (R • p) (unitSource ε R q) := by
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

/-- **A bound at unit probes bounds the norm.** -/
theorem exists_normConst (k : ℕ) : ∃ I : ℝ, 0 ≤ I ∧ ∀ (ε R : ℝ), 1 ≤ R → ∀ (T : SourceJet) (B : ℝ), 0 ≤ B →
    (∀ h : Field, IsSource h → ∀ (x : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
      |T (k + 1) h q| ≤ B * (1 + sourceAmplitude ε R (x 0) h) ^ (40 * (k + 1)) / (1 + configDiam x / R) ^ (400 + 4 * k)) →
    jetNorm ε R T (k + 1) ≤ ENNReal.ofReal (B * I) := by
  refine ⟨(∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ (4 * k))⁻¹ ∂pinnedVolume (k + 1)).toReal, ENNReal.toReal_nonneg, fun ε R hR T B hB key => ?_⟩
  rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal (lintegral_diam_lt_top k).ne]
  have hR0 : 0 < R := by linarith
  rw [jetNorm, formNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  have hd := configDiam_nonneg a
  have hsup : formSup (jetForm ε R T (k + 1)) a ≤ ENNReal.ofReal (B / (1 + configDiam a) ^ (400 + 4 * k)) := by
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
    have h5 : (1 + sourceAmplitude ε R (R • (x + a 0)) (unitSource ε R h)) ^ (40 * (k + 1)) ≤ (1 + A) ^ (40 * (k + 1)) :=
      pow_le_pow_left₀ (by linarith) (by linarith [amplitude_unitSource_le (ε := ε) hR0 hh (x + a 0)]) _
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div]
    refine h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h5 hB) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _))
  refine (mul_le_mul_right hsup _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hp : (1 + configDiam a) ^ 400 ≠ 0 := by positivity
  rw [pow_add, mul_div_assoc', mul_div_mul_left _ _ hp, div_eq_mul_inv]

/-! ### Translation invariant functions -/

private theorem deltas_shift {n : ℕ} (x : Fin n → Site) (b : Site) : (fun (i : Fin n) y => deltas x i (y - -b)) = deltas fun i => x i - b := by
  funext i y
  simp only [deltas, sub_neg_eq_add]
  by_cases h : y = x i - b
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [← h', add_sub_cancel_right])]

private theorem siteDiam_shift {n : ℕ} (x : Fin n → Site) (b : Site) : siteDiam (fun i => x i - b) = siteDiam x := by
  rw [siteDiam, siteDiam, configDiam, configDiam]
  have : (Set.range fun i => siteToSpace (x i - b)) = (fun z => z + -siteToSpace b) '' Set.range fun i => siteToSpace (x i) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => by rw [siteToSpace_sub, sub_eq_add_neg]; rfl)
  rw [this]
  exact (isometry_add_right (-siteToSpace b)).diam_image _

private theorem rpow_neg_le_one (hε : 0 ≤ ε) (hR : 1 ≤ R) : R ^ (-((3 + alphaExp ε) / 2)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hR (by rw [alphaExp]; linarith)

/-- The bound of the values at `δ_x` does not depend on the position, if the function is translation invariant. -/
theorem abs_deltas_le {T : SourceJet} {k N p : ℕ} {C : ℝ} (hT : JetBound T (k + 1) N p C) (hi : IsInvariantJet T) (hε : 0 ≤ ε) (hR : 1 ≤ R) {h : Field} (hh : IsSource h) (x₀ : Space) (x : Fin (k + 1) → Site) (hx : ‖siteToSpace (x 0) - x₀‖ ≤ R) :
    |T (k + 1) h (deltas x)| ≤ C * (2 * (1 + sourceAmplitude ε R x₀ h)) ^ p * ((1 + siteDiam x) ^ N)⁻¹ := by
  have hR0 : 0 < R := by linarith
  have ha : 0 ≤ sourceAmplitude ε R x₀ h := amplitudeFrom_nonneg hR0 fun _ => norm_nonneg _
  have h1 := hi (-(x 0)) (k + 1) (Nat.le_add_left 1 k) h hh (deltas x) fun i => finite_support_single _
  rw [deltas_shift] at h1
  have hg : GrowsBy (2 * (1 + sourceAmplitude ε R x₀ h)) fun y => h (y - -(x 0)) := fun y => by
    have h2 := abs_le_amplitudeFrom hR0 (fun _ => norm_nonneg _) (hh.bddAbove ε hR0 x₀) (y - -(x 0))
    have h3 : R ^ (-((3 + alphaExp ε) / 2)) ≤ 1 := rpow_neg_le_one hε hR
    have h4 : ‖siteToSpace (y - -(x 0)) - x₀‖ ≤ siteNorm y + R := by
      have e : siteToSpace (y - -(x 0)) - x₀ = siteToSpace y + (siteToSpace (x 0) - x₀) := by
        have := siteToSpace_sub (y - -(x 0)) (x 0)
        rw [show y - -(x 0) - x 0 = y by abel] at this
        rw [this]; abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hx)
    have h5 : 1 + ‖siteToSpace (y - -(x 0)) - x₀‖ / R ≤ 2 * siteWeight y := by
      have h6 : ‖siteToSpace (y - -(x 0)) - x₀‖ / R ≤ siteNorm y + 1 := by
        rw [div_le_iff₀ hR0]
        have : 0 ≤ siteNorm y := norm_nonneg _
        nlinarith
      have : 0 ≤ siteNorm y := norm_nonneg _
      rw [siteWeight]
      linarith
    refine h2.trans ?_
    have h7 : (0 : ℝ) ≤ 1 + ‖siteToSpace (y - -(x 0)) - x₀‖ / R := by positivity
    calc _ ≤ (1 + sourceAmplitude ε R x₀ h) * 1 * (2 * siteWeight y) :=
          mul_le_mul (mul_le_mul (le_add_of_nonneg_left zero_le_one) h3 (Real.rpow_nonneg hR0.le _) (by positivity)) h5 h7 (by positivity)
      _ = _ := by ring
  have h8 := hT.bound _ (by linarith) _ hg (fun i => x i - x 0) 0
  rw [siteDiam_shift, sub_self] at h8
  have h9 : siteWeight 0 = 1 := by simp [siteWeight, siteNorm_eq]
  rw [← h1]
  simpa [h9, mul_assoc] using h8

/-- **A translation invariant function with decay has finite norms**, uniformly for the lengths in a compact interval. -/
theorem exists_jetNorm_bound (k : ℕ) {N p : ℕ} (hN : 400 + 4 * k ≤ N) (hp : p ≤ 40 * (k + 1)) {b : ℝ} (hb : 1 ≤ b) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ ε, 0 ≤ ε → ∀ R ∈ Set.Icc 1 b, ∀ (T : SourceJet) (C : ℝ), (∀ h, IsSource h → IsLinearAt T (k + 1) h) → IsInvariantJet T → JetBound T (k + 1) N p C → jetNorm ε R T (k + 1) ≤ ENNReal.ofReal (C * I) := by
  obtain ⟨I, hI, H⟩ := exists_normConst k
  generalize 400 + 4 * k = M at *
  have hb0 : 0 < 1 + 2 * b := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + 2 * b := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ hb0
  obtain ⟨V, hV⟩ : ∃ V, V = (27 * b ^ 3) ^ (k + 1) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨V * (2 ^ p * B ^ M) * I, by positivity, fun ε hε R hR T C hl hi hT => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have hC := hT.nonneg
  rw [← mul_assoc]
  refine H ε R hR.1 T _ (by positivity) fun h hh x q hq => ?_
  have ha : 0 ≤ sourceAmplitude ε R (x 0) h := amplitudeFrom_nonneg hR0 fun _ => norm_nonneg _
  have hfin (i : Fin (k + 1)) : (q i).support.Finite := by
    have : (q i).support ⊆ {z : Site | siteNorm z ≤ R + ‖x i‖} := fun z hz => by
      by_contra h'
      refine hz ((hq i).2 z ?_)
      have h2 := norm_sub_norm_le (siteToSpace z) (x i)
      have h3 : siteNorm z = ‖siteToSpace z‖ := rfl
      simp only [Set.mem_ofPred_eq, not_le] at h'
      linarith
    exact (finite_sites _).subset this
  have hq1 (i : Fin (k + 1)) (z : Site) : |q i z| ≤ 1 := ((hq i).1 z).trans (rpow_neg_le_one hε hR.1)
  have hnear (i : Fin (k + 1)) (z : Site) (hz : z ∈ (hfin i).toFinset) : ‖siteToSpace z - x i‖ ≤ R := by
    by_contra h'
    exact (by simpa using hz : q i z ≠ 0) ((hq i).2 z (not_le.1 h'))
  have hd := configDiam_nonneg x
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + configDiam x / R := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ le_add_of_nonneg_right (div_nonneg hd hR0.le)
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + sourceAmplitude ε R (x 0) h := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ le_add_of_nonneg_right ha
  rw [← hS, ← hD]
  -- the values at the sites of the supports
  have key (z : Fin (k + 1) → Site) (hz : ∀ i, z i ∈ (hfin i).toFinset) : |T (k + 1) h (deltas z)| ≤ C * (2 ^ p * B ^ M) * S ^ (40 * (k + 1)) / D ^ M := by
    have h1 := abs_deltas_le hT hi hε hR.1 hh (x 0) z (hnear 0 _ (hz 0))
    rw [← hS] at h1
    have h2 : D ≤ B * (1 + siteDiam z) := by
      obtain ⟨i, j, hij⟩ := exists_configDiam_le x
      have h3 := norm_sub_le_configDiam (fun i => siteToSpace (z i)) i j
      have h4 : ‖x i - x j‖ ≤ siteDiam z + 2 * R := by
        have h5 := hnear i _ (hz i)
        have h6 := hnear j _ (hz j)
        rw [norm_sub_rev] at h5
        calc _ = ‖(x i - siteToSpace (z i)) + (siteToSpace (z i) - siteToSpace (z j)) + (siteToSpace (z j) - x j)‖ := by congr 1; abel
          _ ≤ R + siteDiam z + R := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 h3)) h6)
          _ = _ := by ring
      have h7 : 0 ≤ siteDiam z := Metric.diam_nonneg
      have h8 : configDiam x / R ≤ siteDiam z + 2 * b := by
        rw [div_le_iff₀ hR0]
        nlinarith [hR.1, hR.2, hij.trans h4]
      rw [hD, hB]
      nlinarith
    have h3 : 1 ≤ 1 + siteDiam z := le_add_of_nonneg_right Metric.diam_nonneg
    have h4 : ((1 + siteDiam z) ^ N)⁻¹ ≤ B ^ M / D ^ M := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc D ^ M ≤ (B * (1 + siteDiam z)) ^ M := pow_le_pow_left₀ (by positivity) h2 _
        _ = B ^ M * (1 + siteDiam z) ^ M := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 hN) (by positivity)
    have h5 : (2 * S) ^ p ≤ 2 ^ p * S ^ (40 * (k + 1)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 hp) (by positivity)
    calc _ ≤ C * (2 * S) ^ p * ((1 + siteDiam z) ^ N)⁻¹ := h1
      _ ≤ C * (2 ^ p * S ^ (40 * (k + 1))) * (B ^ M / D ^ M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 hC) h4 (by positivity) (by positivity)
      _ = _ := by ring
  have hexp := LinearDir.expand (hl h hh) hfin
  rw [hexp]
  have hcard : ((Fintype.piFinset fun i => (hfin i).toFinset).card : ℝ) ≤ V := by
    rw [hV, Fintype.card_piFinset, Nat.cast_prod]
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => card_le_of_ball hb (x i) _ fun z hz => (hnear i z hz).trans hR.2).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C * (2 ^ p * B ^ M) * S ^ (40 * (k + 1)) / D ^ M) fun z hz => ?_).trans ?_)
  · rw [abs_mul, abs_prod]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hq1 i _)).trans (key z (Fintype.mem_piFinset.1 hz))
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    ring

end Phi44Eps.Proofs.SourceFlow
