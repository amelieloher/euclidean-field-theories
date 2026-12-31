module

public import Phi44Eps.Proofs.S9.Transfer.Control
public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Flow
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Exponential

/-!
# `log Z` as a controlled family

By Proposition 9.3 the derivatives of `log Z_r` at the functions `δ_x` decay exponentially in the diameter, uniformly for `r` in a compact interval, and the first derivative is at most a constant times the amplitude of the source. So `r ↦ log Z_{νr}` is a tame and controlled family with any power
of the diameter, and with the exponent one of the amplitude (`tame_logZ`, `control_logZ`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-! ### Cutoff functions -/

theorem exists_cutoffProfile : ∃ ψ, IsCutoffProfile ψ := by
  let f : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨f, f.contDiff, f.hasCompactSupport, fun z => ⟨f.nonneg, f.le_one⟩, fun z hz => f.one_of_mem_closedBall (by simpa using hz)⟩

/-- The sequence `ψ(·/(j+1))` on the lattice. -/
@[expose] noncomputable def cutSeq (ψ : Space → ℝ) (j : ℕ) (x : Site) : ℝ := ψ (scaledSite ((j : ℝ) + 1) x)

theorem finite_profile {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) {L : ℝ} (hL : 0 < L) : (Function.support fun x : Site => ψ (scaledSite L x)).Finite := finite_scaled hψ.compact hL

theorem isCutSeq {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) : IsCutSeq (cutSeq ψ) := by
  refine ⟨fun j x => hψ.mem_Icc _, fun j => finite_profile hψ (by positivity), fun x => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (siteNorm x)] with j hj
  refine hψ.eq_one _ ?_
  have h0 : (0 : ℝ) < j + 1 := by positivity
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
  change siteNorm x ≤ _
  linarith

/-- Local functions of the source converge along the sequence. -/
theorem IsLocalJet.tendsto_cut {T : SourceJet} (hT : IsLocalJet T) {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) (x : Fin n → Site) :
    Tendsto (fun j => T n (cutField (cutSeq ψ j) h) (deltas x)) atTop (𝓝 (T n h (deltas x))) :=
  (hT ψ hψ n hn h hh (deltas x) fun i => finite_support_single (x i)).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop)

/-! ### The bounds -/

/-- The bounds of Proposition 9.3 for the lengths `r ∈ I`. -/
structure LawBounds (ε : ℝ) (g : ℝ≥0∞) (lam C : ℝ) (Cl cl : ℕ → ℝ) (I : Set ℝ) : Prop where
  param : IsFerroParam g (-lam)
  pos : ∀ l, 0 < cl l
  chi : ∀ r ∈ I, cutSusceptibility ε g lam r < ⊤
  first : ∀ r ∈ I, ∀ h, IsSource h → ∀ (x : Space) (q : Field), IsUnitProbe ε r x q → |fieldPairing q (fieldMean (cutLaw ε g lam r h))| ≤ C * sourceAmplitude ε r x h
  higher : ∀ r ∈ I, ∀ h, IsSource h → ∀ l : ℕ, 2 ≤ l → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ i, IsUnitProbe ε r (x i) (q i)) → |logZDeriv (cutLaw ε g lam r h) q| ≤ Cl l * Real.exp (-(cl l * configDiam x / r))

theorem exp_le_pow {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (k : ℕ) : Real.exp (-(c * t)) ≤ k.factorial * (c⁻¹) ^ k * Real.exp c * ((1 + t) ^ k)⁻¹ := by
  have hW : 0 < 1 + t := by linarith
  have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le hW.le) k
  have h2 : Real.exp (c * (1 + t)) = Real.exp c * Real.exp (c * t) := by rw [← Real.exp_add]; ring_nf
  rw [div_le_iff₀ (by positivity), h2, mul_pow] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  have h3 : (1 + t) ^ k = (c⁻¹) ^ k * (c ^ k * (1 + t) ^ k) := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  rw [h3]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring

/-- The order one is the mean. -/
theorem logZDeriv_single (μ : Measure Field) (x : Fin 1 → Site) : logZDeriv μ (deltas x) = fieldMean μ (x 0) := by
  rw [logZDeriv, jointCumulant_fin_one]
  simp only [deltas, LogZ.fieldPairing_single]
  rfl

theorem fieldPairing_smul_single (c : ℝ) (x : Site) (φ : Field) : fieldPairing (c • (Pi.single x 1 : Field)) φ = c * φ x := by
  rw [fieldPairing, tsum_eq_single x fun y hy => by rw [Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero, zero_mul]]
  simp

theorem isUnitProbe_single (ε : ℝ) {r : ℝ} (hr : 0 < r) (x : Site) : IsUnitProbe ε r (siteToSpace x) (r ^ (-((3 + alphaExp ε) / 2)) • (Pi.single x 1 : Field)) := by
  have hs : 0 < r ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hr _
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · by_cases h : z = x
    · subst h; simp [abs_of_pos hs]
    · simp [h, hs.le]
  · have h : z ≠ x := by rintro rfl; simp at hz; linarith
    simp [h]

private theorem sourceAmplitude_le (ε : ℝ) {r A : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) {h : Field} (hh : GrowsBy A h) (x : Site) : sourceAmplitude ε r (siteToSpace x) h ≤ r ^ ((3 + alphaExp ε) / 2) * r * A * siteWeight x := by
  have hr0 := one_pos.trans_le hr
  have hs : 0 ≤ r ^ ((3 + alphaExp ε) / 2) := Real.rpow_nonneg hr0.le _
  have hW := siteWeight_pos x
  refine ciSup_le fun z => ?_
  have hd : 0 ≤ ‖siteToSpace z - siteToSpace x‖ / r := by positivity
  rw [div_le_iff₀ (by linarith), mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  have h3 : siteWeight z ≤ siteWeight x * (r * (1 + ‖siteToSpace z - siteToSpace x‖ / r)) := by
    refine (weight_le_mul_sub z x).trans (mul_le_mul_of_nonneg_left ?_ hW.le)
    rw [siteWeight, siteNorm_sub, mul_add, mul_div_cancel₀ _ hr0.ne', mul_one]
    linarith
  exact ((hh z).trans (mul_le_mul_of_nonneg_left h3 hA)).trans_eq (by ring)

variable {ε : ℝ} {g : ℝ≥0∞} {lam C : ℝ} {Cl cl : ℕ → ℝ} {a b ν : ℝ}

/-- The values at the multiples of `δ_x` that are unit probes. -/
private theorem LawBounds.value_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {I : Set ℝ} (H : LawBounds ε g lam C Cl cl I) (hI : I ⊆ Set.Icc 1 b) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ I) {h : Field} (hh : IsSource h) (x : Fin n → Site) {B : ℝ}
    (hB : |logZDeriv (cutLaw ε g lam r h) fun i => r ^ (-((3 + alphaExp ε) / 2)) • deltas x i| ≤ B) : |logZJet ε g lam r n h (deltas x)| ≤ (b ^ ((3 + alphaExp ε) / 2)) ^ n * B := by
  have hs : 0 ≤ (3 + alphaExp ε) / 2 := by
    have : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
    linarith
  have hr0 := one_pos.trans_le (hI hr).1
  have hJ := (logZIsLocalJet ε hε g lam r H.param hr0 (H.chi r hr)).2.1
  have e : logZDeriv (cutLaw ε g lam r h) (fun i => r ^ (-((3 + alphaExp ε) / 2)) • deltas x i) = (r ^ (-((3 + alphaExp ε) / 2))) ^ n * logZJet ε g lam r n h (deltas x) := jet_smul_deltas (T := logZJet ε g lam r) (hJ.linear n hn h hh) _ x
  have hrs : 0 < r ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hr0 _
  rw [e, Real.rpow_neg hr0.le, abs_mul, inv_pow, abs_of_pos (inv_pos.2 (pow_pos hrs n)), inv_mul_le_iff₀ (pow_pos hrs n)] at hB
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hB) (pow_pos hrs n)
  exact hB.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrs.le (Real.rpow_le_rpow hr0.le (hI hr).2 hs) n) hB0)

/-- **The bounds of the orders `n ≥ 2`**: exponential decay in the diameter, uniformly in the source. -/
theorem LawBounds.exists_higher (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {I : Set ℝ} (H : LawBounds ε g lam C Cl cl I) (hI : I ⊆ Set.Icc 1 b) {n : ℕ} (hn : 2 ≤ n) :
    ∃ C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧ ∀ r ∈ I, ∀ h, IsSource h → ∀ x : Fin n → Site, |logZJet ε g lam r n h (deltas x)| ≤ C' * Real.exp (-(c * siteDiam x)) := by
  have hb1 : 0 < max b 1 := lt_max_of_lt_right one_pos
  refine ⟨|b ^ ((3 + alphaExp ε) / 2)| ^ n * |Cl n|, cl n / max b 1, by positivity, div_pos (H.pos n) hb1, fun r hr h hh x => ?_⟩
  have hr1 := (hI hr).1
  have hr0 := one_pos.trans_le hr1
  have hb0 := hr0.trans_le (hI hr).2
  have hdx : 0 ≤ siteDiam x := Metric.diam_nonneg
  have h1 := H.higher r hr h hh n hn (fun i => siteToSpace (x i)) (fun i => r ^ (-((3 + alphaExp ε) / 2)) • deltas x i) fun i => isUnitProbe_single ε hr0 (x i)
  have h2 : Real.exp (-(cl n * configDiam (fun i => siteToSpace (x i)) / r)) ≤ Real.exp (-(cl n / max b 1 * siteDiam x)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (H.pos n).le hdx) hr0 ((hI hr).2.trans (le_max_left _ _))
  have h3 := H.value_le hε hI (by omega) hr hh x (h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))))
  rw [abs_of_pos (Real.rpow_pos_of_pos hb0 _), mul_assoc]
  exact h3

/-- **The bounds at the functions `δ_x`**, uniform for `r ∈ [1,b]`. -/
theorem LawBounds.jetBound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {I : Set ℝ} (H : LawBounds ε g lam C Cl cl I) (hI : I ⊆ Set.Icc 1 b) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) : ∃ C', ∀ r ∈ I, JetBound (logZJet ε g lam r) n N 1 C' := by
  set s : ℝ := (3 + alphaExp ε) / 2 with hsdef
  have hs : 0 ≤ s := by
    have : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
    simp only [s]; linarith
  have hD (x : Fin n → Site) : 0 < 1 + siteDiam x := one_pos.trans_le (one_le_diam x)
  rcases hn.eq_or_lt with rfl | hn2
  · refine ⟨|b ^ s| * (|C| * (|b ^ s| * |b|)), fun r hr => ⟨by positivity, fun A hA h hh x i => ?_⟩⟩
    have hr1 := (hI hr).1
    have hr0 := one_pos.trans_le hr1
    have hb0 := hr0.trans_le (hI hr).2
    have hA0 := one_pos.trans_le hA
    have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr0 _
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have h1 := H.first r hr h (isSource_of_growsBy hh) _ _ (isUnitProbe_single ε hr0 (x 0))
    have h2 := sourceAmplitude_le ε hr1 hA0.le hh (x 0)
    have h3 : 0 ≤ sourceAmplitude ε r (siteToSpace (x 0)) h := amplitudeFrom_nonneg hr0 fun _ => norm_nonneg _
    have hW := siteWeight_pos (x 0)
    have h4 : |logZDeriv (cutLaw ε g lam r h) fun i => r ^ (-s) • deltas x i| ≤ |C| * (b ^ s * b * A * siteWeight (x 0)) := by
      have e : logZDeriv (cutLaw ε g lam r h) (fun i => r ^ (-s) • deltas x i) = fieldPairing (r ^ (-s) • (Pi.single (x 0) 1 : Field)) (fieldMean (cutLaw ε g lam r h)) := by
        rw [fieldPairing_smul_single, logZDeriv, jointCumulant_fin_one]
        simp only [deltas, fieldPairing_smul_single]
        rw [integral_const_mul]
        rfl
      rw [e]
      refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h3).trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg C)))
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow hr0.le (hI hr).2 hs) (hI hr).2 hr0.le (Real.rpow_nonneg hb0.le _)) hA0.le) hW.le
    have h5 := H.value_le hε hI hn hr (isSource_of_growsBy hh) x h4
    have h6 : siteDiam x = 0 := by
      refine Metric.diam_subsingleton ?_
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [Subsingleton.elim i j]
    rw [h6, add_zero, one_pow, inv_one, mul_one, pow_one, pow_one, abs_of_pos (Real.rpow_pos_of_pos hb0 s), abs_of_pos hb0]
    refine h5.trans_eq ?_
    ring
  · obtain ⟨C₁, c, hC₁, hc, h1⟩ := H.exists_higher hε hI hn2
    refine ⟨C₁ * (N.factorial * (c⁻¹) ^ N * Real.exp c), fun r hr => ⟨by positivity, fun A hA h hh x i => ?_⟩⟩
    have h3 := (h1 r hr h (isSource_of_growsBy hh) x).trans (mul_le_mul_of_nonneg_left (exp_le_pow (t := siteDiam x) hc Metric.diam_nonneg N) hC₁)
    have hD' : 0 ≤ ((1 + siteDiam x) ^ N)⁻¹ := inv_nonneg.2 (pow_nonneg (hD x).le _)
    have h4 : 1 ≤ A ^ 1 * siteWeight (x i) ^ 1 := by rw [pow_one, pow_one]; exact one_le_mul_of_one_le_of_one_le hA (one_le_weight _)
    have h5 : 0 ≤ C₁ * (N.factorial * (c⁻¹) ^ N * Real.exp c) * ((1 + siteDiam x) ^ N)⁻¹ := by positivity
    refine h3.trans ?_
    calc _ = C₁ * (N.factorial * (c⁻¹) ^ N * Real.exp c) * ((1 + siteDiam x) ^ N)⁻¹ := by ring
      _ ≤ C₁ * (N.factorial * (c⁻¹) ^ N * Real.exp c) * ((1 + siteDiam x) ^ N)⁻¹ * (A ^ 1 * siteWeight (x i) ^ 1) := le_mul_of_one_le_right h5 h4
      _ = _ := by ring

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : LawBounds ε g lam C Cl cl (Set.Icc (ν * a) (ν * b))) (hν : 0 < ν) (ha : 1 ≤ ν * a)

include hε H hν ha

private theorem mem_scaled {r : ℝ} (hr : r ∈ Set.Icc a b) : ν * r ∈ Set.Icc (ν * a) (ν * b) := by
  have := hε.1
  have := H.param
  have := ha
  exact ⟨mul_le_mul_of_nonneg_left hr.1 hν.le, mul_le_mul_of_nonneg_left hr.2 hν.le⟩

/-- The derivative in the length. -/
theorem deriv_logZ {r : ℝ} (hr : r ∈ Set.Icc a b) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun r => logZJet ε g lam (ν * r) l h q)
      (r⁻¹ * (jetTrace (flowKernel ε (ν * r)) (logZJet ε g lam (ν * r)) l h q / 2 + jetDrift (flowKernel ε (ν * r)) (logZJet ε g lam (ν * r)) (logZJet ε g lam (ν * r)) l h q / 2)) r := by
  have hm := mem_scaled hε H hν ha hr
  have hr0 : 0 < ν * r := one_pos.trans_le (ha.trans hm.1)
  have h1 := (logZFlow ε hε g lam (ν * r) H.param hr0 (H.chi _ hm) l hl h hh q hq).2.2
  have h2 := h1.comp r ((hasDerivAt_id r).const_mul ν)
  refine h2.congr_deriv ?_
  have hr' : 0 < r := pos_of_mul_pos_right hr0 hν.le
  rw [mul_one, mul_inv]
  field_simp

theorem tame_logZ (n₀ N : ℕ) : TameFamily (fun r => logZJet ε g lam (ν * r)) a b n₀ N := by
  refine ⟨fun r hr => ?_, fun n hn _ => ?_, fun n hn h hh q hq r hr => (deriv_logZ hε H hν ha hr hn hh hq).continuousAt.continuousWithinAt⟩
  · have hm := mem_scaled hε H hν ha hr
    exact (logZIsLocalJet ε hε g lam (ν * r) H.param (one_pos.trans_le (ha.trans hm.1)) (H.chi _ hm)).2.1
  · obtain ⟨C', hC'⟩ := H.jetBound hε (b := ν * b) (Set.Icc_subset_Icc_left ha) hn N
    exact ⟨1, C', fun r hr => hC' _ (mem_scaled hε H hν ha hr)⟩

theorem control_logZ {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) : Control (cutSeq ψ) (Set.Icc a b) (fun r => logZJet ε g lam (ν * r)) n N 1 := by
  have hT := tame_logZ hε H hν ha (n + 1) (N + 4 * (n + 1))
  obtain ⟨p, hc⟩ := hT.control (n := n) (isCutSeq hψ) (fun r hr h hh x => by
    have hm := mem_scaled hε H hν ha hr
    exact IsLocalJet.tendsto_cut (logZIsLocalJet ε hε g lam (ν * r) H.param (one_pos.trans_le (ha.trans hm.1)) (H.chi _ hm)).2.2 hψ hn hh x) hn le_rfl (by omega)
  obtain ⟨C', hC'⟩ := H.jetBound hε (b := ν * b) (Set.Icc_subset_Icc_left ha) hn N
  exact ⟨hc.linear, ⟨C', fun r hr => hC' _ (mem_scaled hε H hν ha hr)⟩, hc.meas, hc.tendsto⟩

end Phi44Eps.Proofs.Transfer
