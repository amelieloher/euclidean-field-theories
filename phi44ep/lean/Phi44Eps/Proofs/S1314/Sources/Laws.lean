module

public import Phi44Eps.Proofs.S1314.Sources.PairFlow
public import Phi44Eps.Proofs.S9.Transfer.LogZControl
public import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Phi44Eps.Proofs.S9.LogZ.Flow
import Phi44Eps.Proofs.S9.LogZ.Jet
public import Phi44Eps.Proofs.S9.LogZ.Kernel
import Phi44Eps.Proofs.S9.Transfer.OneLawControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weak laws are a family with uniform bounds

Paper `paper/phi44eps.tex`, Proposition 9.4 and line 5165. The cumulants of all weak laws at lengths in a compact interval decay faster than every power, with constants that do not depend on `ε`, `g`, `λ` (`lawFam_weak`). The bounds at one length are those of
`S9/Transfer/LogZControl.lean`, with the constants written uniformly in the parameters. In the length the laws move with the rate `R⁻¹ Q_R` (`movesWith_length`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

/-- The parameters of one law. -/
structure LawIndex where
  ε : ℝ
  g : ℝ≥0∞
  lam : ℝ
  R : ℝ

/-- The law with these parameters. -/
@[expose] noncomputable def LawIndex.law (i : LawIndex) : Field → Measure Field := cutLaw i.ε i.g i.lam i.R

/-- The laws with the bounds of Propositions 9.3 and 9.4, with the constants `C`, `C_l`, `c_l`, at the lengths `1 ≤ R ≤ b`. -/
@[expose] def boundedLaws (C : ℝ) (Cl cl : ℕ → ℝ) (b : ℝ) : Set LawIndex := {i | i.ε ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ LawBounds i.ε i.g i.lam C Cl cl {i.R} ∧ i.R ∈ Set.Icc 1 b}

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

private theorem exponent_mem {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : 0 ≤ (3 + alphaExp ε) / 2 ∧ (3 + alphaExp ε) / 2 ≤ 3 := by
  unfold alphaExp
  constructor <;> linarith [hε.1, hε.2]

private theorem rpow_le_cube {ε r b : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : r ∈ Set.Icc 1 b) : r ^ ((3 + alphaExp ε) / 2) ≤ b ^ 3 := by
  have hr0 := zero_le_one.trans hr.1
  have h1 := exponent_mem hε
  calc _ ≤ r ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.1 h1.2
    _ = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
    _ ≤ _ := pow_le_pow_left₀ hr0 hr.2 3

variable {C b : ℝ} {Cl cl : ℕ → ℝ} {i : LawIndex}

/-- The values at the multiples of `δ_x` that are unit probes. -/
private theorem value_le (hi : i ∈ boundedLaws C Cl cl b) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) (x : Fin n → Site) {B : ℝ}
    (hB : |logZDeriv (i.law h) fun j => i.R ^ (-((3 + alphaExp i.ε) / 2)) • deltas x j| ≤ B) : |logJet i.law n h (deltas x)| ≤ (b ^ 3) ^ n * B := by
  obtain ⟨hε, H, hR⟩ := hi
  have hr0 := one_pos.trans_le hR.1
  have hJ := (logZIsLocalJet i.ε hε i.g i.lam i.R H.param hr0 (H.chi i.R rfl)).2.1
  have e : logZDeriv (i.law h) (fun j => i.R ^ (-((3 + alphaExp i.ε) / 2)) • deltas x j) = (i.R ^ (-((3 + alphaExp i.ε) / 2))) ^ n * logZJet i.ε i.g i.lam i.R n h (deltas x) :=
    jet_smul_deltas (T := logZJet i.ε i.g i.lam i.R) (hJ.linear n hn h hh) _ x
  have hrs : 0 < i.R ^ ((3 + alphaExp i.ε) / 2) := Real.rpow_pos_of_pos hr0 _
  rw [e, Real.rpow_neg hr0.le, abs_mul, inv_pow, abs_of_pos (inv_pos.2 (pow_pos hrs n)), inv_mul_le_iff₀ (pow_pos hrs n)] at hB
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hB) (pow_pos hrs n)
  exact hB.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrs.le (rpow_le_cube hε hR) n) hB0)

/-- The bounds of the orders `n ≥ 2`. -/
private theorem rapid_higher (hcl : ∀ l, 0 < cl l) {n : ℕ} (hn : 2 ≤ n) (N : ℕ) : ∃ C' : ℝ, ∀ i ∈ boundedLaws C Cl cl b, JetBound (logJet i.law) n N 1 C' := by
  have hc := hcl n
  have hb1 : 0 < max b 1 := lt_max_of_lt_right one_pos
  obtain ⟨P, hP⟩ : ∃ P, P = (N.factorial : ℝ) * ((cl n / max b 1)⁻¹) ^ N * Real.exp (cl n / max b 1) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨(|b| ^ 3) ^ n * (|Cl n| * P), fun i hi => ⟨by positivity, fun A hA h hh x j => ?_⟩⟩
  obtain ⟨hε, H, hR⟩ := id hi
  have hr0 := one_pos.trans_le hR.1
  have hb0 := hr0.trans_le hR.2
  have hh' := isSource_of_growsBy hh
  have hdx : 0 ≤ siteDiam x := Metric.diam_nonneg
  have h1 := H.higher i.R rfl h hh' n hn (fun i => siteToSpace (x i)) (fun k => i.R ^ (-((3 + alphaExp i.ε) / 2)) • deltas x k) fun k => isUnitProbe_single i.ε hr0 (x k)
  have h2 : Real.exp (-(cl n * configDiam (fun i => siteToSpace (x i)) / i.R)) ≤ P * ((1 + siteDiam x) ^ N)⁻¹ := by
    refine le_trans (Real.exp_le_exp.2 ?_) ((exp_le_pow (div_pos hc hb1) hdx N).trans_eq (by rw [hP]))
    rw [neg_le_neg_iff, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hc.le hdx) hr0 (hR.2.trans (le_max_left _ _))
  have h3 := value_le hi (by omega) hh' x (h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))))
  have h4 := one_le_weight (x j)
  have h5 := one_pos.trans_le (one_le_diam x)
  rw [abs_of_pos hb0, pow_one, pow_one]
  refine h3.trans ?_
  have h6 : (1 : ℝ) ≤ A * siteWeight (x j) := one_le_mul_of_one_le_of_one_le hA h4
  calc _ = (b ^ 3) ^ n * (|Cl n| * P) * ((1 + siteDiam x) ^ N)⁻¹ * 1 := by ring
    _ ≤ (b ^ 3) ^ n * (|Cl n| * P) * ((1 + siteDiam x) ^ N)⁻¹ * (A * siteWeight (x j)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- The bound of the mean. -/
private theorem rapid_first (N : ℕ) : ∃ C' : ℝ, ∀ i ∈ boundedLaws C Cl cl b, JetBound (logJet i.law) 1 N 1 C' := by
  refine ⟨|b| ^ 3 * (|C| * (|b| ^ 3 * |b|)), fun i hi => ⟨by positivity, fun A hA h hh x j => ?_⟩⟩
  obtain ⟨hε, H, hR⟩ := id hi
  have hr1 := hR.1
  have hr0 := one_pos.trans_le hr1
  have hb0 := hr0.trans_le hR.2
  have hA0 := one_pos.trans_le hA
  have hi0 : j = 0 := Subsingleton.elim _ _
  subst hi0
  have h1 := H.first i.R rfl h (isSource_of_growsBy hh) _ _ (isUnitProbe_single i.ε hr0 (x 0))
  have h2 := sourceAmplitude_le i.ε hr1 hA0.le hh (x 0)
  have h3 : 0 ≤ sourceAmplitude i.ε i.R (siteToSpace (x 0)) h := amplitudeFrom_nonneg hr0 fun _ => norm_nonneg _
  have hW := siteWeight_pos (x 0)
  have h4 : |logZDeriv (i.law h) fun k => i.R ^ (-((3 + alphaExp i.ε) / 2)) • deltas x k| ≤ |C| * (b ^ 3 * b * A * siteWeight (x 0)) := by
    have e : logZDeriv (i.law h) (fun k => i.R ^ (-((3 + alphaExp i.ε) / 2)) • deltas x k) = fieldPairing (i.R ^ (-((3 + alphaExp i.ε) / 2)) • (Pi.single (x 0) 1 : Field)) (fieldMean (i.law h)) := by
      rw [fieldPairing_smul_single, logZDeriv, jointCumulant_fin_one]
      simp only [deltas, fieldPairing_smul_single]
      rw [integral_const_mul]
      rfl
    rw [e]
    refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h3).trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg C)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_cube hε hR) hR.2 hr0.le (by positivity)) hA0.le) hW.le
  have h5 := value_le hi le_rfl (isSource_of_growsBy hh) x h4
  have h6 : siteDiam x = 0 := by
    refine Metric.diam_subsingleton ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Subsingleton.elim i j]
  rw [h6, add_zero, one_pow, inv_one, mul_one, pow_one, pow_one, abs_of_pos hb0]
  refine h5.trans_eq ?_
  ring

/-- **The weak laws are a family with uniform bounds.** -/
theorem lawFam_weak (hcl : ∀ l, 0 < cl l) (C : ℝ) (Cl : ℕ → ℝ) (b : ℝ) : LawFam (boundedLaws C Cl cl b) LawIndex.law := by
  have key (i : LawIndex) (hi : i ∈ boundedLaws C Cl cl b) := logZIsLocalJet i.ε hi.1 i.g i.lam i.R hi.2.1.param (one_pos.trans_le hi.2.2.1) (hi.2.1.chi i.R rfl)
  refine ⟨fun i hi h hh => (LogZ.cutLaw_exists hi.1 hi.2.1.param (one_pos.trans_le hi.2.2.1) (hi.2.1.chi i.R rfl) hh).2, fun i hi => (key i hi).2.1, fun i hi => (key i hi).2.2, fun n hn N => ?_⟩
  rcases hn.eq_or_lt with rfl | hn2
  · exact rapid_first N
  · exact rapid_higher hcl hn2 N

theorem RapidFam.comp {ι κ : Type*} {s : Set ι} {T : ι → SourceJet} {p : ℕ} (hT : RapidFam s T p) (ρ : κ → ι) {s' : Set κ} (h : ∀ k ∈ s', ρ k ∈ s) : RapidFam s' (fun k => T (ρ k)) p := fun n hn N => by
  obtain ⟨C, hC⟩ := hT n hn N
  exact ⟨C, fun k hk => hC _ (h k hk)⟩

theorem FastFam.comp {ι κ : Type*} {s : Set ι} {P : ι → Site → ℝ} (hP : FastFam s P) (ρ : κ → ι) {s' : Set κ} (h : ∀ k ∈ s', ρ k ∈ s) : FastFam s' fun k => P (ρ k) := fun M => by
  obtain ⟨κ, hκ, H⟩ := hP M
  exact ⟨κ, hκ, fun k hk => H _ (h k hk)⟩

theorem LawFam.comp {ι κ : Type*} {s : Set ι} {μ : ι → Field → Measure Field} (hμ : LawFam s μ) (ρ : κ → ι) {s' : Set κ} (h : ∀ k ∈ s', ρ k ∈ s) : LawFam s' fun k => μ (ρ k) :=
  ⟨fun k hk => hμ.moments _ (h k hk), fun k hk => hμ.jet _ (h k hk), fun k hk => hμ.isLocal _ (h k hk), hμ.rapid.comp ρ h⟩

/-! ### The laws of one flow -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The laws at the lengths in a compact interval, for fixed parameters. -/
theorem lawFam_length (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {I : Set ℝ} (H : LawBounds ε g lam C Cl cl I) (hI : I ⊆ Set.Icc 1 b) : LawFam I (cutLaw ε g lam) :=
  (lawFam_weak H.pos C Cl b).comp (fun R => ⟨ε, g, lam, R⟩) fun _ hR => ⟨hε, H.subset (Set.singleton_subset_iff.2 hR), hI hR⟩

theorem fastFam_flowKernel (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : FastFam (Set.Icc a b) (flowKernel ε) := fun M => exists_flowKernel_decay ε ha hab M

theorem fastFam_rateKernel (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : FastFam (Set.Icc a b) (LogZ.rateKernel ε) := fun M => by
  obtain ⟨κ, hκ, H⟩ := exists_flowKernel_decay ε ha hab M
  refine ⟨a⁻¹ * κ, by positivity, fun r hr y => ?_⟩
  have hr0 := ha.trans_le hr.1
  rw [LogZ.rateKernel, abs_mul, abs_of_pos (inv_pos.2 hr0), mul_assoc]
  exact mul_le_mul (inv_anti₀ ha hr.1) (H r hr y) (abs_nonneg _) (inv_nonneg.2 ha.le)

theorem rateKernel_neg (ε r : ℝ) (y : Site) : LogZ.rateKernel ε r (-y) = LogZ.rateKernel ε r y := by rw [LogZ.rateKernel, LogZ.rateKernel, flowKernel_neg]

/-- **In the length the laws move with the rate `R⁻¹ Q_R`.** -/
theorem movesWith_length (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {a : ℝ} (ha : 0 < a) (hμ : LawFam (Set.Icc a b) (cutLaw ε g lam)) (hgb : IsFerroParam g (-lam)) (hχ : ∀ r ∈ Set.Icc a b, cutSusceptibility ε g lam r < ⊤) :
    MovesWith (Set.Icc a b) (cutLaw ε g lam) (LogZ.rateKernel ε) := fun r hr n hn h hh q hq => by
  have h1 := (logZFlow ε hε g lam r hgb (ha.trans_le hr.1) (hχ r hr) n hn h hh q hq).2.2
  have hab := hr.1.trans hr.2
  refine h1.congr_deriv ?_
  have h2 := pairJet_eq hμ (fastFam_flowKernel ε ha hab) hr hn hh hq
  have h3 : pairJet (LogZ.rateKernel ε r) (cutLaw ε g lam r) n h q = r⁻¹ * pairJet (flowKernel ε r) (cutLaw ε g lam r) n h q := by
    simp only [pairJet, pairTerm, LogZ.rateKernel, mul_assoc, tsum_mul_left]
    ring
  rw [h3, h2]
  rfl

end Phi44Eps.Proofs.SourceFlow
