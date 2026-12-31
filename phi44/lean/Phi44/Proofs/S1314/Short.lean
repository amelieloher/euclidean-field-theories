module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseStep
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Short.Force
import Phi44.Proofs.S1314.Short.Marginal
import Phi44.Proofs.S1314.Short.Momentum
import Phi44.Proofs.S12.CBound.Norm
import Phi44.Proofs.S12.CBound.Tuning
import Phi44.Proofs.S1314.Mobility.Eventually
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The response beyond the wavelength, Theorem 13.5 (paper lines 4628–4660) -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

open CBound MobilityAux

private theorem scale_sqNorm {ι : Type} (μ : Measure (ι → ℝ)) (F : (ι → ℝ) → ℂ) (a : ℝ) :
    sqNorm μ ((a : ℂ) • F) = ENNReal.ofReal (a ^ 2) * sqNorm μ F := by
  unfold sqNorm
  simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by simp)]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
    Real.norm_eq_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

private theorem sqBound_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (b ^ 2) :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hab 2)

private theorem lag_exists {b κ C : ℝ} (hb : 1 < b) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ k : ℕ, 1 ≤ k ∧ C * b ^ (-(2 * κ * k)) ≤ 1 / 4 := by
  let q := b ^ (-(2 * κ))
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith only [hκ])
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q by dsimp [q]; positivity) hq
  have he : ∀ᶠ k : ℕ in atTop, q ^ k ≤ (1 / 4 : ℝ) / C :=
    ht.eventually (eventually_le_nhds (by positivity))
  obtain ⟨k, hk, hkle⟩ := (he.and (eventually_ge_atTop (1 : ℕ))).exists
  refine ⟨k, hkle, ?_⟩
  have hp : q ^ k = b ^ (-(2 * κ * k)) := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b)]
    congr 1
    ring
  rw [hp] at hk
  linarith only [(le_div_iff₀ hC).mp hk]

private theorem response_of_joint {ι κ : Type} {μ : Measure (ι → ℝ)} {ν : Measure (κ → ℝ)}
    {K : (κ → ℝ) → Measure (ι → ℝ)} (hK : Measurable K)
    (hp : ∀ y, IsProbabilityMeasure (K y)) (hm : ν.bind K = μ)
    {W : (ι → ℝ) → ℂ} {v : (κ → ℝ) → ℂ} (hv : MemLp v 2 ν)
    {R δ : ℝ} (hR : 0 < R)
    (hV : lpNorm v 2 ν ≤ δ / 4)
    (hE : (∫⁻ y, ∫⁻ x, ‖W x / (R : ℂ) - v y‖ₑ ^ 2 ∂K y ∂ν) ≤
      ENNReal.ofReal ((δ / 4) ^ 2)) :
    sqNorm μ W ≤ ENNReal.ofReal ((δ * R) ^ 2) := by
  have hvt : sqNorm ν v ≤ ENNReal.ofReal ((δ / 4) ^ 2) := by
    rw [sqNorm_eq hv]
    exact sqBound_mono lpNorm_nonneg hV
  have hmarg := joint_sq_bound hK hp (u := fun x => W x / (R : ℂ)) hv.aestronglyMeasurable
  have hn : sqNorm μ (fun x => W x / (R : ℂ)) ≤ ENNReal.ofReal (δ ^ 2) := by
    refine (hm ▸ hmarg).trans ((add_le_add (mul_le_mul_right hE 2) (mul_le_mul_right hvt 2)).trans ?_)
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg δ])
  have heq : W = (R : ℂ) • (fun x => W x / (R : ℂ)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [show (R : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hR.ne']
  rw [heq, scale_sqNorm]
  refine (mul_le_mul_right hn _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

private theorem resolvent_scaled {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
    {S : Set ((ι → ℝ) → ℂ)} {z f : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ}
    {B : ℝ} (hB : 0 < B) (hf : IsFormResolvent μ S (B⁻¹ ^ 2) z f G) :
    lpNorm (((B⁻¹ : ℝ) : ℂ) • f) 2 μ ≤ B * lpNorm z 2 μ := by
  rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ = B * (B⁻¹ ^ 2 * lpNorm f 2 μ) := by field_simp [hB.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (form_norm (by positivity) hf) hB.le

private theorem finite_depth {P : ℕ → ℕ → Prop} (hP : ∀ j, ∃ d, ∀ M ≥ d, P j M) (m : ℕ) :
    ∃ d ≥ m, ∀ M ≥ d, ∀ j ≤ m, P j M := by
  induction m with
  | zero =>
    obtain ⟨d, hd⟩ := hP 0
    exact ⟨d, Nat.zero_le _, fun M hM j hj => Nat.le_zero.mp hj ▸ hd M hM⟩
  | succ m ih =>
    obtain ⟨d, _, hd⟩ := ih
    obtain ⟨e, he⟩ := hP (m + 1)
    refine ⟨max (m + 1) (max d e), le_max_left .., fun M hM j hj => ?_⟩
    have hh := (le_max_right (m + 1) (max d e)).trans hM
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · exact he M ((le_max_right d e).trans hh)
    · exact hd M ((le_max_left d e).trans hh) j (Nat.lt_succ_iff.mp hj')

/-- Theorem 13.5, conditional on the estimates and law identities assumed here. -/
public theorem shortWaves_of (h1 : Phi44.PredictionBeyondWavelength.Stmt)
    (h2 : Phi44.ResponseStep.Stmt) (h3 : Phi44.ResponseUpToWavelength.Stmt)
    (h4 : Phi44.ResponseComparison.Stmt) (h5 : Phi44.SourceResolvent.Stmt)
    (h6 : Phi44.FlowExports.Stmt) (h7 : Phi44.TunedMass.Stmt)
    (h8 : Phi44.ChainConsistency.Stmt) (h9 : Phi44.ChainDomination.Stmt)
    (_h10 : Phi44.FormResolvent.ExistsUnique.Stmt) : Phi44.ShortWaves.Stmt := by
  have hkap : TunedSetup.Eventually (fun D => 0 < D.kap ∧ D.kap ≤ 2) := by
    unfold TunedSetup.Eventually
    have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ≤ 2 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 2))
    filter_upwards [self_mem_nhdsWithin, hsmall] with κ hκ hκ₂
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ _ _ _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨hκ, hκ₂⟩
  unfold PredictionBeyondWavelength.Stmt at h1
  unfold ResponseStep.Stmt at h2
  unfold ResponseUpToWavelength.Stmt at h3
  unfold ResponseComparison.Stmt at h4
  unfold SourceResolvent.Stmt at h5
  unfold ShortWaves.Stmt
  apply tunedEventually_mono _ (tunedEventually_and h1 (tunedEventually_and h2
    (tunedEventually_and h3 (tunedEventually_and h4 (tunedEventually_and h5
      (tunedEventually_and (Short.force_bound h6)
        (tunedEventually_and (tuning h7) (tunedEventually_and hkap tunedEventually_three_le_b))))))))
  intro P ⟨⟨Cp, hCp, hpred⟩, ⟨Cs, hCs, hstep⟩, ⟨Cw, hCw, hwave⟩,
    ⟨Ce, hCe, hentry⟩, hres, ⟨Cf, hCf, hforce⟩, ⟨c, hc, Ct, hCt, htune⟩, ⟨hκ, hκ₂⟩, hb⟩
  let b : ℝ := P.b
  have hb₁ : 1 < b := by
    change (1 : ℝ) < (P.b : ℝ)
    exact_mod_cast (show 1 < P.b by omega)
  have hb₀ : 0 < b := zero_lt_one.trans hb₁
  obtain ⟨lag, hlag, hdecay⟩ := lag_exists hb₁ hκ hCs
  let r : ℝ := b ^ (-(P.kap / 2))
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hb₀ _
  have hr₁ : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb₁.le (by linarith only [hκ])
  let q : ℝ := b ^ P.kap
  have hq : 1 < q := Real.one_lt_rpow hb₁ hκ
  have hqr : 1 ≤ q * r := by
    dsimp [q, r]
    rw [← Real.rpow_add hb₀, ← Real.rpow_zero b]
    exact Real.rpow_le_rpow_of_exponent_le hb₁.le (by linarith only [hκ])
  let C₀ := Cw + Ce / c
  let F₀ := Cf * (Ct / c + Cp)
  let base := C₀ * b ^ (2 * lag) / r ^ (2 * lag)
  let step := b ^ lag * F₀ / r ^ lag
  let D := 1 + c⁻¹ + base + 4 * step
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hF₀ : 0 < F₀ := by dsimp [F₀]; positivity
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  have hstep₀ : 0 ≤ step := by dsimp [step]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hDg : c⁻¹ ≤ D := by dsimp [D]; linarith only [hbase, hstep₀]
  have hDb : base ≤ D := by dsimp [D]; linarith only [inv_pos.mpr hc, hstep₀]
  have hDs : step ≤ D / 4 := by dsimp [D]; linarith only [inv_pos.mpr hc, hbase]
  have hC₀D : C₀ ≤ D := by
    refine le_trans ?_ hDb
    apply (le_div_iff₀ (pow_pos hr₀ _)).mpr
    exact (mul_le_of_le_one_right hC₀.le (pow_le_one₀ hr₀.le hr₁)).trans
      (le_mul_of_one_le_right hC₀.le (one_le_pow₀ hb₁.le))
  let ε : ℝ := min ((max D 1 * Ct)⁻¹) ((q - 1) / (q * Ct ^ 2))
  have hε : 0 < ε := by dsimp [ε]; exact lt_min (by positivity) (div_pos (sub_pos.mpr hq) (by positivity))
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g ≤ ε :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hpred, hstep lag hlag, hwave, hentry, hres, hforce, htune, hsmall, self_mem_nhdsWithin]
    with g hpredict hs hw he hrsolve hf ht hg hg₀
  have hg₀ : 0 < g := hg₀
  have hgC : max D 1 * Ct * g ≤ 1 := by
    have h := hg.trans (min_le_left _ _)
    have hh : 0 < max D 1 * Ct := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hCt
    exact (le_inv_mul_iff₀ hh).mp (by simpa only [mul_one] using h)
  have hgr : q * Ct ^ 2 * g ≤ q - 1 := by
    simpa only [mul_comm g] using (le_div_iff₀ (show 0 < q * Ct ^ 2 by positivity)).mp
      (hg.trans (min_le_right _ _))
  intro T m
  obtain ⟨M₀, hM₀, hAll⟩ := finite_depth (hpredict T) m
  refine ⟨M₀, ?_⟩
  intro M hM' hM p hp i hi A Z G hresponse
  have hm := hM₀.trans hM'
  let Ch := depthChain P.b P.Q M (T.lam M) g
  let μ := spinLaw P.b P.Q M (T.lam M) g
  let W := fun R : ℝ => nonlinearResponse μ (wave p) (Z R)
  let gm := T.coup M
  let l := P.ell
  let δ (n : ℕ) := D * gm (min n i) * r ^ (n - i)
  have hl (n) : 0 < l n := pow_pos hb₀ _
  have hlmono {n t : ℕ} (h : n ≤ t) : l n ≤ l t := pow_le_pow_right₀ hb₁.le h
  have hlo (n) (hn : n ≤ M) : c / (g⁻¹ + n) ≤ gm n := (ht T M hM n hn).1
  have hup (n) (hn : n ≤ M) : gm n ≤ Ct * g := by
    refine (ht T M hM n hn).2.1.trans ?_
    apply (div_le_iff₀ (by positivity : 0 < g⁻¹ + (n : ℝ))).mpr
    rw [mul_add, mul_assoc Ct, mul_inv_cancel₀ hg₀.ne', mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have hgm (n) (hn : n ≤ M) : 0 < gm n := (div_pos hc (by positivity)).trans_le (hlo n hn)
  have hcap (n) (hn : n ≤ M) : max D 1 * gm n ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hup n hn) (by positivity)).trans (by simpa only [mul_assoc] using hgC)
  have hgm_cap (n) (hn : n ≤ M) : gm n ≤ 1 := by
    exact (le_mul_of_one_le_left (hgm n hn).le (le_max_right _ _)).trans (hcap n hn)
  have hzero : c * g ≤ gm 0 := by
    simpa only [Nat.cast_zero, add_zero, div_inv_eq_mul] using hlo 0 (Nat.zero_le _)
  have hzeroδ : g ≤ δ 0 := by
    simpa only [δ, Nat.zero_min, Nat.zero_sub, pow_zero, mul_one] using
      (show g ≤ D * gm 0 by
        calc
          g = c⁻¹ * (c * g) := by field_simp
          _ ≤ D * gm 0 := mul_le_mul hDg hzero (by positivity) hD.le)
  have hratio (n) (hn : n < M) : gm n ≤ q * gm (n + 1) := by
    have hh := (abs_le.mp ((ht T M hM n hn.le).2.2.2.2 hn)).1
    have hn₀ := hgm n hn.le
    have hnext : (1 - Ct * gm n) * gm n ≤ gm (n + 1) :=
      (le_div_iff₀ hn₀).mp (by linarith only [hh])
    have hqg := mul_le_mul_of_nonneg_left (hup n hn.le) (show 0 ≤ q * Ct by positivity)
    have hqg' : 1 ≤ q * (1 - Ct * gm n) := by nlinarith only [hqg, hgr]
    calc
      gm n = 1 * gm n := (one_mul _).symm
      _ ≤ q * (1 - Ct * gm n) * gm n := mul_le_mul_of_nonneg_right hqg' hn₀.le
      _ ≤ q * gm (n + 1) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnext (by positivity)
  have hgmono (j) (hij : i ≤ j) (hj : j ≤ M) : gm j ≤ (Ct / c) * gm i := by
    have hdeni : 0 < g⁻¹ + (i : ℝ) := by positivity
    have hdenj : 0 < g⁻¹ + (j : ℝ) := by positivity
    calc
      gm j ≤ Ct / (g⁻¹ + (j : ℝ)) := (ht T M hM j hj).2.1
      _ ≤ Ct / (g⁻¹ + (i : ℝ)) :=
        div_le_div_of_nonneg_left hCt.le hdeni (add_le_add_right (Nat.cast_le.mpr hij) _)
      _ = (Ct / c) * (c / (g⁻¹ + (i : ℝ))) := by field_simp [hc.ne', hdeni.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlo i (hij.trans hj)) (by positivity)
  have hδlo (n) (hn : n ≤ M) : 0 < δ n :=
    mul_pos (mul_pos hD (hgm _ ((min_le_left _ _).trans hn))) (pow_pos hr₀ _)
  have hδhi (n) (hn : n ≤ M) : δ n ≤ 1 := by
    refine (mul_le_of_le_one_right (mul_nonneg hD.le (hgm _ ((min_le_left _ _).trans hn)).le)
      (pow_le_one₀ hr₀.le hr₁)).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_max_left D 1) (hgm _ ((min_le_left _ _).trans hn)).le).trans
      (hcap _ ((min_le_left _ _).trans hn))
  have hδstep (n) (hn : n < M) : δ n ≤ q * δ (n + 1) := by
    by_cases hni : n < i
    · have hni' : n + 1 ≤ i := hni
      simp only [δ, min_eq_left hni.le, min_eq_left hni', Nat.sub_eq_zero_of_le hni.le,
        Nat.sub_eq_zero_of_le hni', pow_zero, mul_one]
      rw [mul_left_comm q D]
      exact mul_le_mul_of_nonneg_left (hratio n hn) hD.le
    · have hni' : i ≤ n := by omega
      have hin : i ≤ n + 1 := by omega
      have heq : n + 1 - i = n - i + 1 := by omega
      simp only [δ, min_eq_right hni', min_eq_right hin, heq, pow_succ]
      calc
        _ = (D * gm i * r ^ (n - i)) * 1 := by ring
        _ ≤ (D * gm i * r ^ (n - i)) * (q * r) :=
          mul_le_mul_of_nonneg_left hqr (by have := hgm i (hi.trans hm); positivity)
        _ = _ := by ring
  have hrate (n) (hin : i ≤ n) : r ^ (n - i) = b ^ (-(P.kap * ((n : ℝ) - i) / 2)) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hb₀.le, Nat.cast_sub hin]
    congr 1
    ring
  have hband (n) : l n ∈ Set.Icc (l n) (l (n + 1)) := ⟨le_rfl, hlmono (Nat.le_succ _)⟩
  have cmp := he T M hM p A Z G hresponse
  have hbelow (n) (hn : n ≤ i) :
      sqNorm μ (W (l n)) ≤ ENNReal.ofReal ((C₀ * gm n * l n) ^ 2) := by
    by_cases hI : i = 0
    · have hn₀ : n = 0 := by omega
      subst n
      have hh := (cmp (l 0) (l 0) (hl 0) le_rfl).1
      change sqNorm μ (W (l 0)) ≤ ENNReal.ofReal ((Ce * g * l 0 ^ 2) ^ 2) at hh
      refine hh.trans (sqBound_mono (by positivity) ?_)
      have hl0 : l 0 = 1 := pow_zero _
      rw [hl0, one_pow, mul_one, mul_one]
      calc
        _ = (Ce / c) * (c * g) := by field_simp [hc.ne']
        _ ≤ _ := mul_le_mul (by dsimp [C₀]; linarith only [hCw]) hzero (by positivity) hC₀.le
    · have hw₀ := Short.wavelength (show 2 ≤ P.b by omega) hp (Nat.pos_of_ne_zero hI)
      have hw₁ : omegaSymbol (torusMomentum p) ≤ (l n ^ 2)⁻¹ :=
        hw₀.trans (inv_anti₀ (pow_pos (hl n) 2) (pow_le_pow_left₀ (hl n).le (hlmono hn) 2))
      have hh := ((hw T M hM n (hn.trans (hi.trans hm)) p hw₁ A Z G hresponse).2.1
        (l n) (hband n)).1
      refine hh.trans (sqBound_mono (mul_nonneg (mul_nonneg hCw.le (hgm n (hn.trans (hi.trans hm))).le) (hl n).le) ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ Ce / c))
          (hgm n (hn.trans (hi.trans hm))).le) (hl n).le
  have bound (n) (hn : n ≤ m) : sqNorm μ (W (l n)) ≤ ENNReal.ofReal ((δ n * l n) ^ 2) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hnM := hn.trans hm
      by_cases hni : n ≤ i
      · refine (hbelow n hni).trans (sqBound_mono (mul_nonneg (mul_nonneg hC₀.le (hgm n hnM).le) (hl n).le) ?_)
        simp only [δ, min_eq_left hni, Nat.sub_eq_zero_of_le hni, pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀D (hgm n hnM).le) (hl n).le
      have hin : i ≤ n := by omega
      by_cases hbasecase : n < max (2 * lag) (i + lag)
      · have hd : n - i ≤ 2 * lag := by omega
        have hlength : l n = l i * b ^ (n - i) := by
          change b ^ n = b ^ i * b ^ (n - i)
          rw [← pow_add, Nat.add_sub_cancel' hin]
        have hmul := (cmp (l n) (l i) (hl i) (hlmono hin)).2.1
        refine hmul.trans ((mul_le_mul_right (hbelow i le_rfl) _).trans ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        have heq : (l n / l i) ^ 4 * (C₀ * gm i * l i) ^ 2 =
            (C₀ * gm i * b ^ (n - i) * l n) ^ 2 := by
          rw [hlength]
          field_simp [(hl i).ne']
        rw [heq]
        apply sqBound_mono
        · exact mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (hgm i (hi.trans hm)).le)
            (pow_nonneg hb₀.le _)) (hl n).le
        have hbnd : C₀ * b ^ (n - i) ≤ D * r ^ (n - i) := by
          calc
            _ ≤ C₀ * b ^ (2 * lag) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb₁.le hd) hC₀.le
            _ = base * r ^ (2 * lag) := by dsimp [base]; field_simp [(pow_pos hr₀ (2 * lag)).ne']
            _ ≤ D * r ^ (n - i) := mul_le_mul hDb (pow_le_pow_of_le_one hr₀.le hr₁ hd) (by positivity) hD.le
        simpa only [δ, min_eq_right hin, mul_right_comm D (gm i), mul_right_comm C₀ (gm i)] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbnd (hgm i (hi.trans hm)).le) (hl n).le
      have htwo : 2 * lag ≤ n := by omega
      have hlagn : lag ≤ n := by omega
      let j := n - lag
      have hij : i ≤ j := by omega
      have hjn : j ≤ n := Nat.sub_le _ _
      have hjM := hjn.trans hnM
      have hσ : l j ^ 2 / l n ^ 2 = (b ^ lag)⁻¹ ^ 2 := by
        have heq : l n = l j * b ^ lag := by
          change b ^ n = b ^ j * b ^ lag
          rw [← pow_add, Nat.sub_add_cancel hlagn]
        rw [heq]
        field_simp [(hl j).ne', hb₀.ne']
      have hσpos : 0 < l j ^ 2 / l n ^ 2 := div_pos (pow_pos (hl j) _) (pow_pos (hl n) _)
      obtain ⟨f, Gf, hform⟩ := (hrsolve T M hM p j hjM).2.2.2.2 _ hσpos
      let ν := T.law M j
      have hff : MemLp f 2 ν := hform.2.2.1.1
      have hPj := (hAll M hM' j (hjn.trans hn)) hM hjM p hp hij
      have hFj := hf T M hM j hjM p hp hij (hgm j hjM) (hgm_cap j hjM) hform.1
        Cp hCp.le (hgm i (hi.trans hm)).le hPj
      have hFj' : lpNorm (Ch.source p j hjM) 2 ν ≤ F₀ * gm i * r ^ (j - i) := by
        rw [← hrate j hij] at hFj
        have hPow : b ^ (-((j : ℝ) - i)) ≤ r ^ (j - i) := by
          rw [hrate j hij]
          exact Real.rpow_le_rpow_of_exponent_le hb₁.le (by
            have hz : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
            nlinarith only [mul_nonneg (sub_nonneg.mpr hκ₂) hz])
        refine hFj.trans ((mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (hgmono j hij hjM) hPow (by positivity) (by have := hgm i (hi.trans hm); positivity))
          le_rfl) hCf.le).trans_eq ?_)
        dsimp [F₀]
        ring
      let v := (((b ^ lag)⁻¹ : ℝ) : ℂ) • f
      have hv : MemLp v 2 ν := hff.const_smul _
      have hspl : r ^ (n - i) = r ^ (j - i) * r ^ lag := by
        rw [← pow_add]
        congr 1
        omega
      have hvb : lpNorm v 2 ν ≤ δ n / 4 := by
        have hform' := hform
        rw [hσ] at hform'
        refine (resolvent_scaled (pow_pos hb₀ lag) hform').trans ?_
        refine (mul_le_mul_of_nonneg_left hFj' (by positivity)).trans ?_
        have hEq : step * r ^ lag = b ^ lag * F₀ := by dsimp [step]; field_simp [(pow_pos hr₀ lag).ne']
        calc
          _ = (b ^ lag * F₀) * (gm i * r ^ (j - i)) := by ring
          _ = step * (gm i * r ^ (n - i)) := by rw [hspl, ← hEq]; ring
          _ ≤ D / 4 * (gm i * r ^ (n - i)) :=
            mul_le_mul_of_nonneg_right hDs (by have := hgm i (hi.trans hm); positivity)
          _ = _ := by rw [show δ n = D * gm i * r ^ (n - i) by simp only [δ, min_eq_right hin]]; ring
      have hhyp : ResponseHypothesis Ch p Z P.kap n δ :=
        ⟨hnM, fun t ht' => ⟨hδlo t (ht'.trans hnM), hδhi t (ht'.trans hnM)⟩,
          hzeroδ, fun t ht' => ⟨hδstep t (ht'.trans_le hnM), ih t ht' (ht'.le.trans hn)⟩⟩
      have hst := hs T M hM p A Z G hresponse n hnM δ hhyp htwo (l n) (hband n) f Gf hform
      have hv_eq (x) : v x = (Real.sqrt (l j ^ 2 / l n ^ 2) : ℂ) * f x := by
        rw [hσ, Real.sqrt_sq (by positivity)]
        rfl
      have herr : (∫⁻ y, ∫⁻ x, ‖W (l n) x / (l n : ℂ) - v y‖ₑ ^ 2
          ∂Ch.spinsLawGiven j hjM y ∂ν) ≤ ENNReal.ofReal ((δ n / 4) ^ 2) := by
        have hnorm : (∫⁻ y, ∫⁻ x, ‖W (l n) x / (l n : ℂ) - v y‖ₑ ^ 2
            ∂Ch.spinsLawGiven j hjM y ∂ν) =
            ∫⁻ y, ∫⁻ x, ‖W (l n) x / (l n : ℂ) - (Real.sqrt (l j ^ 2 / l n ^ 2) : ℂ) * f y‖ₑ ^ 2
            ∂Ch.spinsLawGiven j hjM y ∂ν := by
          apply lintegral_congr fun y => ?_
          apply lintegral_congr fun x => ?_
          exact congrArg (fun z : ℂ => ‖W (l n) x / (l n : ℂ) - z‖ₑ ^ 2) (hv_eq y)
        rw [hnorm]
        refine hst.trans (sqBound_mono ?_ ?_)
        · exact mul_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg hb₀.le _)) (hδlo n hnM).le
        · have hbnd := mul_le_mul_of_nonneg_right hdecay (hδlo n hnM).le
          linarith only [hbnd]
      have hH (t : ℕ) : Measurable (Ch.H t) := by
        by_cases htM : t ≤ M
        · exact (Short.tunedEnergySmooth T hM htM).continuous.measurable
        · cases t with
          | zero => exact (htM (Nat.zero_le _)).elim
          | succ t =>
            change Measurable (flowEnergy P.b P.Q M (T.lam M) g (t + 1))
            rw [flowEnergy, dite_eq_right htM]
            exact measurable_const
      obtain ⟨hK, hprob, hbind⟩ := Short.spinMarginal h8 h9 P.b P.Q M (T.lam M) g hg₀ j hjM hH
      exact response_of_joint hK hprob hbind hv (hl n) hvb herr
  change sqNorm μ (W (l m)) ≤ ENNReal.ofReal ((D * gm i * b ^ (-(P.kap * ((m : ℝ) - i) / 2)) * l m) ^ 2)
  simpa only [δ, min_eq_right hi, hrate m hi] using bound m le_rfl

end Phi44.Proofs
