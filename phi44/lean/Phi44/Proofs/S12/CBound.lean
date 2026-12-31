module

public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseStep
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.CBound.Source
import Phi44.Proofs.S12.CBound.Tuning
import Phi44.Proofs.S12.CBound.Marginal
import Phi44.Proofs.S12.CBound.Norm
import Phi44.Proofs.S1314.Mobility.Eventually
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The response up to a wavelength, Theorem 12.10 (lines 4411–4441) -/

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

public theorem responseUpToWavelength_of (h1 : Phi44.ResponseStep.Stmt)
    (h2 : Phi44.ResponseComparison.Stmt) (h3 : Phi44.AveragedGradients.Stmt)
    (h4 : Phi44.SourceResolvent.Stmt) (h5 : Phi44.FlowExports.Stmt) (h6 : Phi44.TunedMass.Stmt)
    (h7 : Phi44.FlowDomain.Stmt) (_h8 : Phi44.FormResolvent.ExistsUnique.Stmt) :
    Phi44.ResponseUpToWavelength.Stmt := by
  have hkap : TunedSetup.Eventually (fun D => 0 < D.kap) := by
    unfold TunedSetup.Eventually
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ _ _ _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => hκ
  unfold ResponseStep.Stmt at h1
  unfold ResponseComparison.Stmt at h2
  unfold AveragedGradients.Stmt at h3
  unfold SourceResolvent.Stmt at h4
  unfold ResponseUpToWavelength.Stmt
  apply tunedEventually_mono _ (tunedEventually_and h1 (tunedEventually_and h2
    (tunedEventually_and h3 (tunedEventually_and h4 (tunedEventually_and (source_bound h5)
      (tunedEventually_and (tuning h6) (tunedEventually_and hkap tunedEventually_three_le_b)))))))
  intro P ⟨⟨Cs, hCs, hstep⟩, ⟨Ce, hCe, hentry⟩, ⟨Ca, hCa, havg⟩, hres, ⟨Cf, hCf, hforce⟩,
    ⟨c, hc, Ct, hCt, htune⟩, hκ, hb⟩
  let b : ℝ := P.b
  have hb₁ : 1 < b := by
    change (1 : ℝ) < (P.b : ℝ)
    exact_mod_cast (show 1 < P.b by omega)
  have hb₀ : 0 < b := zero_lt_one.trans hb₁
  obtain ⟨k, hk, hdecay⟩ := lag_exists hb₁ hκ hCs
  let F : ℝ := Cf * (2 * Ct / c)
  let D : ℝ := 1 + c⁻¹ + Ce * ((1 + 2 * (k : ℝ)) / c) * b ^ (2 * k) + 4 * b ^ k * F
  have hD : 0 < D := by dsimp [D, F]; positivity
  have hDg : c⁻¹ ≤ D := by dsimp [D, F]; linarith only [show 0 ≤ Ce * ((1 + 2 * (k : ℝ)) / c) * b ^ (2 * k) by positivity,
    show 0 ≤ 4 * b ^ k * (Cf * (2 * Ct / c)) by positivity]
  have hDbase : Ce * ((1 + 2 * (k : ℝ)) / c) * b ^ (2 * k) ≤ D := by
    dsimp [D, F]
    linarith only [inv_pos.mpr hc, show 0 ≤ 4 * b ^ k * (Cf * (2 * Ct / c)) by positivity]
  have hDstep : b ^ k * F ≤ D / 4 := by
    dsimp [D, F]
    linarith only [inv_pos.mpr hc, show 0 ≤ Ce * ((1 + 2 * (k : ℝ)) / c) * b ^ (2 * k) by positivity]
  clear_value D
  let C : ℝ := D + b ^ 2 * D + Ca * D + Ce + b ^ 2 * D ^ 2 * Ct ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hCb : 0 ≤ b ^ 2 * D := by positivity
  have hCsum : 0 ≤ b ^ 2 * D ^ 2 * Ct ^ 2 := by positivity
  have hCD : D ≤ C := by dsimp [C]; linarith only [hCb, hCsum, mul_pos hCa hD, hCe]
  have hCW : b ^ 2 * D ≤ C := by dsimp [C]; linarith only [hD, hCe, mul_pos hCa hD, hCsum]
  have hCA : Ca * D ≤ C := by dsimp [C]; linarith only [hD, hCe, hCb, hCsum]
  have hCα : Ce + b ^ 2 * D ^ 2 * Ct ^ 2 ≤ C := by
    dsimp [C]
    linarith only [hD, mul_pos hCa hD, hCb]
  let q : ℝ := b ^ P.kap
  have hq : 1 < q := Real.one_lt_rpow hb₁ hκ
  let ε : ℝ := min 1 (min (k : ℝ)⁻¹ (min ((max C 1 * Ct)⁻¹) ((q - 1) / (q * Ct ^ 2))))
  have hε : 0 < ε := by
    dsimp [ε]
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact lt_min zero_lt_one (lt_min (inv_pos.mpr hk') (lt_min
      (by positivity) (div_pos (sub_pos.mpr hq) (by positivity))))
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g ≤ ε :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε)
  refine ⟨C, hC, ?_⟩
  clear_value C
  filter_upwards [hstep k hk, hentry, havg, hres, hforce, htune, hsmall, self_mem_nhdsWithin]
    with g hs he ha hr hf ht hg hg₀
  have hg₀ : 0 < g := hg₀
  have hg1 : g ≤ 1 := hg.trans (min_le_left _ _)
  have hgk : (k : ℝ) * g ≤ 1 := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_inv_mul_iff₀ hk').mp (by simpa only [mul_one] using h)
  have hgC : max C 1 * Ct * g ≤ 1 := by
    have h := hg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh : 0 < max C 1 * Ct := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hCt
    exact (le_inv_mul_iff₀ hh).mp (by simpa only [mul_one] using h)
  have hgr : q * Ct ^ 2 * g ≤ q - 1 := by
    have h := hg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [mul_comm g] using (le_div_iff₀ (show 0 < q * Ct ^ 2 by positivity)).mp h
  intro T M hM m hm p hp A Z G hresponse
  dsimp only
  let Ch := depthChain P.b P.Q M (T.lam M) g
  let μ := spinLaw P.b P.Q M (T.lam M) g
  let W := fun R : ℝ => nonlinearResponse μ (wave p) (Z R)
  let α := fun R : ℝ => responseCoeff μ (wave p) (Z R)
  let gm := T.coup M
  let l := P.ell
  have hl (i) : 0 < l i := by change 0 < b ^ i; positivity
  have hlmono {i j : ℕ} (h : i ≤ j) : l i ≤ l j := pow_le_pow_right₀ hb₁.le h
  have hlstep (i) : l (i + 1) = b * l i := by
    change b ^ (i + 1) = b * b ^ i
    exact pow_succ' b i
  have hlo (i) (hi : i ≤ M) : c / (g⁻¹ + i) ≤ gm i := (ht T M hM i hi).1
  have hup (i) (hi : i ≤ M) : gm i ≤ Ct * g := by
    refine (ht T M hM i hi).2.1.trans ?_
    have hgi : 0 < g⁻¹ + (i : ℝ) := by positivity
    apply (div_le_iff₀ hgi).mpr
    rw [mul_add, mul_assoc Ct, mul_inv_cancel₀ hg₀.ne', mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have hgm (i) (hi : i ≤ M) : 0 < gm i := (div_pos hc (by positivity)).trans_le (hlo i hi)
  have hcap (i) (hi : i ≤ M) : max C 1 * gm i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hup i hi) (by positivity)).trans (by simpa only [mul_assoc] using hgC)
  have hzero : g ≤ D * gm 0 := by
    have hh := hlo 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, add_zero, div_inv_eq_mul] at hh
    calc
      g = c⁻¹ * (c * g) := by field_simp
      _ ≤ D * gm 0 := mul_le_mul hDg hh (by positivity) hD.le
  have hratio (i) (hi : i < M) : gm i ≤ q * gm (i + 1) := by
    have hh := (abs_le.mp ((ht T M hM i hi.le).2.2.2.2 hi)).1
    have hi0 := hgm i hi.le
    have hnext : (1 - Ct * gm i) * gm i ≤ gm (i + 1) :=
      (le_div_iff₀ hi0).mp (by linarith only [hh])
    have hqg := mul_le_mul_of_nonneg_left (hup i hi.le)
      (show 0 ≤ q * Ct by positivity)
    have hqg' : 1 ≤ q * (1 - Ct * gm i) := by nlinarith only [hqg, hgr]
    calc
      gm i = 1 * gm i := (one_mul _).symm
      _ ≤ q * (1 - Ct * gm i) * gm i := mul_le_mul_of_nonneg_right hqg' hi0.le
      _ ≤ q * gm (i + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnext (by positivity)
  have wavelength (i) (hi : i ≤ m) : omegaSymbol (torusMomentum p) ≤ (l i ^ 2)⁻¹ :=
    hp.trans (inv_anti₀ (pow_pos (hl i) 2) (pow_le_pow_left₀ (hl i).le (hlmono hi) 2))
  have cmp := he T M hM p A Z G hresponse
  have src (i) (hi : i ≤ M) := hr T M hM p i hi
  have sizes (d : ℝ) (hd : D ≤ d) (hdC : d ≤ C) (i : ℕ) (hi : i ≤ M) :
      0 < d * gm i ∧ d * gm i ≤ 1 :=
    ⟨mul_pos (hD.trans_le hd) (hgm i hi),
      (mul_le_mul_of_nonneg_right (hdC.trans (le_max_left _ _)) (hgm i hi).le).trans (hcap i hi)⟩
  have mkHyp (d : ℝ) (hd : D ≤ d) (hdC : d ≤ C) (i) (hi : i ≤ M)
      (hW : ∀ j < i, sqNorm μ (W (l j)) ≤ ENNReal.ofReal ((d * gm j * l j) ^ 2)) :
      ResponseHypothesis Ch p Z P.kap i (fun j => d * gm j) := by
    refine ⟨hi, fun j hj => sizes d hd hdC j (hj.trans hi), hzero.trans
      (mul_le_mul_of_nonneg_right hd (hgm 0 (Nat.zero_le _)).le), fun j hj => ⟨?_, hW j hj⟩⟩
    change d * gm j ≤ q * (d * gm (j + 1))
    rw [mul_left_comm q d]
    exact mul_le_mul_of_nonneg_left (hratio j (hj.trans_le hi)) (hD.le.trans hd)
  have induction_bound (i : ℕ) (hi : i ≤ m) :
      sqNorm μ (W (l i)) ≤ ENNReal.ofReal ((D * gm i * l i) ^ 2) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hiM := hi.trans hm
      by_cases hbase : i < 2 * k
      · have ht' : g ≤ ((1 + 2 * (k : ℝ)) / c) * gm i := by
          have hh := (div_le_iff₀ (show 0 < g⁻¹ + (i : ℝ) by positivity)).mp (hlo i hiM)
          have hi' : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hbase.le
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ hc).mpr
          have hgi : g * (i : ℝ) ≤ 2 * (k : ℝ) :=
            (mul_le_of_le_one_left (by positivity) hg1).trans hi'
          have heq : g * (g⁻¹ + (i : ℝ)) = 1 + g * i := by
            rw [mul_add, mul_inv_cancel₀ hg₀.ne']
          calc
            g * c ≤ g * (gm i * (g⁻¹ + (i : ℝ))) := mul_le_mul_of_nonneg_left hh hg₀.le
            _ = (1 + g * i) * gm i := by rw [← heq]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hgi 1) (hgm i hiM).le
        have hgi := hgm i hiM
        have hli : l i ≤ b ^ (2 * k) := hlmono hbase.le
        refine (cmp (l i) (l i) (hl i) le_rfl).1.trans (sqBound_mono (mul_nonneg (mul_nonneg hCe.le hg₀.le) (sq_nonneg _)) ?_)
        calc
          Ce * g * l i ^ 2 = Ce * g * l i * l i := by ring
          _ ≤ (Ce * ((1 + 2 * (k : ℝ)) / c) * b ^ (2 * k)) * gm i * l i := by
            rw [mul_right_comm (Ce * _) (b ^ (2 * k)) (gm i)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht' hCe.le) hli (hl i).le (by positivity)) (hl i).le
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDbase hgi.le) (hl i).le
      · have hi2 : 2 * k ≤ i := by omega
        have hki : k ≤ i := by omega
        let j := i - k
        have hji : j ≤ i := Nat.sub_le _ _
        have hjM := hji.trans hiM
        have hσ : l j ^ 2 / l i ^ 2 = (b ^ k)⁻¹ ^ 2 := by
          have heq : l i = l j * b ^ k := by
            change b ^ i = b ^ j * b ^ k
            rw [← pow_add, Nat.sub_add_cancel hki]
          rw [heq]
          field_simp [(hl j).ne', hb₀.ne']
        have hσpos : 0 < l j ^ 2 / l i ^ 2 := div_pos (pow_pos (hl j) 2) (pow_pos (hl i) 2)
        obtain ⟨f, Gf, hform⟩ := (src j hjM).2.2.2.2 _ hσpos
        let μj := T.law M j
        have hff : MemLp f 2 μj := hform.2.2.1.1
        have hsrc := hf T M hM i hiM j hji p (wavelength i hi) hjM (hgm j hjM)
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_max_right C 1)
            (hgm j hjM).le).trans (hcap j hjM))
          (ht T M hM j hjM).2.2.2.1 hform.1
        have hgj : gm j ≤ (2 * Ct / c) * gm i := by
          have hdenj : 0 < g⁻¹ + (j : ℝ) := by positivity
          have hdeni : 0 < g⁻¹ + (i : ℝ) := by positivity
          have hdiff : (i : ℝ) = (j : ℝ) + k := by exact_mod_cast (Nat.sub_add_cancel hki).symm
          have hkg : (k : ℝ) ≤ g⁻¹ := by simpa only [mul_one] using (le_inv_mul_iff₀' hg₀).mpr hgk
          have hden : g⁻¹ + (i : ℝ) ≤ 2 * (g⁻¹ + (j : ℝ)) := by
            linarith only [hdiff, hkg, Nat.cast_nonneg (α := ℝ) j]
          calc
            gm j ≤ Ct / (g⁻¹ + (j : ℝ)) := (ht T M hM j hjM).2.1
            _ ≤ (2 * Ct / c) * (c / (g⁻¹ + (i : ℝ))) := by
              rw [div_mul_div_comm, mul_comm c (g⁻¹ + (i : ℝ)), mul_div_mul_right _ _ hc.ne']
              exact (div_le_div_iff₀ hdenj hdeni).mpr (by
                have hh := mul_le_mul_of_nonneg_left hden hCt.le
                linarith only [hh])
            _ ≤ _ := mul_le_mul_of_nonneg_left (hlo i hiM) (by positivity)
        let v : TorusField (P.levSide M j) → ℂ := (((b ^ k)⁻¹ : ℝ) : ℂ) • f
        have hv : MemLp v 2 μj := hff.const_smul _
        have hvs : lpNorm v 2 μj ≤ b ^ k * F * gm i := by
          have hh := (form_norm hσpos hform).trans (hsrc.trans (mul_le_mul_of_nonneg_left hgj hCf.le))
          change (l j ^ 2 / l i ^ 2) * lpNorm f 2 μj ≤ Cf * ((2 * Ct / c) * gm i) at hh
          rw [hσ] at hh
          have hB : 0 < b ^ k := by positivity
          change lpNorm ((((b ^ k)⁻¹ : ℝ) : ℂ) • f) 2 μj ≤ _
          have hsm := lpNorm_const_smul (p := (2 : ℝ≥0∞)) (((b ^ k)⁻¹ : ℝ) : ℂ) f μj
          rw [hsm, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hB.le)]
          calc
            _ = b ^ k * ((b ^ k)⁻¹ ^ 2 * lpNorm f 2 μj) := by field_simp [hB.ne']
            _ ≤ b ^ k * (Cf * ((2 * Ct / c) * gm i)) := mul_le_mul_of_nonneg_left hh hB.le
            _ = _ := by dsimp [F]; ring
        have hvt : sqNorm μj v ≤ ENNReal.ofReal ((D * gm i / 4) ^ 2) := by
          rw [sqNorm_eq hv]
          exact sqBound_mono lpNorm_nonneg (hvs.trans (by
            have hh := mul_le_mul_of_nonneg_right hDstep (hgm i hiM).le
            linarith only [hh]))
        have hhyp := mkHyp D le_rfl hCD i hiM (fun t ht' => ih t ht' (ht'.le.trans hi))
        have hband : l i ∈ Set.Icc (l i) (l (i + 1)) := ⟨le_rfl, hlmono (Nat.le_succ _)⟩
        have hst := hs T M hM p A Z G hresponse i hiM _ hhyp hi2 (l i) hband f Gf hform
        obtain ⟨hK, hprob, hbind⟩ := spinsLawGiven_marginal h7 P.b P.Q M (T.lam M) g hg₀ j hjM
        have hmarg := joint_sq_bound hK hprob (u := fun x => W (l i) x / l i) hv.aestronglyMeasurable
        have hv_eq (x) : v x = (Real.sqrt (l j ^ 2 / l i ^ 2) : ℂ) * f x := by
          rw [hσ, Real.sqrt_sq (by positivity)]
          rfl
        have herr : (∫⁻ y, ∫⁻ x, ‖W (l i) x / (l i : ℂ) - v y‖ₑ ^ 2
            ∂Ch.spinsLawGiven j hjM y ∂μj) ≤ ENNReal.ofReal ((D * gm i / 4) ^ 2) := by
          simp_rw [hv_eq]
          refine hst.trans (sqBound_mono (mul_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg hb₀.le _))
            (mul_nonneg hD.le (hgm i hiM).le)) ?_)
          have h := mul_le_mul_of_nonneg_right hdecay (mul_nonneg hD.le (hgm i hiM).le)
          linarith only [h]
        have hn : sqNorm μ (fun x => W (l i) x / (l i : ℂ)) ≤ ENNReal.ofReal ((D * gm i) ^ 2) := by
          refine (hbind ▸ hmarg).trans ((add_le_add (mul_le_mul_right herr 2) (mul_le_mul_right hvt 2)).trans ?_)
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (D * gm i)])
        have heq : W (l i) = ((l i : ℝ) : ℂ) • (fun x => W (l i) x / (l i : ℂ)) := by
          funext x
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp [show (l i : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (hl i).ne']
        rw [heq, scale_sqNorm]
        refine (mul_le_mul_right hn _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
  refine ⟨mkHyp C hCD le_rfl m hm (fun i hi => (induction_bound i hi.le).trans
    (sqBound_mono (mul_nonneg (mul_nonneg hD.le (hgm i (hi.le.trans hm)).le) (hl i).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (hgm i (hi.le.trans hm)).le)
        (hl i).le))), ?_, ?_⟩
  · intro R hR
    have hR₀ : 0 < R := (hl m).trans_le hR.1
    have hRb : R / l m ≤ b := (div_le_iff₀ (hl m)).mpr (by rw [← hlstep]; exact hR.2)
    have hLm := induction_bound m le_rfl
    refine ⟨?_, ?_⟩
    · refine (cmp R (l m) (hl m) hR.1).2.1.trans
        ((mul_le_mul_right hLm _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hgm₀ := (hgm m hm).le
      have hW₀ := mul_nonneg (mul_nonneg hD.le hgm₀) (hl m).le
      have hq₀ := div_nonneg hR₀.le (hl m).le
      have hB : (R / l m) ^ 2 * (D * gm m * l m) ≤ C * gm m * R := by
        calc
          _ ≤ b ^ 2 * (D * gm m * l m) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀ hRb 2) hW₀
          _ = (b ^ 2 * D) * gm m * l m := by ring
          _ ≤ C * gm m * l m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCW hgm₀) (hl m).le
          _ ≤ C * gm m * R := mul_le_mul_of_nonneg_left hR.1 (mul_nonneg hC.le hgm₀)
      rw [show (R / l m) ^ 4 = ((R / l m) ^ 2) ^ 2 by ring]
      simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hW₀) hB 2
    · have hinc (i) (hi : i ≤ m) (r : ℝ) (hir : l i ≤ r) (hri : r ≤ l (i + 1)) :
          α r - α (l i) ≤ b ^ 2 * D ^ 2 * gm i ^ 2 := by
        have hh := (cmp r (l i) (hl i) hir).2.2.2.2.1
        have hrr : r / l i ≤ b := (div_le_iff₀ (hl i)).mpr (by rw [← hlstep]; exact hri)
        have hrat : 0 ≤ r / l i := div_nonneg ((hl i).le.trans hir) (hl i).le
        have hh' : (sqNorm μ (W (l i))).toReal ≤ (D * gm i * l i) ^ 2 := by
          simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (induction_bound i hi)
        calc
          _ ≤ ((r / l i) ^ 2 - 1) * (sqNorm μ (W (l i))).toReal / l i ^ 2 := hh
          _ ≤ b ^ 2 * (D * gm i * l i) ^ 2 / l i ^ 2 := by
            gcongr
            linarith only [pow_le_pow_left₀ hrat hrr 2]
          _ = _ := by field_simp [(hl i).ne']
      have htel (i) (hi : i ≤ m) :
          α (l i) - 1 ≤ Ce * g ^ 2 + b ^ 2 * D ^ 2 * ∑ j ∈ Finset.range i, gm j ^ 2 := by
        induction i with
        | zero =>
          have hL0 : l 0 = 1 := pow_zero _
          rw [hL0]
          simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, TunedSetup.ell, pow_zero,
            one_pow, mul_one] using (cmp 1 1 zero_lt_one le_rfl).2.2.2.2.2.2.2
        | succ i ih =>
          have hii : i ≤ m := (Nat.le_succ _).trans hi
          have h := hinc i hii (l (i + 1)) (hlmono (Nat.le_succ _)) le_rfl
          rw [Finset.sum_range_succ, mul_add]
          linarith only [h, ih hii]
      have hsum : (∑ j ∈ Finset.range (m + 1), gm j ^ 2) ≤ Ct ^ 2 * g := by
        have hsubset : Finset.range (m + 1) ⊆ Finset.Icc 0 M := by
          intro i hi
          exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm⟩
        calc
          _ ≤ ∑ j ∈ Finset.Icc 0 M, gm j ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => sq_nonneg (gm j))
          _ ≤ Ct * gm 0 := (ht T M hM 0 (Nat.zero_le _)).2.2.1
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_left (hup 0 (Nat.zero_le _)) hCt.le
            simpa only [pow_two, mul_assoc] using hh
      have hα := hinc m le_rfl R hR.1 hR.2
      have hsum' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ b ^ 2 * D ^ 2 by positivity)
      rw [Finset.sum_range_succ, mul_add] at hsum'
      have hg2 : g ^ 2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_left hg1 hg₀.le]
      have hhC := mul_le_mul_of_nonneg_right hCα hg₀.le
      change α R ≤ _
      nlinarith only [hα, htel m le_rfl, hsum', mul_le_mul_of_nonneg_left hg2 hCe.le, hhC]
  · intro hp0 n hmn hn x
    have hhyp := mkHyp D le_rfl hCD m hm (fun i hi => induction_bound i hi.le)
    refine ((ha T M hM p A Z G hresponse m _ hhyp m le_rfl n hmn hn).2 hp0 x).trans ?_
    have hrate : 0 ≤ (P.b : ℝ) ^ (-(4 * P.kap * ((n : ℝ) - m))) := Real.rpow_nonneg hb₀.le _
    have hgM := (hgm m hm).le
    apply sqBound_mono
    · exact div_nonneg (mul_nonneg (mul_nonneg hCa.le (mul_nonneg hD.le hgM)) hrate) (sq_nonneg _)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hrate
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCA hgM

end Phi44.Proofs
