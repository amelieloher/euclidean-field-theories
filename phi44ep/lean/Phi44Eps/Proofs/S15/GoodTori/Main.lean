module

public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S15.GoodTori.Expand
import Phi44Eps.Proofs.S15.GoodTori.Source
import Phi44Eps.Proofs.S15.GoodTori.Tail
import Phi44Eps.Proofs.S15.GoodTori.Uncut
import Phi44Eps.Proofs.S15.GoodTori.ZeroSource
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeLaws.Coupling
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S9.Covariance.Main
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.Derivatives.Source
import Phi44Eps.Proofs.S9.ZeroSource.Limit
import Phi44Eps.Proofs.S9.ZeroSource.Proof

/-!
# Good tori exist (Theorem 15.3)

Paper `paper/phi44eps.tex`, lines 5512–5601. The critical field is weak at every length `r ≥ R_*` (Proposition 8.3(i)), so Propositions 9.1, 9.3 and 9.6 hold for it. With `c₀` the rate of Proposition 9.1 and
`c₁ = min(1, c₀/2)`, the torus has the tails of the critical field at the rate `c₁` (`Tail.lean`), the constant of part (i) is `c₁/8` (`ZeroSource.lean`), and part (ii) is proved with the exponential weight of
the rate `c₁/24`, for all powers `k` at once (`Source.lean`, `Expand.lean`). Part (iii) is in `Uncut.lean`. On `[R_*,R]` the coupling `g_r` has a lower bound `γ > 0`, and the accuracy of the comparison with the
critical field is `γ²/2`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace GoodTori

variable {ε r : ℝ} {g : ℝ≥0∞}

private theorem exp_mono {c c' s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hcc : c ≤ c') : Real.exp (c * s / r) ≤ Real.exp (c' * s / r) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hs) hr.le)

/-- A smaller rate of the exponential weight. -/
private theorem weight_mono {X : Type*} {s f : X → ℝ} {c c' B B' : ℝ} (hr : 0 < r) (hs : ∀ x, 0 ≤ s x) (hf : ∀ x, 0 ≤ f x) (hcc : c ≤ c') (hB : B ≤ B')
    (H : (Summable fun x => Real.exp (c' * s x / r) * f x) ∧ ∑' x, Real.exp (c' * s x / r) * f x ≤ B) :
    (Summable fun x => Real.exp (c * s x / r) * f x) ∧ ∑' x, Real.exp (c * s x / r) * f x ≤ B' := by
  have h1 (x : X) : Real.exp (c * s x / r) * f x ≤ Real.exp (c' * s x / r) * f x := mul_le_mul_of_nonneg_right (exp_mono hr (hs x) hcc) (hf x)
  have h2 : Summable fun x => Real.exp (c * s x / r) * f x := .of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (hf x)) h1 H.1
  exact ⟨h2, (h2.tsum_le_tsum h1 H.1).trans (H.2.trans hB)⟩

/-- The first bound of Proposition 9.3 for the probe `r^{-(3+α)/2} 1_y`. -/
private theorem mean_le {C : ℝ} {μ : Measure Field} {h : Field} (hr : 0 < r)
    (H : ∀ (x : Space) (q : Field), IsUnitProbe ε r x q → |fieldPairing q (fieldMean μ)| ≤ C * sourceAmplitude ε r x h) (y : Site) :
    |fieldMean μ y| ≤ |C| * r ^ ((3 + alphaExp ε) / 2) * sourceAmplitude ε r (siteToSpace y) h := by
  classical
  have hp : 0 < r ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hr _
  have hp' : 0 ≤ r ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_nonneg hr.le _
  have h0 : 0 ≤ sourceAmplitude ε r (siteToSpace y) h := amplitudeFrom_nonneg hr fun _ => norm_nonneg _
  have h1 := H (siteToSpace y) (fun z => if z = y then r ^ (-((3 + alphaExp ε) / 2)) else 0) ⟨fun z => ?_, fun z hz => ?_⟩
  · rw [fieldPairing, tsum_eq_single y fun z hz => by simp [hz]] at h1
    simp only [ite_true] at h1
    rw [abs_mul, abs_of_nonneg hp', Real.rpow_neg hr.le, inv_mul_le_iff₀ hp] at h1
    calc _ ≤ _ := h1
      _ ≤ r ^ ((3 + alphaExp ε) / 2) * (|C| * sourceAmplitude ε r (siteToSpace y) h) := by gcongr; exact le_abs_self C
      _ = _ := by ring
  · beta_reduce
    split_ifs
    · exact (abs_of_nonneg hp').le
    · rwa [abs_zero]
  · refine ite_eq_right ?_
    rintro rfl
    rw [sub_self, norm_zero] at hz
    exact hz.not_gt hr

/-- Part (i) for the two-point function, as a sum over the torus with a smaller rate. -/
private theorem torus_sum_le {N : ℕ} [NeZero N] {lam c c' B : ℝ} (hr : 0 < r) (hcc : c ≤ c')
    (H : (Summable fun x : Site => Real.exp (c' * siteNorm x / r) * |twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x - twoPoint (criticalCutLaw ε g r 0) x|) ∧
      ∑' x : Site, Real.exp (c' * siteNorm x / r) * |twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x - twoPoint (criticalCutLaw ε g r 0) x| ≤ B) :
    ∑ y : TorusSite N, Real.exp (c * torusNorm y / r) * |twoPoint (torusCutLaw N ε g lam r 0) y - twoPoint (criticalCutLaw ε g r 0) (torusRep y)| ≤ B := by
  obtain ⟨h1, h2⟩ := weight_mono hr (fun x => FiniteSet.siteNorm_nonneg x) (fun x => abs_nonneg _) hcc le_rfl H
  refine le_trans (le_of_eq ?_) ((tsum_comp_le_tsum_of_inj h1 (fun x => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (FiniteSet.torusRep_injective (N := N))).trans h2)
  rw [tsum_fintype]
  refine sum_congr rfl fun y _ => ?_
  simp only [Function.comp_apply]
  rw [GoodBounds.twoPoint_rep, torusTop_eq hr, torusNorm]

end GoodTori

open GoodTori

/-- **Theorem 15.3, Good tori exist** (`t.vol.good`, line 5512). -/
theorem goodToriExist : Phi44Eps.GoodToriExist.Stmt := by
  obtain ⟨CI, hCI, hI⟩ := exists_infrared
  filter_upwards [decayAtZeroSource, covarianceAtSource, derivativesAtSource, criticalMassFlowCritical] with Cw ⟨c₀, hc₀, C₀, _, hD⟩ ⟨Ck, hK⟩ ⟨Cm, _, _, _, hM⟩ ⟨C₁, hC⟩
  obtain ⟨c₁, hc₁, hc₁1, hc₁0⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 2 * c₁ ≤ c₀ :=
    ⟨min 1 (c₀ / 2), lt_min one_pos (half_pos hc₀), min_le_left _ _, by linarith [min_le_right 1 (c₀ / 2)]⟩
  have hc : 0 < c₁ / 24 := by positivity
  choose P hP hPk using Derivatives.exists_pow_mul_exp_le hc
  have hKk (k : ℕ) : 0 < P k * (2 * |C₀|) + P k * ((1 + (c₁ / 24)⁻¹) ^ 2 * (1 + 2 * |C₀|)) + (P k + |Ck k| + P k * (1 + (c₁ / 24)⁻¹) ^ 2) + 1 := by
    have := hP k
    positivity
  refine ⟨⟨c₁ / 8, CI, _, by positivity, hCI, hKk⟩, ?_⟩
  refine ((((hD.and hK).and hM).and hC).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_
  rintro S - ⟨⟨⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ε₃, hε₃, h3⟩, ε₄, hε₄, h4⟩, -, ⟨-, hgw⟩, hS⟩
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (1 / 10), by positivity, fun ε h0 hε g hg R hR => ?_⟩
  have hε10 : ε < 1 / 10 := hε.trans_le (min_le_right _ _)
  have hεl : ε < min (min ε₁ ε₂) (min ε₃ ε₄) := hε.trans_le (min_le_left _ _)
  have hεa := hεl.trans_le (min_le_left _ _)
  have hεb := hεl.trans_le (min_le_right _ _)
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, by linarith⟩
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  obtain ⟨-, hgb, hweak, -, -⟩ := h4 ε h0.le (hεb.trans_le (min_le_right _ _)) g hg
  have hflow : IsFlowParam ε g (criticalMass ε g) := ⟨h0.le, hε10.le, hgb⟩
  have hS0 : 0 < S.Rstar := one_pos.trans_le hS
  have hr0 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : 0 < r := hS0.trans_le hr.1
  have hr1 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : 1 ≤ r := hS.trans hr.1
  -- the facts on the critical field
  have d1 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) := h1 ε h0.le (hεa.trans_le (min_le_left _ _)) g _ hgb r hr.1 fun t ht => hweak t ht.1
  have d2 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) := h2 ε h0.le (hεa.trans_le (min_le_right _ _)) g _ hgb r hr.1 fun t ht => hweak t ht.1
  have d3 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) := h3 ε h0.le (hεb.trans_le (min_le_left _ _)) g _ hgb r hr.1 fun t ht => hweak t ht.1
  obtain ⟨γ, hγ, hγr⟩ := exists_coupling_ge (g := g) h0.le hε10.le hg hS0 (b := R)
  have hgr1 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : runningCoupling ε g (criticalMass ε g) r ≤ 1 := (hweak r hr.1).coupling.trans hgw
  have hG0 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) (x : Site) : 0 ≤ twoPoint (criticalCutLaw ε g r 0) x := FlowRunning.twoPoint_nonneg hflow (hr0 r hr) x
  have hV0 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) (x : Fin 4 → Site) : 0 ≤ signedCumulant (criticalCutLaw ε g r 0) x :=
    FlowRunning.cumulant_nonneg hflow (hr0 r hr) (Fin 4) (by rw [Fintype.card_fin]; exact even_two_mul 2) (by rw [Fintype.card_fin]; exact four_pos) x
  have hp1 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : 1 ≤ r ^ alphaExp ε := Real.one_le_rpow (hr1 r hr) hα
  have hpR (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : r ^ alphaExp ε ≤ R ^ alphaExp ε := Real.rpow_le_rpow (hr0 r hr).le hr.2 hα
  have hrow (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) {c : ℝ} (h : c ≤ 2 * c₁) := weight_mono (hr0 r hr) (fun x => FiniteSet.siteNorm_nonneg x) (hG0 r hr) (h.trans hc₁0)
    (mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.rpow_nonneg (hr0 r hr).le (alphaExp ε))) (d1 r hr).1
  have hquart (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) {c : ℝ} (h : c ≤ 2 * c₁) := weight_mono (s := fun x : PinnedFamily Site 4 => siteDiam x.1) (hr0 r hr)
    (fun x => ZeroSource.siteDiam_nonneg x.1) (fun x => hV0 r hr x.1) (h.trans hc₁0) le_rfl (d1 r hr).2.1
  set M : ℝ := 2 * |C₀| * R ^ alphaExp ε with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg (hS0.trans_le hR).le _)
  have hrowM (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : |C₀| * r ^ alphaExp ε ≤ M := by
    have := mul_le_mul_of_nonneg_left (hpR r hr) (abs_nonneg C₀)
    have := (mul_nonneg (abs_nonneg C₀) (zero_le_one.trans (hp1 r hr)))
    rw [hMdef]
    linarith
  -- tori close to criticality
  have e1 := exists_tail hε5 hg hS hc₁ hc₁1 (abs_nonneg C₀) fun r hr => hrow r hr le_rfl
  have e1M : CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc S.Rstar R, ∑ x : TorusSite n, Real.exp (c₁ * torusNorm x / r) * twoPoint (torusCutLaw n ε g lam r 0) x ≤ M :=
    Eventually.mono e1 fun q hq r hr => (hq r hr).trans (mul_le_mul_of_nonneg_left (hpR r hr) (by positivity))
  have hκ : 0 < γ ^ 2 / 2 := by positivity
  have e2 := exists_covariance hε5 hg hS0 hc₁ hM0 hκ e1M hG0 fun r hr => ⟨(hrow r hr (by linarith)).1, (hrow r hr (by linarith)).2.trans (hrowM r hr)⟩
  have e3 := exists_fourthCumulant (M' := |C₀| * R ^ (3 + 2 * alphaExp ε)) hε5 hg hS0 hc₁ hM0 hκ e1M hV0 fun r hr =>
    ⟨(hquart r hr (by linarith)).1, (hquart r hr (by linarith)).2.trans (by
      have h5 := (hγ.trans_le (hγr r hr)).le
      have h6 : r ^ (3 + 2 * alphaExp ε) ≤ R ^ (3 + 2 * alphaExp ε) := Real.rpow_le_rpow (hr0 r hr).le hr.2 (by linarith)
      have h7 : 0 ≤ r ^ (3 + 2 * alphaExp ε) := Real.rpow_nonneg (hr0 r hr).le _
      refine mul_le_mul ?_ h6 h7 (abs_nonneg _)
      calc _ ≤ |C₀| * runningCoupling ε g (criticalMass ε g) r := mul_le_mul_of_nonneg_right (le_abs_self _) h5
        _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (hgr1 r hr))⟩
  have e0 := ((LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).mono_right nhdsWithin_le_nhds).eventually (Threshold.eventually_isFerroParam hgb)
  have hle : 2 * (c₁ / 24) ≤ c₁ := by linarith
  have e4 := exists_source_covariance (c := c₁ / 24) (M := M) (A := γ⁻¹) (C := |Cm|) hε5 hg hS hc (inv_pos.2 hγ).le (abs_nonneg _) hκ
    (by
      filter_upwards [e1M, e0] with q hq hq0 r hr
      refine le_trans (sum_le_sum fun x _ => ?_) (hq r hr)
      exact mul_le_mul_of_nonneg_right (exp_mono (hr0 r hr) (FiniteSet.torusNorm_nonneg x) hle) (torus_nonneg hε5 hq0 (hr0 r hr) x))
    hG0 (fun r hr => ⟨(hrow r hr (by linarith)).1, (hrow r hr (by linarith)).2.trans (hrowM r hr)⟩)
    fun r hr h hh y => mean_le (hr0 r hr) (d3 r hr h hh).2.1 y
  have e5 := (LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).eventually eventually_mem_nhdsWithin
  have e6 := (LocalLimits.tendsto_criticalLimit_snd (ε := ε) (g := g)).eventually (eventually_ge_atTop ⌈R⌉₊)
  filter_upwards [e0, e1, e2, e3, e4, e5, e6, hI ε hε5 g hg] with q q0 q1 q2 q3 q4 q5 q6 q7
  have hsq (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : γ ^ 2 ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 := pow_le_pow_left₀ hγ.le (hγr r hr) 2
  -- the accuracy `γ²/2` in terms of `g_r`
  have hacc (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : γ ^ 2 / 2 ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 / 2 * r ^ alphaExp ε :=
    (div_le_div_of_nonneg_right (hsq r hr) zero_le_two).trans (le_mul_of_one_le_right (by positivity) (hp1 r hr))
  have hacc4 (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : γ ^ 2 / 2 ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ (3 + 2 * alphaExp ε) := by
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow (hr1 r hr) (by linarith)))
    linarith [hsq r hr, sq_nonneg γ]
  have hrate : 3 * (c₁ / 24) = c₁ / 8 := by ring
  have hclose (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) : CloseTorus q.2 ε g q.1 r (c₁ / 24) γ (2 * |C₀|) :=
    { eps := hε5
      param := q0
      critical := hgb
      one_le := hr1 r hr
      c_pos := hc
      C_nonneg := by positivity
      γ_pos := hγ
      γ_le := hγr r hr
      coupling_le := hgr1 r hr
      tail := le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (exp_mono (hr0 r hr) (FiniteSet.torusNorm_nonneg x) (by linarith)) (torus_nonneg hε5 q0 (hr0 r hr) x)) (q1 r hr)
      nonneg := fun x => hV0 r hr x.1
      cumulant := by
        rw [hrate]
        exact ⟨(q3 r hr).1, (q3 r hr).2.trans (hacc4 r hr)⟩
      cumulant_critical := by
        refine ⟨(hquart r hr (by linarith)).1, (hquart r hr (by linarith)).2.trans ?_⟩
        have h5 := (hγ.trans_le (hγr r hr)).le
        have h6 : 0 ≤ r ^ (3 + 2 * alphaExp ε) := Real.rpow_nonneg (hr0 r hr).le _
        gcongr
        linarith [le_abs_self C₀, abs_nonneg C₀]
      source := fun h hh => (q4 r hr h hh).trans (hacc r hr) }
  have hsource (r : ℝ) (hr : r ∈ Set.Icc S.Rstar R) (k : ℕ) := (hclose r hr).source_bounds (torus_sum_le (hr0 r hr) (by linarith) ⟨(q2 r hr).1, (q2 r hr).2.trans (hacc r hr)⟩)
    (hP k) (hPk k) (abs_nonneg (Ck k)) fun h hh => by
      obtain ⟨-, s1, s2⟩ := (((d2 r hr h hh).2 0).2 k)
      refine ⟨s1, s2.trans ?_⟩
      have h6 : 0 ≤ r ^ alphaExp ε := Real.rpow_nonneg (hr0 r hr).le _
      gcongr
      exact le_abs_self _
  exact {
    ferroParam := q0
    criticalMass_lt := q5
    Rstar_le := hR
    le_side := (Nat.le_ceil R).trans (by exact_mod_cast q6)
    covariance := fun r hr => by
      refine weight_mono (hr0 r hr) (fun x => FiniteSet.siteNorm_nonneg x) (fun x => abs_nonneg _) (by linarith : c₁ / 8 ≤ c₁ / 2) ?_ (q2 r hr)
      exact (hacc r hr).trans (mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) (zero_le_one.trans (hp1 r hr)))
    fourthCumulant := fun r hr => ⟨(q3 r hr).1, (q3 r hr).2.trans (hacc4 r hr)⟩
    source_first := fun r hr h x k => by
      refine (hsource r hr k h x).1.trans ?_
      have h5 := (hγ.trans_le (hγr r hr)).le
      have h6 : 0 ≤ r ^ alphaExp ε := Real.rpow_nonneg (hr0 r hr).le _
      have h7 : 0 ≤ torusSourceAmplitude q.2 ε r x h := amplitudeFrom_nonneg (hr0 r hr) fun _ => norm_nonneg _
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    source_second := fun r hr h x k => by
      refine (hsource r hr k h x).2.trans ?_
      have h6 : 0 ≤ r ^ alphaExp ε := Real.rpow_nonneg (hr0 r hr).le _
      have h7 : 0 ≤ torusSourceAmplitude q.2 ε r x h := amplitudeFrom_nonneg (hr0 r hr) fun _ => norm_nonneg _
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    infrared := q7 }

end Phi44Eps.Proofs
