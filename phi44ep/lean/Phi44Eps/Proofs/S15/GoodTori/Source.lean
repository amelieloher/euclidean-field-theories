module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S15.CriticalLimit
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S15.GoodTori.Limits
import Phi44Eps.Proofs.S15.GoodTori.ZeroSource
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# The covariance in a source of bounded amplitude, on tori close to criticality

Paper `paper/phi44eps.tex`, lines 5580–5601 (Step 5 of the proof of Theorem 15.3). A source `h` on the torus is regarded as a source on `ℤ³` that vanishes outside the cube; its amplitude is not larger.

* `exists_source_covariance`: for the sources with an amplitude of at most `A`, the covariances `G_r(h)(0,y)` of the torus and of the critical field differ by at most `κ`, in the sum over `y` with the weight
  `e^{c|y|/r}`. The accuracy `κ` is arbitrary, and no polynomial weight occurs, so tori close to criticality serve all powers `k` of Definition 15.2(ii).
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GoodTori

variable {ε : ℝ} {g : ℝ≥0∞}

/-! ### A source on the torus as a source on `ℤ³` -/

section Torus

variable {N : ℕ} [NeZero N] {lam r : ℝ}

theorem torusSource_le (hr : 0 < r) (h : TorusField N) (z : TorusSite N) :
    |h z| ≤ torusSourceAmplitude N ε r 0 h * r ^ (-((3 + alphaExp ε) / 2)) * (1 + torusNorm z / r) := by
  have h1 := abs_le_amplitudeFrom (ε := ε) (ρ := fun z : TorusSite N => torusNorm (z - 0)) (h := h) hr (fun _ => norm_nonneg _) (Set.finite_range _).bddAbove z
  rwa [sub_zero] at h1

omit [NeZero N] in
theorem torusSourceAmplitude_nonneg (hr : 0 < r) (x : TorusSite N) (h : TorusField N) : 0 ≤ torusSourceAmplitude N ε r x h :=
  amplitudeFrom_nonneg hr fun _ => norm_nonneg _

omit [NeZero N] in
private theorem torusToField_cases (h : TorusField N) (z : Site) : (∃ v : TorusSite N, z = torusRep v ∧ torusToField N h z = h v) ∨ torusToField N h z = 0 := by
  by_cases hz : InTorusCube N z
  · exact Or.inl ⟨torusProj N z, hz.symm, by simp [torusToField, hz]⟩
  · exact Or.inr (by simp [torusToField, hz])

/-- The amplitude of a source does not increase when it is continued by zero. -/
theorem sourceAmplitude_torusToField_le (hr : 0 < r) (h : TorusField N) : sourceAmplitude ε r (siteToSpace 0) (torusToField N h) ≤ torusSourceAmplitude N ε r 0 h := by
  refine ciSup_le fun z => ?_
  rcases torusToField_cases h z with ⟨v, rfl, hv⟩ | hz
  · have h1 : ‖siteToSpace (torusRep v) - siteToSpace 0‖ = torusNorm (v - 0) := by rw [← siteNorm_sub, sub_zero, sub_zero, torusNorm]
    simp only [hv, h1]
    exact le_ciSup (f := fun v : TorusSite N => r ^ ((3 + alphaExp ε) / 2) * |h v| / (1 + torusNorm (v - 0) / r)) (Set.finite_range _).bddAbove v
  · simp only [hz, abs_zero, mul_zero, zero_div]
    exact torusSourceAmplitude_nonneg hr 0 h

/-- A source on the torus of bounded amplitude grows at most linearly, with a uniform constant. -/
theorem hasGrowth_torusToField (hε : 0 ≤ ε) (hr : 1 ≤ r) {A : ℝ} {h : TorusField N} (hA : torusSourceAmplitude N ε r 0 h ≤ A) : HasGrowth A 1 (torusToField N h) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h0 := torusSourceAmplitude_nonneg (ε := ε) hr0 0 h
  intro z
  rw [pow_one]
  rcases torusToField_cases h z with ⟨v, rfl, hv⟩ | hz
  · rw [hv]
    have h1 : r ^ (-((3 + alphaExp ε) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by unfold alphaExp; linarith)
    have h2 : 0 ≤ torusNorm v := FiniteSet.torusNorm_nonneg v
    have h3 : torusNorm v / r ≤ torusNorm v := div_le_self h2 hr
    calc |h v| ≤ _ := torusSource_le (ε := ε) hr0 h v
      _ ≤ A * 1 * (1 + torusNorm v) := by
        have h4 : 0 ≤ A := h0.trans hA
        gcongr
      _ = _ := by rw [mul_one, torusNorm]
  · rw [hz, abs_zero]
    exact mul_nonneg (h0.trans hA) (add_nonneg zero_le_one (FiniteSet.siteNorm_nonneg z))

/-- The covariance on the torus, as a covariance of the law of fields on `ℤ³`. -/
theorem fieldCov_rep (hr : 0 < r) (h : TorusField N) (x y : TorusSite N) :
    fieldCov (torusFieldLaw N ε g lam (ENNReal.ofReal r) (torusToField N h)) (torusRep x) (torusRep y) = fieldCov (torusCutLaw N ε g lam r h) x y := by
  have e : restrictToTorus N (torusToField N h) = h := funext fun v => torusToField_torusRep h v
  rw [torusFieldLaw, e, torusTop_eq hr, fieldCov, covariance_map (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
    (measurable_torusToField N).aemeasurable]
  simp only [fieldCov, Function.comp_def, torusToField_torusRep]

/-- `0 ≤ G_r(h)(0,y) ≤ G_r(y)` on the torus. -/
theorem torus_dominated (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (h : TorusField N) (y : TorusSite N) :
    0 ≤ fieldCov (torusCutLaw N ε g lam r h) 0 y ∧ fieldCov (torusCutLaw N ε g lam r h) 0 y ≤ twoPoint (torusCutLaw N ε g lam r 0) y := by
  have H := (arbitraryFieldCovariance (TorusSite N) g (-lam) _ h hgb (((interactionIncreases ε hε lam).2.2 N).1 _ (ENNReal.ofReal_pos.2 hr))).2.2 0 y
  rw [← torusTop_eq hr, ← torusTop_eq hr]
  exact H

end Torus

/-! ### The means of the critical field -/

/-- A bound of the means by the amplitude gives a uniform bound for the sources with a given growth. -/
private theorem exists_mean_bound {a b A C : ℝ} (hε : 0 ≤ ε) (ha : 1 ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ C) (s : Finset Site)
    (hm : ∀ r ∈ Set.Icc a b, ∀ h, IsSource h → ∀ y : Site, |fieldMean (criticalCutLaw ε g r h) y| ≤ C * r ^ ((3 + alphaExp ε) / 2) * sourceAmplitude ε r (siteToSpace y) h) :
    ∃ M : ℝ, ∀ r ∈ Set.Icc a b, ∀ h, HasGrowth A 1 h → ∀ y ∈ s, |fieldMean (criticalCutLaw ε g r h) y| ≤ M := by
  refine ⟨∑ y ∈ s, C * b ^ ((3 + alphaExp ε) / 2) * (b ^ ((3 + alphaExp ε) / 2) * (A * (1 + siteNorm y + b))), fun r hr h hh y hy => ?_⟩
  have hr1 : 1 ≤ r := ha.trans hr.1
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hb : 0 < b := hr0.trans_le hr.2
  have hrb : r ^ ((3 + alphaExp ε) / 2) ≤ b ^ ((3 + alphaExp ε) / 2) := Real.rpow_le_rpow hr0.le hr.2 (by unfold alphaExp; linarith)
  have hy0 (y : Site) : 0 ≤ siteNorm y := FiniteSet.siteNorm_nonneg y
  have hamp : sourceAmplitude ε r (siteToSpace y) h ≤ b ^ ((3 + alphaExp ε) / 2) * (A * (1 + siteNorm y + b)) := by
    refine ciSup_le fun z => ?_
    have h1 : 0 ≤ ‖siteToSpace z - siteToSpace y‖ / r := div_nonneg (norm_nonneg _) hr0.le
    rw [div_le_iff₀ (by linarith), mul_assoc, mul_assoc]
    refine mul_le_mul hrb ?_ (abs_nonneg _) (Real.rpow_nonneg hb.le _)
    have h2 := hh z
    rw [pow_one] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA)
    have h3 : siteNorm z ≤ ‖siteToSpace z - siteToSpace y‖ + siteNorm y := by
      have := norm_add_le (siteToSpace z - siteToSpace y) (siteToSpace y)
      rwa [sub_add_cancel] at this
    have h4 : ‖siteToSpace z - siteToSpace y‖ = r * (‖siteToSpace z - siteToSpace y‖ / r) := by rw [mul_div_cancel₀ _ hr0.ne']
    have h5 := mul_le_mul_of_nonneg_right hr.2 h1
    have h6 := mul_nonneg (add_nonneg zero_le_one (hy0 y)) h1
    nlinarith [hb.le]
  have h1 : |fieldMean (criticalCutLaw ε g r h) y| ≤ C * b ^ ((3 + alphaExp ε) / 2) * (b ^ ((3 + alphaExp ε) / 2) * (A * (1 + siteNorm y + b))) :=
    (hm r hr h ⟨A, hh⟩ y).trans (mul_le_mul (mul_le_mul_of_nonneg_left hrb hC) hamp (amplitudeFrom_nonneg hr0 fun _ => norm_nonneg _) (by positivity))
  exact h1.trans (single_le_sum (f := fun y => C * b ^ ((3 + alphaExp ε) / 2) * (b ^ ((3 + alphaExp ε) / 2) * (A * (1 + siteNorm y + b))))
    (fun y _ => by have := hy0 y; positivity) hy)

/-! ### Comparison of the covariances -/

private theorem mem_box_of_siteNorm_le {m : ℕ} {z : Site} (hz : siteNorm z ≤ m) : z ∈ box m := by
  refine Fintype.mem_piFinset.2 fun k => ?_
  rw [Finset.mem_Icc, ← abs_le]
  have h1 : |(z k : ℝ)| ≤ siteNorm z := by
    rw [siteNorm_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun k => (z k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))
  exact_mod_cast h1.trans hz

/-- **The covariances in a source**: the torus and the critical field, uniformly in the lengths `r ∈ [a,b]` and in the sources with an amplitude of at most `A`. -/
theorem exists_source_covariance (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {a b : ℝ} (ha : 1 ≤ a) {c M A C κ : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hT : CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b, ∑ x : TorusSite n, Real.exp (2 * c * torusNorm x / r) * twoPoint (torusCutLaw n ε g lam r 0) x ≤ M)
    (h0 : ∀ r ∈ Set.Icc a b, ∀ x, 0 ≤ twoPoint (criticalCutLaw ε g r 0) x)
    (hcr : ∀ r ∈ Set.Icc a b, (Summable fun x : Site => Real.exp (2 * c * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x) ∧
      ∑' x : Site, Real.exp (2 * c * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x ≤ M)
    (hm : ∀ r ∈ Set.Icc a b, ∀ h, IsSource h → ∀ y : Site, |fieldMean (criticalCutLaw ε g r h) y| ≤ C * r ^ ((3 + alphaExp ε) / 2) * sourceAmplitude ε r (siteToSpace y) h) :
    CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b, ∀ h : TorusField n, torusSourceAmplitude n ε r 0 h ≤ A →
      ∑ y : TorusSite n, Real.exp (c * torusNorm y / r) *
        |fieldCov (torusCutLaw n ε g lam r h) 0 y - fieldCov (criticalCutLaw ε g r (torusToField n h)) 0 (torusRep y)| ≤ κ := by
  classical
  obtain ⟨T, hT1⟩ : ∃ T : ℝ, Real.exp (-(c * T)) * (2 * M) ≤ κ / 2 := by
    have h : Tendsto (fun T : ℝ => Real.exp (-(c * T)) * (2 * M)) atTop (𝓝 (0 * (2 * M))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).mul_const _
    rw [zero_mul] at h
    exact (h.eventually_le_const (half_pos hκ)).exists
  obtain ⟨m, hmT⟩ := exists_nat_ge (b * |T|)
  have h0m : (0 : Site) ∈ box m := Fintype.mem_piFinset.2 fun k => by simp
  obtain ⟨B, hB⟩ := exists_mean_bound (g := g) (b := b) hε.1 ha hA hC (box m) hm
  have hcard : (0 : ℝ) < #(box m) := by exact_mod_cast card_pos.2 ⟨0, h0m⟩
  set η := κ / 2 / (Real.exp (c * T) * #(box m)) with hη
  have hη0 : 0 < η := by positivity
  have hηe : #(box m) * (Real.exp (c * T) * η) = κ / 2 := by
    rw [hη]
    field_simp
  have e2 := ((LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).mono_right nhdsWithin_le_nhds).eventually
    (Threshold.eventually_isFerroParam (Threshold.isFerroParam_criticalMass hε hg))
  filter_upwards [hT, e2, exists_source_limits hε hg (one_pos.trans_le ha) h0m hB hη0] with q h1 h2 h3 r hr h hh
  have hr1 : 1 ≤ r := ha.trans hr.1
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hgr := hasGrowth_torusToField hε.1 hr1 hh
  have hdom := (critical_source_facts hε hg hr0 hgr).2 0
  obtain ⟨s1, s2⟩ := hcr r hr
  have hterm (y : TorusSite q.2) : Real.exp (c * torusNorm y / r) * |fieldCov (torusCutLaw q.2 ε g q.1 r h) 0 y - fieldCov (criticalCutLaw ε g r (torusToField q.2 h)) 0 (torusRep y)| ≤
      (if torusRep y ∈ box m then Real.exp (c * T) * η else 0) +
        Real.exp (-(c * T)) * (Real.exp (2 * c * torusNorm y / r) * twoPoint (torusCutLaw q.2 ε g q.1 r 0) y +
          Real.exp (2 * c * siteNorm (torusRep y) / r) * twoPoint (criticalCutLaw ε g r 0) (torusRep y)) := by
    have i1 := torus_dominated (N := q.2) hε h2 hr0 h y
    have i2 := hdom (torusRep y)
    have i3 := h0 r hr (torusRep y)
    have i4 := torus_nonneg (N := q.2) hε h2 hr0 y
    rcases le_total (torusNorm y / r) T with hy | hy
    · have hbox : torusRep y ∈ box m := by
        refine mem_box_of_siteNorm_le (le_trans ?_ hmT)
        have j1 : torusNorm y ≤ T * r := (div_le_iff₀ hr0).1 hy
        have j2 : T * r ≤ |T| * b := mul_le_mul (le_abs_self T) hr.2 hr0.le (abs_nonneg T)
        rw [mul_comm]
        exact j1.trans j2
      have j3 := h3 r hr _ hgr _ hbox
      rw [← GoodBounds.rep_zero (N := q.2), fieldCov_rep hr0, GoodBounds.rep_zero] at j3
      rw [ite_eq_left hbox]
      refine le_trans (mul_le_mul (Real.exp_le_exp.2 ?_) j3 (abs_nonneg _) (Real.exp_nonneg _)) (le_add_of_nonneg_right (by positivity))
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hy hc.le
    · have j1 : |fieldCov (torusCutLaw q.2 ε g q.1 r h) 0 y - fieldCov (criticalCutLaw ε g r (torusToField q.2 h)) 0 (torusRep y)| ≤
          twoPoint (torusCutLaw q.2 ε g q.1 r 0) y + twoPoint (criticalCutLaw ε g r 0) (torusRep y) := by
        have j2 : fieldCov (criticalCutLaw ε g r (torusToField q.2 h)) 0 (torusRep y) ≤ twoPoint (criticalCutLaw ε g r 0) (torusRep y) := i2.2
        exact abs_sub_le_iff.2 ⟨by linarith [i1.2, i2.1], by linarith [i1.1]⟩
      have j3 : Real.exp (c * torusNorm y / r) ≤ Real.exp (-(c * T)) * Real.exp (2 * c * torusNorm y / r) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hy hc.le
        rw [mul_div_assoc, mul_div_assoc]
        linarith
      refine le_trans ?_ (le_add_of_nonneg_left (by split_ifs <;> positivity))
      refine (mul_le_mul j3 j1 (abs_nonneg _) (by positivity)).trans_eq ?_
      simp only [torusNorm]
      ring
  refine (sum_le_sum fun y _ => hterm y).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
  have k1 : ∑ y : TorusSite q.2, (if torusRep y ∈ box m then Real.exp (c * T) * η else 0) ≤ κ / 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← hηe]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_le_card_of_injOn torusRep (fun y hy => (mem_filter.1 hy).2) (FiniteSet.torusRep_injective.injOn)
  have k2 : ∑ y : TorusSite q.2, Real.exp (2 * c * siteNorm (torusRep y) / r) * twoPoint (criticalCutLaw ε g r 0) (torusRep y) ≤ M := by
    refine le_trans ?_ s2
    rw [← tsum_fintype (L := .unconditional _)]
    exact tsum_comp_le_tsum_of_inj s1 (fun x => mul_nonneg (Real.exp_nonneg _) (h0 r hr x)) FiniteSet.torusRep_injective
  have k3 := mul_le_mul_of_nonneg_left (add_le_add (h1 r hr) k2) (Real.exp_nonneg (-(c * T)))
  linarith

end Phi44Eps.Proofs.GoodTori
