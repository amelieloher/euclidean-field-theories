module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S15.LocalLimits.Uniform
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.SourceLimit.Main
import Phi44Eps.Proofs.S5.SourceLimit.Torus
import Phi44Eps.Proofs.S5.Threshold.Cutoff
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# Limits of tori close to criticality, uniformly on a compact interval of lengths

Paper `paper/phi44eps.tex`, lines 5463 and 5551–5592. The parameters are `ε`, `g` and the interval `I = [a,b] ⊂ (0,∞)`. Near a length `r₀ ∈ I` the law on the torus and that of the critical field at the length `r` are both
close to the law of the critical field at `r₀`; finitely many neighbourhoods cover `I`.

* `exists_limits`: `G_r` and `V₂` of the torus converge in `ℓ¹`.
* `exists_source_limits`: the covariances `G_r(h)(0,y)` converge, uniformly in all sources with `|h(z)| ≤ A (1 + |z|)`. So the restriction of the source to a ball (line 5586) is not needed.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GoodTori

open LocalLimits

variable {ε : ℝ} {g : ℝ≥0∞}

/-- What holds near every length of `I` for tori close to criticality holds close to criticality for all lengths of `I`. -/
private theorem of_near {a b : ℝ} {P : ℝ → ℝ × ℕ+ → Prop} (h : ∀ r ∈ Set.Icc a b, ∀ᶠ p : ℝ × ℝ × ℕ+ in 𝓝 r ×ˢ criticalLimit ε g, P p.1 p.2) :
    ∀ᶠ q in criticalLimit ε g, ∀ r ∈ Set.Icc a b, P r q := by
  obtain ⟨t, ht, u, hu, htu⟩ := mem_prod_iff.1 (isCompact_Icc.mem_nhdsSet_prod_of_forall h)
  filter_upwards [hu] with q hq r hr
  exact htu (Set.mk_mem_prod (subset_of_mem_nhdsSet ht hr) hq)

private theorem chi_lt_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {r : ℝ} (hr : 0 < r) : chiTop ε g (criticalMass ε g) (ENNReal.ofReal r) < ⊤ := by
  rw [chiTop_ofReal ε g _ hr]
  exact (susceptibilityThresholdCutoff ε hε g hg r hr).1

private theorem params_torus (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {r : ℝ} (hr : 0 < r) :
    ParamsConverge (𝓝 r ×ˢ criticalLimit ε g) (fun _ => ε) (fun _ => g) (fun p : ℝ × ℝ × ℕ+ => p.2.1) (fun p => ENNReal.ofReal p.1) ε g (criticalMass ε g) (ENNReal.ofReal r) :=
  paramsConverge_of_tendsto hε (Threshold.isFerroParam_criticalMass hε hg) (ENNReal.ofReal_pos.2 hr) ((tendsto_criticalLimit_fst.mono_right nhdsWithin_le_nhds).comp tendsto_snd)
    ((ENNReal.continuous_ofReal.tendsto r).comp tendsto_fst)

private theorem params_critical (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {r : ℝ} (hr : 0 < r) :
    ParamsConverge (𝓝 r ×ˢ criticalLimit ε g) (fun _ => ε) (fun _ => g) (fun _ : ℝ × ℝ × ℕ+ => criticalMass ε g) (fun p => ENNReal.ofReal p.1) ε g (criticalMass ε g) (ENNReal.ofReal r) :=
  paramsConverge_of_tendsto hε (Threshold.isFerroParam_criticalMass hε hg) (ENNReal.ofReal_pos.2 hr) tendsto_const_nhds ((ENNReal.continuous_ofReal.tendsto r).comp tendsto_fst)

private theorem tendsto_side {r : ℝ} : Tendsto (fun p : ℝ × ℝ × ℕ+ => (p.2.2 : ℕ)) (𝓝 r ×ˢ criticalLimit ε g) atTop := tendsto_criticalLimit_snd.comp tendsto_snd

private theorem ofReal_abs_sub_le (a b c : ℝ) : ENNReal.ofReal |a - b| ≤ ENNReal.ofReal |a - c| + ENNReal.ofReal |b - c| :=
  (ENNReal.ofReal_le_ofReal (abs_sub_comm b c ▸ abs_sub_le a c b)).trans ENNReal.ofReal_add_le

private theorem tsum_abs_sub_le {X : Type*} (u v w : X → ℝ) :
    ∑' x, ENNReal.ofReal |u x - v x| ≤ ∑' x, ENNReal.ofReal |u x - w x| + ∑' x, ENNReal.ofReal |v x - w x| := by
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => ofReal_abs_sub_le _ _ _

private theorem tsum_le_cumulantDistance (μ ν : Measure Field) {c : ℝ} (hc : 0 ≤ c) :
    ∑' x : PinnedFamily Site 4, ENNReal.ofReal |signedCumulant μ x.1 - signedCumulant ν x.1| ≤ cumulantDistance μ ν 2 c :=
  ENNReal.tsum_le_tsum fun _ => le_mul_of_one_le_right zero_le
    (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))))

/-- **The two-point function and the fourth cumulants converge in `ℓ¹`**, uniformly on a compact interval of lengths. -/
theorem exists_limits (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {a b : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b,
      ∑' x : Site, ENNReal.ofReal |twoPoint (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) x - twoPoint (criticalCutLaw ε g r 0) x| ≤ ENNReal.ofReal η ∧
      ∑' x : PinnedFamily Site 4, ENNReal.ofReal |signedCumulant (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1| ≤
        ENNReal.ofReal η := by
  refine of_near fun r hr => ?_
  have hr0 := ha.trans_le hr.1
  have hχ := chi_lt_top hε hg hr0
  obtain ⟨H1, H2⟩ := freeLawLimitsParameters ε g _ _ hχ
  obtain ⟨-, -, -, h1⟩ := H1 _ _ _ _ _ _ (params_torus hε hg hr0)
  obtain ⟨-, -, h2, -⟩ := H1 _ _ _ _ _ _ (params_critical hε hg hr0)
  obtain ⟨c, hc, H3⟩ := H2 ENNReal.ofReal_lt_top 2 one_le_two
  have h3 := (H3 _ _ _ _ _ _ (params_torus hε hg hr0)).2 _ tendsto_side
  have h4 := (H3 _ _ _ _ _ _ (params_critical hε hg hr0)).1
  have h5 := (h1 _ tendsto_side).2.2.add h2.2.2
  have h6 := h3.add h4
  rw [add_zero] at h5 h6
  filter_upwards [h5.eventually_le_const (ENNReal.ofReal_pos.2 hη), h6.eventually_le_const (ENNReal.ofReal_pos.2 hη), tendsto_fst.eventually (lt_mem_nhds hr0)] with p e1 e2 hp
  rw [cutLawTop_ofReal ε g (criticalMass ε g) hp] at e1 e2
  exact ⟨(tsum_abs_sub_le _ _ _).trans e1, (tsum_abs_sub_le _ _ _).trans
    ((add_le_add (tsum_le_cumulantDistance _ _ hc.le) (tsum_le_cumulantDistance _ _ hc.le)).trans e2)⟩

/-! ### Laws in a source -/

private theorem near_source (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {r : ℝ} (hr : 0 < r) (A : ℝ) (s : Finset Site) {F : (s → ℝ) → ℝ} (hF : Continuous F)
    (hFb : ExpBounded F) {η : ℝ} (hη : 0 < η) : ∀ᶠ p : ℝ × ℝ × ℕ+ in 𝓝 r ×ˢ criticalLimit ε g, ∀ h, HasGrowth A 1 h →
      |∫ φ, F (restrictTo s φ) ∂torusFieldLaw p.2.2 ε g p.2.1 (ENNReal.ofReal p.1) h - ∫ φ, F (restrictTo s φ) ∂criticalCutLaw ε g p.1 h| ≤ η := by
  have hχ := chi_lt_top hε hg hr
  have h1 := ((sourcedLawsConverge ε g _ _ ENNReal.ofReal_lt_top hχ _ _ _ _ _ _ (params_torus hε hg hr) A 1 s F hF hFb).2 (η / 2) (half_pos hη)).2 _ tendsto_side
  have h2 := ((sourcedLawsConverge ε g _ _ ENNReal.ofReal_lt_top hχ _ _ _ _ _ _ (params_critical hε hg hr) A 1 s F hF hFb).2 (η / 2) (half_pos hη)).1
  filter_upwards [h1, h2, tendsto_fst.eventually (lt_mem_nhds hr)] with p e1 e2 hp h hh
  have e3 := (e2 h hh).2
  rw [cutLawTop_ofReal ε g (criticalMass ε g) hp] at e3
  have e4 := abs_sub_le_iff.1 (e1 h hh).2
  have e5 := abs_sub_le_iff.1 e3
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private theorem memLp_spin {X : Type*} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x : X) : MemLp (fun φ : X → ℝ => φ x) 2 μ := by
  simpa using FreeInequalities.memLp_prod hμ (univ : Finset (Fin 1)) fun _ => x

/-- The covariance of two spins. -/
theorem fieldCov_eq {X : Type*} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x y : X) : fieldCov μ x y = pairMoment μ x y - fieldMean μ x * fieldMean μ y := by
  have := hμ.1
  rw [fieldCov, covariance_eq_sub (memLp_spin hμ x) (memLp_spin hμ y)]
  rfl

/-- The law of the critical field in a source of at most linear growth has all exponential moments, and its covariances are dominated by those at zero source. -/
theorem critical_source_facts (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {r : ℝ} (hr : 0 < r) {A : ℝ} {h : Field} (hh : HasGrowth A 1 h) :
    HasExpMoments (criticalCutLaw ε g r h) ∧ CovarianceDominated (criticalCutLaw ε g r h) (criticalCutLaw ε g r 0) := by
  obtain ⟨-, h1, -, -, h2, -⟩ := arbitraryFieldLattice ε hε g _ _ h (Threshold.isFerroParam_criticalMass hε hg) (ENNReal.ofReal_pos.2 hr)
    (Or.inr ⟨ENNReal.ofReal_lt_top, chi_lt_top hε hg hr, A, 1, hh⟩)
  rw [cutLawTop_ofReal ε g _ hr] at h1 h2
  rw [cutLawTop_ofReal ε g _ hr] at h2
  exact ⟨h1, h2⟩

private theorem abs_cov_sub_le {p p' m m' n n' η M : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (h1 : |p - p'| ≤ η) (h2 : |m - m'| ≤ η) (h3 : |n - n'| ≤ η) (hm : |m'| ≤ M) (hn : |n'| ≤ M) :
    |(p - m * n) - (p' - m' * n')| ≤ (2 + 2 * M) * η := by
  have e : (p - m * n) - (p' - m' * n') = (p - p') - ((m - m') * (n - n') + (m - m') * n' + m' * (n - n')) := by ring
  rw [e]
  have i1 : |(m - m') * (n - n')| ≤ 1 * η := by rw [abs_mul]; exact mul_le_mul (h2.trans hη1) h3 (abs_nonneg _) zero_le_one
  have i2 : |(m - m') * n'| ≤ η * M := by rw [abs_mul]; exact mul_le_mul h2 hn (abs_nonneg _) hη
  have i3 : |m' * (n - n')| ≤ M * η := by rw [abs_mul]; exact mul_le_mul hm h3 (abs_nonneg _) ((abs_nonneg _).trans hm)
  have i4 := abs_sub (p - p') ((m - m') * (n - n') + (m - m') * n' + m' * (n - n'))
  have i5 := abs_add_le ((m - m') * (n - n') + (m - m') * n') (m' * (n - n'))
  have i6 := abs_add_le ((m - m') * (n - n')) ((m - m') * n')
  linarith

/-- **The covariances in a source converge**, uniformly in the length, in the source and in the site from a finite set. `M` bounds the means of the critical field. -/
theorem exists_source_limits (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {a b : ℝ} (ha : 0 < a) {A M : ℝ} {s : Finset Site} (h0 : 0 ∈ s)
    (hM : ∀ r ∈ Set.Icc a b, ∀ h, HasGrowth A 1 h → ∀ y ∈ s, |fieldMean (criticalCutLaw ε g r h) y| ≤ M) {η : ℝ} (hη : 0 < η) :
    CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b, ∀ h, HasGrowth A 1 h → ∀ y ∈ s,
      |fieldCov (torusFieldLaw n ε g lam (ENNReal.ofReal r) h) 0 y - fieldCov (criticalCutLaw ε g r h) 0 y| ≤ η := by
  set δ := min 1 (η / (2 + 2 * |M|)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδη : (2 + 2 * |M|) * δ ≤ η := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (η / (2 + 2 * |M|))) (by positivity : 0 ≤ 2 + 2 * |M|)
    rwa [mul_div_cancel₀ _ (by positivity : 2 + 2 * |M| ≠ 0)] at this
  have h1 : ∀ᶠ q in criticalLimit ε g, ∀ r ∈ Set.Icc a b, ∀ y : s, ∀ h, HasGrowth A 1 h →
      |pairMoment (torusFieldLaw q.2 ε g q.1 (ENNReal.ofReal r) h) 0 y - pairMoment (criticalCutLaw ε g r h) 0 y| ≤ δ ∧
      |fieldMean (torusFieldLaw q.2 ε g q.1 (ENNReal.ofReal r) h) y - fieldMean (criticalCutLaw ε g r h) y| ≤ δ := by
    refine of_near fun r hr => eventually_all.2 fun y => ?_
    have hr0 := ha.trans_le hr.1
    have e1 := expBounded_eval (MvPolynomial.X (⟨0, h0⟩ : s) * MvPolynomial.X y)
    have e2 := expBounded_eval (MvPolynomial.X y : MvPolynomial s ℝ)
    simp only [map_mul, MvPolynomial.eval_X] at e1 e2
    filter_upwards [near_source hε hg hr0 A s e1.1 e1.2 hδ0, near_source hε hg hr0 A s e2.1 e2.2 hδ0] with p i1 i2 h hh
    exact ⟨i1 h hh, i2 h hh⟩
  filter_upwards [h1] with q hq r hr h hh y hy
  have hr0 := ha.trans_le hr.1
  have i1 := hq r hr ⟨y, hy⟩ h hh
  have i0 := hq r hr ⟨0, h0⟩ h hh
  rw [fieldCov_eq (SourceLimit.hasExpMoments_torusFieldLaw hg h), fieldCov_eq (critical_source_facts hε hg hr0 hh).1]
  exact (abs_cov_sub_le hδ0.le (min_le_left _ _) i1.1 i0.2 i1.2 ((hM r hr h hh 0 h0).trans (le_abs_self M)) ((hM r hr h hh y hy).trans (le_abs_self M))).trans hδη

end Phi44Eps.Proofs.GoodTori
