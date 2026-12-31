module

public import Phi44Eps.Proofs.S10.Lipschitz.Along
import Phi44Eps.Proofs.S10.Lipschitz.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dependence of the fixed-point mean on the source

Paper lines 3389–3392 and 3544–3548. The comparison of two means is passed
to the limit using the profile convergence. Truncating a source gives a
compactly supported continuous source, and the error tends to zero by
dominated convergence against the fixed-point profile.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedLipschitz

private noncomputable def latticeBound (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) (h h' q : Space → ℝ) : ℝ :=
  scaledChi ε g (criticalMass ε g) R *
    ∫ z, latticeForm R (fun a => |q a|) (fun a => |h a - h' a|) z ∂runningProfile ε g (criticalMass ε g) R

private noncomputable def limitBound (χ : ℝ) (ν : Measure Space) (h h' q : Space → ℝ) : ℝ :=
  χ * ∫ z, continuumForm (fun a => |q a|) (fun a => |h a - h' a|) z ∂ν

private theorem abs_isCc {q : Space → ℝ} (hq : IsCc q) : IsCc (fun a => |q a|) :=
  ⟨hq.1.abs, hq.2.abs⟩

private theorem comparison {ε : ℝ} {g : ℝ≥0∞} {χ : ℝ} {ν : Measure Space}
    (hp : IsFlowParam ε g (criticalMass ε g)) (hcrit : CriticalObjectsWellDefined ε g)
    (hχ : Tendsto (fun R : ℝ => scaledChi ε g (criticalMass ε g) R) atTop (𝓝 χ))
    (hP : ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
      ConvergesPolynomially (fun k => runningProfile ε g (criticalMass ε g) (N k)) ν)
    {h h' q : Space → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hg : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖))
    (hg' : ∃ A : ℝ, ∀ z, |h' z| ≤ A * (1 + ‖z‖)) (hq : IsCc q) :
    (∀ᶠ R : ℝ in atTop, |runningWDeriv ε g (criticalMass ε g) R h ![q] -
      runningWDeriv ε g (criticalMass ε g) R h' ![q]| ≤ latticeBound ε g R h h' q) ∧
    Tendsto (fun R => latticeBound ε g R h h' q) atTop (𝓝 (limitBound χ ν h h' q)) := by
  have H (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) :=
    tendsto_form_integral hN (hP N hN) (abs_isCc hq) (hh.sub hh').abs (abs_difference_growth hg hg')
  have hI : ∀ᶠ R : ℝ in atTop, Integrable (latticeForm R (fun a => |q a|) (fun a => |h a - h' a|))
      (runningProfile ε g (criticalMass ε g) R) :=
    eventually_iff_seq_eventually.2 fun N hN => (H N hN).1
  have hF : Tendsto (fun R : ℝ => ∫ z, latticeForm R (fun a => |q a|) (fun a => |h a - h' a|) z
      ∂runningProfile ε g (criticalMass ε g) R) atTop
      (𝓝 (∫ z, continuumForm (fun a => |q a|) (fun a => |h a - h' a|) z ∂ν)) :=
    tendsto_of_seq_tendsto fun N hN => (H N hN).2
  refine ⟨?_, hχ.mul hF⟩
  filter_upwards [hI, eventually_gt_atTop (0 : ℝ)] with R hi hR
  exact abs_deriv_sub_le hp hcrit hR hg hg' hq.2 hi

private noncomputable def truncate (n : ℕ) (h : Space → ℝ) (z : Space) : ℝ :=
  min 1 (max 0 ((n : ℝ) + 1 - ‖z‖)) * h z

private theorem truncate_isCc (n : ℕ) {h : Space → ℝ} (hh : Continuous h) :
    IsCc (truncate n h) := by
  refine ⟨(continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))).mul hh,
    HasCompactSupport.intro (isCompact_closedBall (0 : Space) ((n : ℝ) + 1)) fun z hz => ?_⟩
  have hz' : (n : ℝ) + 1 < ‖z‖ := by simpa using hz
  simp [truncate, max_eq_left (sub_nonpos.mpr hz'.le)]

private theorem truncate_eq {n : ℕ} {h : Space → ℝ} {z : Space} (hz : ‖z‖ ≤ n) :
    truncate n h z = h z := by
  have h1 : 1 ≤ (n : ℝ) + 1 - ‖z‖ := by linarith
  simp [truncate, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private theorem truncate_abs_le (n : ℕ) (h : Space → ℝ) (z : Space) : |truncate n h z| ≤ |h z| := by
  have h1 : 0 ≤ min 1 (max 0 ((n : ℝ) + 1 - ‖z‖)) := le_min zero_le_one (le_max_left _ _)
  rw [truncate, abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)

private theorem truncate_error_le (n : ℕ) (h : Space → ℝ) (z : Space) :
    |h z - truncate n h z| ≤ |h z| := by
  let c := min 1 (max 0 ((n : ℝ) + 1 - ‖z‖))
  have h1 : 0 ≤ c := le_min zero_le_one (le_max_left _ _)
  have h2 : c ≤ 1 := min_le_left _ _
  have he : h z - truncate n h z = (1 - c) * h z := by dsimp [truncate, c]; ring
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr h2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

private theorem truncate_growth (n : ℕ) {h : Space → ℝ}
    (hg : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) :
    ∃ A : ℝ, ∀ z, |truncate n h z| ≤ A * (1 + ‖z‖) := by
  obtain ⟨A, hA⟩ := hg
  exact ⟨A, fun z => (truncate_abs_le n h z).trans (hA z)⟩

private theorem tends_cutoff_error {ν : Measure Space} [IsProbabilityMeasure ν]
    (hν : Integrable (fun z : Space => 1 + ‖z‖) ν)
    {h q : Space → ℝ} (hh : Continuous h) (hq : IsCc q)
    (hg : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) (χ : ℝ) :
    Tendsto (fun n : ℕ => limitBound χ ν h (truncate n h) q) atTop (𝓝 0) := by
  let G (p : Space × Space) := |q p.2| * |h (p.2 + p.1)|
  let F (n : ℕ) (p : Space × Space) := |q p.2| * |h (p.2 + p.1) - truncate n h (p.2 + p.1)|
  have hG : Integrable G (ν.prod volume) :=
    integrable_joint_form (abs_isCc hq) hh.abs (by simpa only [abs_abs] using hg) hν
  have hF (n : ℕ) : Integrable (F n) (ν.prod volume) :=
    integrable_joint_form (abs_isCc hq) (hh.sub (truncate_isCc n hh).1).abs
      (abs_difference_growth hg (truncate_growth n hg)) hν
  have hT : Tendsto (fun n : ℕ => ∫ p, F n p ∂ν.prod volume) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := ν.prod volume) (f := fun _ => (0 : ℝ))
      G (fun n => (hF n).aestronglyMeasurable) hG
      (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · simpa only [integral_zero] using H
    · change ‖|q p.2| * |h (p.2 + p.1) - truncate n h (p.2 + p.1)|‖ ≤ G p
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (truncate_error_le n h _) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_ge_atTop ‖p.2 + p.1‖] with n hn
      simp only [F, truncate_eq hn, sub_self, abs_zero, mul_zero]
  have he (n : ℕ) : limitBound χ ν h (truncate n h) q = χ * ∫ p, F n p ∂ν.prod volume := by
    simp only [limitBound, continuumForm]
    rw [integral_prod _ (hF n)]
  simpa only [mul_zero] using (hT.const_mul χ).congr (fun n => (he n).symm)

private theorem exists_limit_of_approx {m : ℝ → ℝ} {a : ℕ → ℝ}
    (mₙ : ℕ → ℝ → ℝ) (e : ℕ → ℝ → ℝ) (b : ℕ → ℝ)
    (hlim : ∀ n, Tendsto (mₙ n) atTop (𝓝 (a n)))
    (hcompare : ∀ n, ∀ᶠ R : ℝ in atTop, |m R - mₙ n R| ≤ e n R)
    (he : ∀ n, Tendsto (e n) atTop (𝓝 (b n)))
    (hT : Tendsto b atTop (𝓝 0)) :
    ∃ v : ℝ, Tendsto m atTop (𝓝 v) ∧ Tendsto a atTop (𝓝 v) := by
  have hc : CauchySeq m := by
    refine Metric.cauchySeq_iff.2 fun η hη => ?_
    obtain ⟨n, hn⟩ := (hT.eventually_lt_const (show (0 : ℝ) < η / 4 by positivity)).exists
    have hev : ∀ᶠ R : ℝ in atTop, dist (m R) (a n) < η / 2 := by
      filter_upwards [hcompare n, (he n).eventually_lt_const hn,
        Metric.tendsto_nhds.1 (hlim n) (η / 4) (by positivity)] with R hr hr' ha
      have hb : dist (m R) (mₙ n R) < η / 4 := by
        rw [Real.dist_eq]
        exact hr.trans_lt hr'
      calc dist (m R) (a n) ≤ dist (m R) (mₙ n R) + dist (mₙ n R) (a n) :=
            dist_triangle _ _ _
        _ < η / 4 + η / 4 := add_lt_add hb ha
        _ = η / 2 := by ring
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
    refine ⟨R₀, fun R hR S hS => ?_⟩
    calc dist (m R) (m S) ≤ dist (m R) (a n) + dist (a n) (m S) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add (hR₀ R hR) (by rw [dist_comm]; exact hR₀ S hS)
      _ = η := by ring
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, hv, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hT
  have hn := le_of_tendsto_of_tendsto (hv.sub (hlim n)).abs (he n) (hcompare n)
  simpa only [Real.dist_eq, abs_sub_comm] using hn

/-- The compact-source limits and the vanishing truncation error imply a limit for every source
of linear growth. The compact approximations converge to the same limit. -/
private theorem exists_mean_limit {ε : ℝ} {g : ℝ≥0∞} {χ : ℝ} {ν : Measure Space}
    [IsProbabilityMeasure ν] (hν : Integrable (fun z : Space => 1 + ‖z‖) ν)
    (hp : IsFlowParam ε g (criticalMass ε g)) (hcrit : CriticalObjectsWellDefined ε g)
    (hχ : Tendsto (fun R : ℝ => scaledChi ε g (criticalMass ε g) R) atTop (𝓝 χ))
    (hP : ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
      ConvergesPolynomially (fun k => runningProfile ε g (criticalMass ε g) (N k)) ν)
    (hcompact : ∀ h q : Space → ℝ, IsCc h → IsCc q →
      Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R h ![q]) atTop (𝓝 (fixedWDeriv ε h ![q])))
    {h q : Space → ℝ} (hh : Continuous h) (hg : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) (hq : IsCc q) :
    ∃ v : ℝ, Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R h ![q]) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => fixedWDeriv ε (truncate n h) ![q]) atTop (𝓝 v) := by
  have hcompare (n : ℕ) := comparison hp hcrit hχ hP hh (truncate_isCc n hh).1 hg (truncate_growth n hg) hq
  exact exists_limit_of_approx
    (fun n R => runningWDeriv ε g (criticalMass ε g) R (truncate n h) ![q])
    (fun n R => latticeBound ε g R h (truncate n h) q)
    (fun n => limitBound χ ν h (truncate n h) q)
    (fun n => hcompact (truncate n h) q (truncate_isCc n hh) hq)
    (fun n => (hcompare n).1) (fun n => (hcompare n).2)
    (tends_cutoff_error hν hh hq hg χ)

end Phi44Eps.Proofs.FixedLipschitz

namespace Phi44Eps.Proofs

open FixedLipschitz

public theorem fixedPointLimitsLipschitz_of (h1 : FixedPointUniqueness.partFunctional.Stmt)
    (h2 : FixedPointUniqueness.partShapes.Stmt) (h3 : FixedPointUniqueness.partDerivatives.Stmt)
    (_h4 : FixedPointCumulants.Stmt) : FixedPointLimits.partLipschitz.Stmt := by
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_along h1
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_along h2
  obtain ⟨ε₃, hε₃, H₃⟩ := exists_along h3
  refine ⟨min (1 / 10) (min ε₁ (min ε₂ ε₃)), by positivity, fun ε hε he => ?_⟩
  have e1 := (he.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have e2 := ((he.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have e3 := ((he.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hεsmall : ε ≤ 1 / 10 := (he.trans_le (min_le_left _ _)).le
  have hflow (g : ℝ≥0∞) (hg : 0 < g) : IsFlowParam ε g (criticalMass ε g) :=
    ⟨hε.le, hεsmall, (H₁ ε hε e1 g hg).2.1⟩
  have hc (g : ℝ≥0∞) (hg : 0 < g) := (H₁ ε hε e1 g hg).1
  let χ := fixedMass ε / cutMass ε 1
  let ν := fixedProfile ε
  have hd : 0 < cutMass ε 1 :=
    div_pos (Real.rpow_pos_of_pos one_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  have hχ (g : ℝ≥0∞) (hg : 0 < g) :
      Tendsto (fun R : ℝ => scaledChi ε g (criticalMass ε g) R) atTop (𝓝 χ) := by
    have hm : Tendsto (fun R : ℝ => runningMass ε g (criticalMass ε g) R) atTop (𝓝 (fixedMass ε)) :=
      tendsto_of_seq_tendsto fun N hN => ((H₁ ε hε e1 g hg).2.2 N hN).2.2.1
    exact (hm.div_const (cutMass ε 1)).congr fun R => by
      rw [runningMass_eq_mul_scaledChi, mul_div_cancel_left₀ _ hd.ne']
  have hP (g : ℝ≥0∞) (hg : 0 < g) (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) :
      ConvergesPolynomially (fun k => runningProfile ε g (criticalMass ε g) (N k)) ν :=
    ((H₂ ε hε e2 g hg).2.2 N hN).2.1
  have hprob : IsProbabilityMeasure ν :=
    ((H₂ ε hε e2 1 one_pos).2.2 (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop).1
  have hν : Integrable (fun z : Space => 1 + ‖z‖) ν :=
    (hP 1 one_pos (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop _
      (by fun_prop) ⟨1, 1, fun z => by rw [abs_of_nonneg (by positivity), one_mul, pow_one]⟩).1
  have hcompact (g : ℝ≥0∞) (hg : 0 < g) (h q : Space → ℝ) (hh : IsCc h) (hq : IsCc q) :
      Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R h ![q]) atTop (𝓝 (fixedWDeriv ε h ![q])) := by
    refine tendsto_of_seq_tendsto fun N hN => ((H₃ ε hε e3 g hg).2.2 N hN 1 le_rfl h ![q] hh ?_).2
    intro i
    fin_cases i
    exact hq
  have hlim (g : ℝ≥0∞) (hg : 0 < g) (h q : Space → ℝ) (hh : Continuous h)
      (hgrowth : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) (hq : IsCc q) :
      Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R h ![q]) atTop (𝓝 (fixedWDeriv ε h ![q])) := by
    obtain ⟨v, hv, hva⟩ := exists_mean_limit hν (hflow g hg) (hc g hg) (hχ g hg) (hP g hg)
      (hcompact g hg) hh hgrowth hq
    obtain ⟨v₁, hv₁, hv₁a⟩ := exists_mean_limit hν (hflow 1 one_pos) (hc 1 one_pos) (hχ 1 one_pos) (hP 1 one_pos)
      (hcompact 1 one_pos) hh hgrowth hq
    have heq : v = v₁ := tendsto_nhds_unique hva hv₁a
    have hf : fixedWDeriv ε h ![q] = v₁ := hv₁.limUnder_eq
    rwa [hf, ← heq]
  refine ⟨fun h hh hg g hg' => ⟨fun R hR => source_exists (hflow g hg') (hc g hg') hR hg,
    fun q hq => hlim g hg' h q hh hg hq⟩, ?_⟩
  intro h h' hh hh' hg q hq hq0
  obtain ⟨A, hA⟩ := hg
  have hG : ∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖) :=
    ⟨A, fun z => (le_add_of_nonneg_right (abs_nonneg (h' z))).trans (hA z)⟩
  have hG' : ∃ A : ℝ, ∀ z, |h' z| ≤ A * (1 + ‖z‖) :=
    ⟨A, fun z => (le_add_of_nonneg_left (abs_nonneg (h z))).trans (hA z)⟩
  refine ⟨integrable_joint_form hq (hh.sub hh').abs (abs_difference_growth hG hG') hν, ?_⟩
  have hcmp := comparison (hflow 1 one_pos) (hc 1 one_pos) (hχ 1 one_pos) (hP 1 one_pos) hh hh' hG hG' hq
  have hle := le_of_tendsto_of_tendsto ((hlim 1 one_pos h q hh hG hq).sub (hlim 1 one_pos h' q hh' hG' hq)).abs
    hcmp.2 hcmp.1
  have hqabs (a : Space) : |q a| = q a := abs_of_nonneg (hq0 a)
  simpa only [limitBound, continuumForm, χ, ν, hqabs] using hle

end Phi44Eps.Proofs
