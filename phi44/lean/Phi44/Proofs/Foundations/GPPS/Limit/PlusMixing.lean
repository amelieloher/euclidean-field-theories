module

public import Phi44.Proofs.Foundations.GPPS.Limit.PlusConvergence
import Phi44.Proofs.Foundations.GPPS.Limit.Kernel
import Phi44.Proofs.Foundations.GPPS.Limit.Tempered
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Decorrelation of bounded increasing spin tests in the plus state -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private theorem restrict_measurable (s : Finset Site) : Measurable (restrictTo s) :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

private theorem plus_specification_mul (g lam : ℝ) (U : Finset Site)
    (η : Field) {F G : Field → ℝ} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ z : U → ℝ, G (glue U z η) = G η) :
    (∫ φ, F φ * G φ ∂specification g lam 0 U η) =
      (∫ φ, F φ ∂specification g lam 0 U η) * G η := by
  have hFG : Measurable (fun φ => F φ * G φ) := hF.mul hG
  unfold specification
  rw [integral_smul_measure, integral_smul_measure,
    integral_map (measurable_glue U η).aemeasurable hFG.aestronglyMeasurable,
    integral_map (measurable_glue U η).aemeasurable hF.aestronglyMeasurable]
  simp_rw [he, integral_mul_const, smul_eq_mul]
  ring

private theorem plus_integral_mul_bound {μ : Measure Field} {f g : Field → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have he : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply', conj_trivial]
  rw [← he, ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

private theorem plus_shift_preserving {μ : Measure Field} (hμ : IsTranslationInvariant μ) (x : Site) :
    MeasurePreserving (shiftField x) μ μ := ⟨by unfold shiftField; fun_prop, hμ x⟩

private theorem plus_outside_eventually (s U : Finset Site) :
    ∀ᶠ x in cofinite, ∀ i ∈ s, i + x ∉ U := by
  classical
  filter_upwards [(U.biUnion (fun j => s.image (j - ·))).eventually_cofinite_notMem] with x hx
  intro i hi hix
  exact hx (Finset.mem_biUnion.mpr ⟨i + x, hix, Finset.mem_image.mpr ⟨i, hi, by abel⟩⟩)

private theorem local_upper_boundary (he : GPPSCurrentExpansion.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {r : ℕ} {s : Finset Site} (hs : s ⊆ box r)
    (η : Field) (hη : η ∉ badBoundary r) {F : (s → ℝ) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    (∫ φ, F (restrictTo s φ) ∂specification g lam 0 (box r) η) ≤
      ∫ φ, F (restrictTo s φ) ∂specification g lam 0 (box r) (plusBoundary r) := by
  let G (z : box r → ℝ) := F (fun x : s => z ⟨x, hs x.property⟩)
  have hc : Continuous G := hF.comp (continuous_pi fun x => continuous_apply _)
  have hm : Monotone G := fun _ _ h => hmono fun x => h ⟨x, hs x.property⟩
  apply specification_boundary_order he hfkg hg lam (box r) η (plusBoundary r) _ G hc hm
    ⟨C, fun _ => hC _⟩
  intro x hx
  have hx' := exterior_mem_box hx
  have hn : ¬ (r : ℝ) ^ (1 / 4 : ℝ) < |η x| := by
    intro hh
    exact hη (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx', hh⟩⟩)
  exact (le_abs_self _).trans (not_lt.mp hn)

private theorem plus_conditional_error
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    (s : Finset Site) {F : (s → ℝ) → ℝ} (hF : Continuous F) (hmono : Monotone F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    let f (φ : Field) := F (restrictTo s φ)
    let b := ∫ φ, f φ ∂γ
    let B (r : ℕ) (η : Field) := ∫ φ, f φ ∂specification g lam 0 (box r) η
    let u (r : ℕ) (η : Field) := B r η - b
    (∀ r, Measurable (B r)) ∧ (∀ r, MemLp (u r) 2 γ) ∧
      Tendsto (fun r => lpNorm (u r) 2 γ) atTop (𝓝 0) := by
  intro f b B u
  let : IsProbabilityMeasure γ := hγ.1.1.1
  have hC0 := (abs_nonneg (F 0)).trans (hC 0)
  have hf : Measurable f := hF.measurable.comp (restrict_measurable s)
  have hi : Integrable f γ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun φ => hC (restrictTo s φ))
  have hP (r : ℕ) (η : Field) : IsProbabilityMeasure (specification g lam 0 (box r) η) :=
    ((he g hg lam).2.2.2.2.2 (box r) η 0).1
  have hb (r : ℕ) (η : Field) : |B r η| ≤ C := by
    let : IsProbabilityMeasure (specification g lam 0 (box r) η) := hP r η
    have hh : ∀ᵐ φ ∂specification g lam 0 (box r) η, ‖f φ‖ ≤ C :=
      ae_of_all _ fun φ => hC (restrictTo s φ)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one, B] using norm_integral_le_of_norm_le_const hh
  have hmean : |b| ≤ C := by
    have hh : ∀ᵐ φ ∂γ, ‖f φ‖ ≤ C := ae_of_all _ fun φ => hC (restrictTo s φ)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one, b] using norm_integral_le_of_norm_le_const hh
  have hbm (r : ℕ) : Measurable (B r) := by
    change Measurable fun η => ∫ φ, f φ ∂gibbsKernel g lam 0 (box r) η
    exact hf.stronglyMeasurable.integral_kernel.measurable
  have hbound (r : ℕ) (η : Field) : |u r η| ≤ 2 * C := by
    change |B r η - b| ≤ _
    exact (abs_sub _ _).trans (by linarith only [hb r η, hmean])
  have hu (r : ℕ) : MemLp (u r) 2 γ :=
    MemLp.of_bound ((hbm r).sub measurable_const).aestronglyMeasurable (2 * C)
      (ae_of_all _ (hbound r))
  refine ⟨hbm, hu, ?_⟩
  have hz (r : ℕ) : ∫ φ, u r φ ∂γ = 0 := by
    have hBi : Integrable (B r) γ := Integrable.of_bound (hbm r).aestronglyMeasurable C
      (ae_of_all _ (hb r))
    have hmean' : (∫ η, B r η ∂γ) = b := (dlr_integral hγ.1.1 (box r) (hP r) hi).symm
    rw [show (∫ η, u r η ∂γ) = ∫ η, B r η - b ∂γ from rfl,
      integral_sub hBi (integrable_const b), hmean', integral_const, probReal_univ, one_smul, sub_self]
  let a (r : ℕ) := B r (plusBoundary r)
  have ha : Tendsto a atTop (𝓝 b) :=
    (plus_box_convergence he hm hext hfkg hg lam hγ s F hF
      ⟨C, 0, fun z => by simpa only [pow_zero, mul_one] using hC z⟩).2.2
  have hpt : ∀ᶠ r in atTop, ∀ η, max (u r η) 0 ≤
      |a r - b| + (2 * C) * (badBoundary r).indicator (fun _ => (1 : ℝ)) η := by
    filter_upwards [(eventually_all_finset s).mpr (fun x _ => eventually_mem_box x)] with r hr η
    by_cases hη : η ∈ badBoundary r
    · rw [Set.indicator_of_mem hη, mul_one]
      exact max_le ((le_abs_self _).trans ((hbound r η).trans (le_add_of_nonneg_left (abs_nonneg _))))
        (add_nonneg (abs_nonneg _) (by positivity))
    · rw [Set.indicator_of_notMem hη, mul_zero, add_zero]
      have h := local_upper_boundary he hfkg hg lam hr η hη hF hmono hC
      exact max_le ((sub_le_sub_right h b).trans (le_abs_self _)) (abs_nonneg _)
  have hhalf : ∀ᶠ r in atTop, (∫ η, |u r η| ∂γ) ≤
      2 * (|a r - b| + (2 * C) * γ.real (badBoundary r)) := by
    filter_upwards [hpt] with r hr
    have hui := (hu r).integrable (by norm_num)
    have hmax : Integrable (fun η => max (u r η) 0) γ := hui.sup (integrable_const (0 : ℝ))
    have heq (η : Field) : |u r η| = 2 * max (u r η) 0 - u r η := by
      by_cases h : 0 ≤ u r η
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
      · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (le_of_not_ge h)]
        ring
    simp_rw [heq]
    rw [integral_sub (hmax.const_mul 2) hui, integral_const_mul, hz r, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hb' := ((integrable_const (μ := γ) (1 : ℝ)).indicator (measurable_badBoundary r)).const_mul (2 * C)
    refine (integral_mono hmax ((integrable_const _).add hb') hr).trans_eq ?_
    change (∫ η, |a r - b| + (2 * C) * (badBoundary r).indicator (fun _ => (1 : ℝ)) η ∂γ) = _
    have hI : (∫ η, (badBoundary r).indicator (fun _ => (1 : ℝ)) η ∂γ) = γ.real (badBoundary r) :=
      integral_indicator_one (measurable_badBoundary r)
    rw [integral_add (integrable_const _) hb', integral_const, probReal_univ, one_smul,
      integral_const_mul, hI]
  let d (r : ℕ) := 2 * (|a r - b| + (2 * C) * γ.real (badBoundary r))
  have hd : Tendsto d atTop (𝓝 0) := by
    have ha' := (ha.sub_const b).abs
    have hbad := (tempered_badBoundary_tendsto hm hg hγ.1).const_mul (2 * C)
    simpa only [d, sub_self, abs_zero, mul_zero, add_zero] using (ha'.add hbad).const_mul 2
  have hsquare : Tendsto (fun r => ∫ η, ‖u r η‖ ^ 2 ∂γ) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) _
      (by simpa only [mul_zero] using hd.const_mul (2 * C))
    filter_upwards [hhalf] with r hr
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((hu r).integrable (by norm_num)).abs.const_mul (2 * C))
      (ae_of_all _ fun η => ?_)).trans ?_
    · rw [Real.norm_eq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hbound r η) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hLp (r : ℕ) : lpNorm (u r) 2 γ = (∫ η, ‖u r η‖ ^ 2 ∂γ) ^ (2⁻¹ : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hu r).aestronglyMeasurable]
    norm_num [Real.rpow_natCast]
  simpa only [hLp, Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0)] using
    hsquare.rpow_const (p := (2⁻¹ : ℝ)) (Or.inr (by norm_num))

/-- The upper boundary comparison and DLR identity imply decorrelation of
a bounded continuous increasing local observable from translated local
square-integrable observables. -/
public theorem plus_mixing_increasing_first
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    (s t : Finset Site) {F : (s → ℝ) → ℝ} (hF : Continuous F) (hmono : Monotone F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) {G : (t → ℝ) → ℝ} (hG : Measurable G)
    (hG₂ : MemLp (fun φ => G (restrictTo t φ)) 2 γ) :
    Tendsto (fun x : Site =>
      (∫ φ, F (restrictTo s φ) * G (restrictTo t (shiftField x φ)) ∂γ) -
      (∫ φ, F (restrictTo s φ) ∂γ) * ∫ φ, G (restrictTo t (shiftField x φ)) ∂γ)
      cofinite (𝓝 0) := by
  let : IsProbabilityMeasure γ := hγ.1.1.1
  let f (φ : Field) := F (restrictTo s φ)
  let v (φ : Field) := G (restrictTo t φ)
  let v' (x : Site) := v ∘ shiftField x
  let b := ∫ φ, f φ ∂γ
  let B (r : ℕ) (η : Field) := ∫ φ, f φ ∂specification g lam 0 (box r) η
  let u (r : ℕ) (η : Field) := B r η - b
  have hinv := ((hext g hg lam).2.2.2.1 γ hγ).1
  have hf : Measurable f := hF.measurable.comp (restrict_measurable s)
  have hv : Measurable v := hG.comp (restrict_measurable t)
  have hf₂ : MemLp f 2 γ := MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun φ => hC (restrictTo s φ))
  have hv₂ (x : Site) : MemLp (v' x) 2 γ := hG₂.comp_measurePreserving (plus_shift_preserving hinv x)
  have hvnorm (x : Site) : lpNorm (v' x) 2 γ = lpNorm v 2 γ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (plus_shift_preserving hinv x))
  have hp (U : Finset Site) (η : Field) : IsProbabilityMeasure (specification g lam 0 U η) :=
    ((he g hg lam).2.2.2.2.2 U η 0).1
  obtain ⟨hB, hu, hulim⟩ := plus_conditional_error he hm hext hfkg hg lam hγ s hF hmono hC
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hvpos : 0 < lpNorm v 2 γ + 1 := add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  obtain ⟨r, hr⟩ := (hulim.eventually_lt_const (div_pos hε hvpos)).exists
  filter_upwards [plus_outside_eventually t (box r)] with x hx
  have hconst (η : Field) (z : box r → ℝ) : v' x (glue (box r) z η) = v' x η := by
    apply congrArg G
    funext i
    change glue (box r) z η ((i : Site) + x) = η ((i : Site) + x)
    exact dite_eq_right (hx i i.property)
  have hprod : Integrable (fun φ => f φ * v' x φ) γ := hf₂.integrable_mul (hv₂ x)
  have hD : (∫ φ, f φ * v' x φ ∂γ) = ∫ η, B r η * v' x η ∂γ := by
    rw [dlr_integral hγ.1.1 (box r) (hp _) hprod]
    exact integral_congr_ae (ae_of_all _ fun η => plus_specification_mul g lam (box r) η hf
      (hv.comp (plus_shift_preserving hinv x).measurable) (hconst η))
  have hvi := (hv₂ x).integrable (by norm_num)
  have hu' : MemLp (u r) 2 γ := hu r
  have hb₂ : MemLp (B r) 2 γ := by
    have h : B r = u r + fun _ => b := by funext η; exact (sub_add_cancel _ _).symm
    rw [h]
    exact hu'.add (memLp_const b)
  have hBi : Integrable (fun φ => B r φ * v' x φ) γ := hb₂.integrable_mul (hv₂ x)
  change dist ((∫ φ, f φ * v' x φ ∂γ) - b * ∫ φ, v' x φ ∂γ) 0 < ε
  rw [hD, ← integral_const_mul, ← integral_sub hBi (hvi.const_mul b), Real.dist_eq, sub_zero]
  have hsub : (fun φ => B r φ * v' x φ - b * v' x φ) = fun φ => u r φ * v' x φ := by
    funext φ
    exact (sub_mul _ _ _).symm
  rw [hsub]
  calc
    _ ≤ lpNorm (u r) 2 γ * lpNorm (v' x) 2 γ := plus_integral_mul_bound hu' (hv₂ x)
    _ ≤ lpNorm (u r) 2 γ * (lpNorm v 2 γ + 1) := by
      rw [hvnorm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) lpNorm_nonneg
    _ < ε := (lt_div_iff₀ hvpos).mp hr

private theorem smooth_sub_monotone {s : Finset Site} {H : (s → ℝ) → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hcomp : HasCompactSupport H) :
    ∃ (F G : (s → ℝ) → ℝ) (C D : ℝ), Continuous F ∧ Continuous G ∧
      Monotone F ∧ Monotone G ∧ (∀ z, |F z| ≤ C) ∧ (∀ z, |G z| ≤ D) ∧ H = F - G := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hH (by simp)
  obtain ⟨r, hr⟩ := hcomp.isCompact.isBounded.subset_ball (0 : s → ℝ)
  let R := |r| + 1
  have hR : 0 < R := by positivity
  have hrR : r < R := (le_abs_self r).trans_lt (lt_add_one _)
  let clamp (x : s → ℝ) (i : s) := min R (max (-R) (x i))
  have hc : Continuous clamp := continuous_pi fun i =>
    continuous_const.min (continuous_const.max (continuous_apply i))
  have hb (z : s → ℝ) (i : s) : |clamp z i| ≤ R := by
    refine abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hm : Monotone clamp := fun _ _ h i => min_le_min_left _ (max_le_max_left _ (h i))
  have hHc (z : s → ℝ) : H (clamp z) = H z := by
    by_cases hz : ∀ i, |z i| ≤ R
    · congr 1
      funext i
      exact (min_eq_right (max_le (by linarith) (abs_le.mp (hz i)).2)).trans
        (max_eq_right (abs_le.mp (hz i)).1)
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hzi : R < |z i| := lt_of_not_ge hi
      have hcz : |clamp z i| = R := by
        by_cases h : 0 ≤ z i
        · rw [abs_of_nonneg h] at hzi
          change |min R (max (-R) (z i))| = R
          rw [min_eq_left (hzi.le.trans (le_max_right _ _)), abs_of_nonneg hR.le]
        · rw [abs_of_neg (lt_of_not_ge h)] at hzi
          have h' : z i ≤ -R := by linarith only [hzi]
          change |min R (max (-R) (z i))| = R
          rw [max_eq_left h', min_eq_right (by linarith only [hR]), abs_neg, abs_of_nonneg hR.le]
      have hzero (y : s → ℝ) (hy : R ≤ ‖y‖) : H y = 0 := by
        by_contra hn
        have hmem : y ∈ Function.support H := hn
        have hh := hr (subset_tsupport H hmem)
        rw [Metric.mem_ball, dist_zero_right] at hh
        exact (not_lt_of_ge hy) (hh.trans hrR)
      rw [hzero z (hzi.le.trans (norm_le_pi_norm z i)), hzero (clamp z)
        (hcz.symm.le.trans (norm_le_pi_norm (clamp z) i))]
  let G (z : s → ℝ) := (K : ℝ) * ∑ i, clamp z i
  let F (z : s → ℝ) := H z + G z
  have hGc : Continuous G := continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i |>.comp hc)
  have hGm : Monotone G := fun _ _ h => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hm h i) K.coe_nonneg
  have hFm : Monotone F := by
    intro x y hxy
    have hs : ∀ i, 0 ≤ clamp y i - clamp x i := fun i => sub_nonneg.mpr (hm hxy i)
    have hsum : ‖clamp y - clamp x‖ ≤ ∑ i, (clamp y i - clamp x i) := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hs i)).mpr
      intro i
      change |clamp y i - clamp x i| ≤ _
      rw [abs_of_nonneg (hs i)]
      exact Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
    have hdist := hK.dist_le_mul (clamp y) (clamp x)
    rw [Real.dist_eq, dist_eq_norm, hHc, hHc] at hdist
    have hcalc := ((neg_le_abs (H y - H x)).trans hdist).trans (mul_le_mul_of_nonneg_left hsum K.coe_nonneg)
    unfold F G
    rw [Finset.sum_sub_distrib, mul_sub] at hcalc
    linarith only [hcalc]
  have hGb (z : s → ℝ) : |G z| ≤ (K : ℝ) * (Fintype.card s * R) := by
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg K.coe_nonneg]
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    calc
      _ ≤ ∑ i, |clamp z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : s, R := Finset.sum_le_sum fun i _ => hb z i
      _ = _ := by simp
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuous hH.continuous
  refine ⟨F, G, B + (K : ℝ) * (Fintype.card s * R), _, hH.continuous.add hGc, hGc,
    hFm, hGm, fun z => (abs_add_le ..).trans (add_le_add (hB z) (hGb z)), hGb, ?_⟩
  funext z
  exact (add_sub_cancel_right (H z) (G z)).symm

/-- The largest tempered Gibbs state mixes on local square-integrable
observables. Smooth compactly supported approximants split into two
bounded increasing tests after clamping the coordinates. -/
public theorem plus_spin_mixing
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ) :
    IsMixing γ := by
  let : IsProbabilityMeasure γ := hγ.1.1.1
  intro s t F G hF hG hF₂ hG₂
  let f (φ : Field) := F (restrictTo s φ)
  let v (φ : Field) := G (restrictTo t φ)
  let v' (x : Site) := v ∘ shiftField x
  let cov (f₀ : Field → ℝ) (x : Site) :=
    (∫ φ, f₀ φ * v' x φ ∂γ) - (∫ φ, f₀ φ ∂γ) * ∫ φ, v' x φ ∂γ
  let ν := γ.map (restrictTo s)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (restrict_measurable s).aemeasurable).2 inferInstance
  have hmapp := (restrict_measurable s).aemeasurable (μ := γ)
  have hFν : MemLp F 2 ν := (memLp_map_measure_iff hF.aestronglyMeasurable hmapp).2 hF₂
  have hinv := ((hext g hg lam).2.2.2.1 γ hγ).1
  have hv := hG.comp (restrict_measurable t)
  have hv₂ (x : Site) : MemLp (v' x) 2 γ := hG₂.comp_measurePreserving (plus_shift_preserving hinv x)
  have hvnorm (x : Site) : lpNorm (v' x) 2 γ = lpNorm v 2 γ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (plus_shift_preserving hinv x))
  have hlin {a b : Field → ℝ} (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) (x : Site) :
      cov (a - b) x = cov a x - cov b x := by
    unfold cov
    simp_rw [Pi.sub_apply, sub_mul]
    have hai : Integrable (fun φ => a φ * v' x φ) γ := ha.integrable_mul (hv₂ x)
    have hbi : Integrable (fun φ => b φ * v' x φ) γ := hb.integrable_mul (hv₂ x)
    rw [integral_sub hai hbi, integral_sub (ha.integrable (by norm_num)) (hb.integrable (by norm_num))]
    ring
  have hmean {a : Field → ℝ} (ha : MemLp a 2 γ) : |∫ φ, a φ ∂γ| ≤ lpNorm a 2 γ := by
    have ht := plus_integral_mul_bound ha (memLp_const (1 : ℝ) : MemLp (fun _ : Field => (1 : ℝ)) 2 γ)
    have hn : lpNorm (fun _ : Field => (1 : ℝ)) 2 γ = 1 := by
      rw [lpNorm_const' (by norm_num) (by norm_num), probReal_univ, Real.one_rpow, norm_one, one_mul]
    simpa only [hn, mul_one] using ht
  have hcov {a : Field → ℝ} (ha : MemLp a 2 γ) (x : Site) :
      |cov a x| ≤ 2 * lpNorm a 2 γ * lpNorm v 2 γ := by
    unfold cov
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₁ := plus_integral_mul_bound ha (hv₂ x)
    have h₂ := mul_le_mul (hmean ha) (hmean (hv₂ x)) (abs_nonneg _) lpNorm_nonneg
    rw [hvnorm] at h₁ h₂
    linarith only [h₁, h₂]
  change Tendsto (cov f) cofinite (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (lpNorm v 2 γ + 1))
  have hvpos : 0 < lpNorm v 2 γ + 1 := add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  have hd : 0 < δ := div_pos hε (mul_pos (by norm_num) hvpos)
  obtain ⟨H, hHC, hHD, hH⟩ := hFν.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hd
  let H' (φ : Field) := H (restrictTo s φ)
  have herr : lpNorm (f - H') 2 γ ≤ δ := by
    change lpNorm ((F - H) ∘ restrictTo s) 2 γ ≤ δ
    rw [← toReal_eLpNorm, ← eLpNorm_map_measure
      ((hF.sub hHD.continuous.measurable).aestronglyMeasurable (μ := ν)) hmapp]
    simpa only [ENNReal.toReal_ofReal hd.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  obtain ⟨F₁, F₂, C₁, C₂, hc₁, hc₂, hm₁, hm₂, hb₁, hb₂, heq⟩ := smooth_sub_monotone hHD hHC
  let a (φ : Field) := F₁ (restrictTo s φ)
  let b (φ : Field) := F₂ (restrictTo s φ)
  have ha : MemLp a 2 γ := MemLp.of_bound (hc₁.measurable.comp (restrict_measurable s)).aestronglyMeasurable
    C₁ (ae_of_all _ fun φ => hb₁ (restrictTo s φ))
  have hb : MemLp b 2 γ := MemLp.of_bound (hc₂.measurable.comp (restrict_measurable s)).aestronglyMeasurable
    C₂ (ae_of_all _ fun φ => hb₂ (restrictTo s φ))
  have hH' : H' = a - b := by funext φ; exact congrFun heq (restrictTo s φ)
  have hHF : Tendsto (cov H') cofinite (𝓝 0) := by
    rw [hH']
    have h₁ : Tendsto (cov a) cofinite (𝓝 0) :=
      plus_mixing_increasing_first he hm hext hfkg hg lam hγ s t hc₁ hm₁ hb₁ hG hG₂
    have h₂ : Tendsto (cov b) cofinite (𝓝 0) :=
      plus_mixing_increasing_first he hm hext hfkg hg lam hγ s t hc₂ hm₂ hb₂ hG hG₂
    simpa only [sub_self, ← hlin ha hb] using h₁.sub h₂
  filter_upwards [Metric.tendsto_nhds.mp hHF (ε / 2) (by positivity)] with x hx
  have hH₂ : MemLp H' 2 γ := hH'.symm ▸ ha.sub hb
  have hf₂ : MemLp f 2 γ := hF₂
  have hbound := hcov (hf₂.sub hH₂) x
  rw [hlin hf₂ hH₂] at hbound
  have hsmall : 2 * lpNorm (f - H') 2 γ * lpNorm v 2 γ ≤ ε / 2 := by
    calc
      _ ≤ 2 * δ * (lpNorm v 2 γ + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left herr (by norm_num))
          (le_add_of_nonneg_right zero_le_one) lpNorm_nonneg (by positivity)
      _ = _ := by dsimp only [δ]; field_simp [hvpos.ne']; ring
  rw [Real.dist_eq, sub_zero] at hx ⊢
  have ht := abs_add_le (cov f x - cov H' x) (cov H' x)
  rw [sub_add_cancel] at ht
  linarith only [ht, hbound.trans hsmall, hx]

end Phi44.Proofs.GPPSLimit
