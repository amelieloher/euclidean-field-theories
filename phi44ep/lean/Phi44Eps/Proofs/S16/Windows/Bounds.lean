module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quadratic-form bounds for observation windows

The windows of lines 5987 and 5999–6004 are compared through their Fourier
multipliers. The integration variable here is the heat time, the square of
the corresponding length in the paper.
-/

noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix MatrixOrder BigOperators

namespace Phi44Eps.Proofs

private def windowDensity (β u t : ℝ) : ℝ :=
  Real.exp (-t * u) * t ^ (-1 - β)

private def windowIntegral (β u a : ℝ) (B : Set ℝ) : ℝ :=
  ∫ t in Ioi a, B.indicator (windowDensity β u) t

private def windowCap (R : ℝ≥0∞) : Set ℝ :=
  if R = ⊤ then univ else Iic (R.toReal ^ 2)

private theorem measurableSet_windowCap (R : ℝ≥0∞) : MeasurableSet (windowCap R) := by
  unfold windowCap
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_Iic

private theorem windowCap_down {R : ℝ≥0∞} {x y : ℝ} (hxy : x ≤ y) (hy : y ∈ windowCap R) :
    x ∈ windowCap R := by
  unfold windowCap at *
  split_ifs at *
  · exact mem_univ _
  · exact hxy.trans hy

private theorem windowCap_for_length {s : ℝ} {R : ℝ≥0∞} (hs : 0 ≤ s)
    (hR : ENNReal.ofReal s ≤ R) : s ^ 2 ∈ windowCap R := by
  unfold windowCap
  split_ifs with h
  · exact mem_univ _
  · have hsR : s ≤ R.toReal := by
      have hh := ENNReal.toReal_mono h hR
      rwa [ENNReal.toReal_ofReal hs] at hh
    exact pow_le_pow_left₀ hs hsR 2

private theorem windowDensity_nonneg {β u t : ℝ} (ht : 0 ≤ t) :
    0 ≤ windowDensity β u t :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht _)

private theorem windowDensity_le_power {β u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    windowDensity β u t ≤ t ^ (-1 - β) := by
  apply mul_le_of_le_one_left (Real.rpow_nonneg ht _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu)

private theorem integrableOn_windowDensity {β u a : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (ha : 0 < a) :
    IntegrableOn (windowDensity β u) (Ioi a) := by
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - β < -1) ha).mono' ?_ ?_
  · unfold windowDensity
    exact ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).measurable.mul
      (by fun_prop)).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => by
      have ht0 : 0 ≤ t := (ha.trans ht).le
      simpa only [Real.norm_of_nonneg (windowDensity_nonneg ht0)] using
        (windowDensity_le_power (β := β) hu ht0))

private theorem windowIntegral_nonneg {β u a : ℝ} {B : Set ℝ} (ha : 0 ≤ a) :
    0 ≤ windowIntegral β u a B :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    indicator_nonneg (fun _ _ => windowDensity_nonneg (ha.trans ht.le)) t

private theorem windowIntegral_mono_freq {β u v a : ℝ} {B D : Set ℝ} (hβ : 0 < β)
    (hu : 0 ≤ u) (huv : u ≤ v) (ha : 0 < a) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hBD : ∀ t ∈ Ioi a, t ∈ B → t ∈ D) :
    windowIntegral β v a B ≤ windowIntegral β u a D := by
  apply setIntegral_mono_on ((integrableOn_windowDensity hβ (hu.trans huv) ha).indicator hB)
    ((integrableOn_windowDensity hβ hu ha).indicator hD) measurableSet_Ioi
  intro t ht
  by_cases htB : t ∈ B
  · rw [indicator_of_mem htB, indicator_of_mem (hBD t ht htB)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr (ha.trans ht).le)))
      (Real.rpow_nonneg (ha.trans ht).le _)
  · rw [indicator_of_notMem htB]
    exact indicator_nonneg (fun _ _ => windowDensity_nonneg (ha.trans ht).le) t

private theorem windowIntegral_scale {β u a c : ℝ} (ha : 0 < a) (hc : 0 < c) (B : Set ℝ) :
    windowIntegral β u (c * a) B =
      c ^ (-β) * windowIntegral β (c * u) a ((fun t : ℝ => c * t) ⁻¹' B) := by
  unfold windowIntegral
  rw [← integral_comp_mul_left_Ioi' (B.indicator (windowDensity β u)) a hc, smul_eq_mul]
  have h (t : ℝ) (ht : t ∈ Ioi a) :
      B.indicator (windowDensity β u) (c * t) =
        c ^ (-1 - β) * ((fun t : ℝ => c * t) ⁻¹' B).indicator (windowDensity β (c * u)) t := by
    by_cases hmem : c * t ∈ B
    · rw [indicator_of_mem hmem, indicator_of_mem (show t ∈ (fun t : ℝ => c * t) ⁻¹' B from hmem)]
      unfold windowDensity
      rw [Real.mul_rpow hc.le (ha.trans ht).le]
      have he : -(c * t) * u = -t * (c * u) := by ring
      rw [he]
      ring
    · rw [indicator_of_notMem hmem, indicator_of_notMem (show t ∉ (fun t : ℝ => c * t) ⁻¹' B from hmem),
        mul_zero]
  have hp : c * c ^ (-1 - β) = c ^ (-β) := by
    rw [mul_comm, ← Real.rpow_add_one hc.ne', show (-1 - β + 1 : ℝ) = -β by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul, ← mul_assoc, hp]

private theorem windowIntegral_zero_freq {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    windowIntegral β 0 (s ^ 2) univ = s ^ (-(2 * β)) / β := by
  unfold windowIntegral windowDensity
  simp only [indicator_univ, mul_zero, Real.exp_zero, one_mul]
  rw [integral_Ioi_rpow_of_lt (by linarith : -1 - β < -1) (by positivity),
    show (-1 - β + 1 : ℝ) = -β by ring, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
  push_cast
  ring_nf

private theorem windowIntegral_upper {β u s : ℝ} {B : Set ℝ} (hβ : 0 < β)
    (hu : 0 ≤ u) (hs : 0 < s) (hB : MeasurableSet B) :
    windowIntegral β u (s ^ 2) B ≤ Real.exp (-(s ^ 2) * u) * (s ^ (-(2 * β)) / β) := by
  have hs2 : 0 < s ^ 2 := by positivity
  rw [← windowIntegral_zero_freq hβ hs]
  unfold windowIntegral
  rw [← integral_const_mul]
  have hzero : (univ : Set ℝ).indicator (windowDensity β 0) = fun t => t ^ (-1 - β) := by
    funext t
    simp only [indicator_univ, windowDensity, mul_zero, Real.exp_zero, one_mul]
  rw [hzero]
  apply setIntegral_mono_on ((integrableOn_windowDensity hβ hu hs2).indicator hB)
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - β < -1) hs2).const_mul _) measurableSet_Ioi
  intro t ht
  have ht0 : 0 ≤ t := (hs2.trans ht).le
  by_cases hmem : t ∈ B
  · rw [indicator_of_mem hmem]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by gcongr; exact ht.le))
      (Real.rpow_nonneg ht0 _)
  · rw [indicator_of_notMem hmem]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0 _)

private theorem windowIntegral_lower_band {β u s r : ℝ} {B : Set ℝ} (hβ : 0 < β)
    (hu : 0 ≤ u) (hr : 0 < r) (hrs : r ≤ s) (hB : MeasurableSet B)
    (hcap : Ioc (r ^ 2) (s ^ 2) ⊆ B) :
    Real.exp (-(s ^ 2) * u) * (r ^ (-(2 * β)) / β - s ^ (-(2 * β)) / β) ≤
      windowIntegral β u (r ^ 2) B - windowIntegral β u (s ^ 2) B := by
  have hs := hr.trans_le hrs
  have hr2 : 0 < r ^ 2 := by positivity
  have hsq : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.le hrs 2
  have hset : Ioi (r ^ 2) \ Ioi (s ^ 2) = Ioc (r ^ 2) (s ^ 2) := by
    ext t
    simp
  have hdiff (v : ℝ) (hv : 0 ≤ v) (D : Set ℝ) (hD : MeasurableSet D) :
      windowIntegral β v (r ^ 2) D - windowIntegral β v (s ^ 2) D =
        ∫ t in Ioc (r ^ 2) (s ^ 2), D.indicator (windowDensity β v) t := by
    unfold windowIntegral
    rw [← setIntegral_sdiff measurableSet_Ioi ((integrableOn_windowDensity hβ hv hr2).indicator hD)
      (Ioi_subset_Ioi hsq), hset]
  rw [← windowIntegral_zero_freq hβ hr, ← windowIntegral_zero_freq hβ hs,
    hdiff 0 le_rfl univ MeasurableSet.univ, hdiff u hu B hB, ← integral_const_mul]
  apply setIntegral_mono_on
    ((((integrableOn_windowDensity hβ le_rfl hr2).indicator MeasurableSet.univ).mono_set
      Ioc_subset_Ioi_self).const_mul _)
    (((integrableOn_windowDensity hβ hu hr2).indicator hB).mono_set Ioc_subset_Ioi_self)
    measurableSet_Ioc
  intro t ht
  rw [indicator_univ, indicator_of_mem (hcap ht)]
  simp only [windowDensity, mul_zero, Real.exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht.2) hu))
    (Real.rpow_nonneg (hr2.trans ht.1).le _)

private def windowSymbolMatrix {N : ℕ} [NeZero N] (F : ℝ → ℝ) :
    Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => torusLaplaceKernel N F (x - y)

private theorem windowSymbolMatrix_sub {N : ℕ} [NeZero N] (F G : ℝ → ℝ) :
    windowSymbolMatrix (N := N) (fun u => F u - G u) = windowSymbolMatrix F - windowSymbolMatrix G := by
  ext x y
  simp only [windowSymbolMatrix, Matrix.sub_apply, torusLaplaceKernel, sub_mul, Finset.sum_sub_distrib,
    mul_sub]

private theorem windowSymbolMatrix_smul {N : ℕ} [NeZero N] (c : ℝ) (F : ℝ → ℝ) :
    windowSymbolMatrix (N := N) (fun u => c * F u) = c • windowSymbolMatrix F := by
  ext x y
  simp only [windowSymbolMatrix, Matrix.smul_apply, smul_eq_mul, torusLaplaceKernel, mul_assoc,
    ← Finset.mul_sum, mul_left_comm]

private theorem window_lapSymbol_nonneg (p : Space) : 0 ≤ lapSymbol p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one (p k)))

private theorem windowSymbolMatrix_nonneg {N : ℕ} [NeZero N] (F : ℝ → ℝ)
    (h : ∀ u, 0 ≤ u → 0 ≤ F u) : 0 ≤ windowSymbolMatrix (N := N) F := by
  have hF := Phi44Eps.Proofs.torusFourier N
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro x y
    change star (torusLaplaceKernel N F (y - x)) = torusLaplaceKernel N F (x - y)
    rw [star_trivial, ← neg_sub]
    exact hF.2.2.2.2.2.1 F _
  · intro f
    simp only [star_trivial, dotProduct, mulVec, windowSymbolMatrix, Finset.mul_sum, ← mul_assoc]
    rw [hF.2.2.2.1]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (h _ (window_lapSymbol_nonneg _)) (sq_nonneg _))

private theorem windowSymbolMatrix_le {N : ℕ} [NeZero N] (F G : ℝ → ℝ)
    (h : ∀ u, 0 ≤ u → F u ≤ G u) :
    windowSymbolMatrix (N := N) F ≤ windowSymbolMatrix G := by
  rw [Matrix.le_iff, ← windowSymbolMatrix_sub, ← Matrix.nonneg_iff_posSemidef]
  exact windowSymbolMatrix_nonneg _ fun u hu => sub_nonneg.mpr (h u hu)

private theorem torusCutKernel_windowSymbol {N : ℕ} [NeZero N] {ε s : ℝ}
    (hβ : 0 < alphaExp ε / 2) (hs : 0 < s) (x : TorusSite N) :
    torusCutKernel N ε s x = torusLaplaceKernel N
      (fun u => subordConst ε * windowIntegral (alphaExp ε / 2) u (s ^ 2) univ) x := by
  let w (k : TorusSite N) (t : ℝ) :=
    windowDensity (alphaExp ε / 2) (lapSymbol (torusMomentum k)) t *
      Real.cos (momentumDot (torusMomentum k) (torusRep x))
  have hterm (k : TorusSite N) : IntegrableOn (w k) (Ioi (s ^ 2)) :=
    (integrableOn_windowDensity hβ (window_lapSymbol_nonneg _) (by positivity)).mul_const _
  have hexpand (t : ℝ) (_ : t ∈ Ioi (s ^ 2)) :
      torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2) = (N : ℝ)⁻¹ ^ 3 * ∑ k, w k t := by
    unfold torusHeatKernel torusLaplaceKernel
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by dsimp [w, windowDensity]; ring
  rw [torusCutKernel, setIntegral_congr_fun measurableSet_Ioi hexpand, integral_const_mul,
    integral_finsetSum Finset.univ (fun k _ => hterm k), torusLaplaceKernel, mul_left_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [w, windowIntegral, indicator_univ, integral_mul_const, mul_assoc]

private theorem obsWindow_symbol (M : ObsModel) {s : ℝ} {R : ℝ≥0∞} (hβ : 0 < M.α / 2)
    (hs : 0 < s) (hR : ENNReal.ofReal s ≤ R) :
    M.window s R = windowSymbolMatrix (fun u => subordConst M.ε *
      windowIntegral (M.α / 2) u (s ^ 2) (windowCap R)) := by
  -- Only nonnegative frequencies enter the kernel.
  have heq (F G : ℝ → ℝ) (h : ∀ u, 0 ≤ u → F u = G u) :
      windowSymbolMatrix (N := M.N) F = windowSymbolMatrix G := by
    ext x y
    unfold windowSymbolMatrix torusLaplaceKernel
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [h _ (window_lapSymbol_nonneg _)]
  have hcut (r : ℝ) (hr : 0 < r) :
      Matrix.circulant (torusCutKernel M.N M.ε r) =
        windowSymbolMatrix (fun u => subordConst M.ε * windowIntegral (M.α / 2) u (r ^ 2) univ) := by
    ext x y
    exact torusCutKernel_windowSymbol hβ hr (x - y)
  by_cases htop : R = ⊤
  · subst R
    change Matrix.circulant (torusCutKernel M.N M.ε s) -
      Matrix.circulant (torusCutKernelTop M.N M.ε ⊤) = _
    rw [torusCutKernelTop, ite_eq_left rfl, windowCap, ite_eq_left rfl]
    convert hcut s hs using 1
    ext x y
    simp
  · have hsR : s ≤ R.toReal := by
      have hh := ENNReal.toReal_mono htop hR
      rwa [ENNReal.toReal_ofReal hs.le] at hh
    change Matrix.circulant (torusCutKernel M.N M.ε s) -
      Matrix.circulant (torusCutKernelTop M.N M.ε R) = _
    rw [torusCutKernelTop, ite_eq_right htop, hcut s hs, hcut R.toReal (hs.trans_le hsR),
      ← windowSymbolMatrix_sub]
    apply heq
    intro u hu
    rw [← mul_sub]
    congr 1
    simp only [windowCap, ite_eq_right htop, windowIntegral, indicator_univ]
    rw [setIntegral_indicator measurableSet_Iic, ← setIntegral_sdiff measurableSet_Ioi
      (integrableOn_windowDensity hβ hu (by positivity))
      (Ioi_subset_Ioi (pow_le_pow_left₀ hs.le hsR 2)), Ioi_sdiff_Ioi, Ioi_inter_Iic]

private theorem subord_mul_window_mass (M : ObsModel) (hβ : 0 < M.α / 2) {s : ℝ} :
    subordConst M.ε * (s ^ (-(2 * (M.α / 2))) / (M.α / 2)) = M.d s := by
  change (M.α / 2) / Real.Gamma (1 - M.α / 2) * (s ^ (-(2 * (M.α / 2))) / (M.α / 2)) =
    s ^ (-M.α) / Real.Gamma (1 - M.α / 2)
  rw [show -(2 * (M.α / 2)) = -M.α by ring]
  rw [mul_comm, div_mul_div_cancel₀ hβ.ne']

/-- All four inequalities of e.obs.elem, including a base at infinite length. -/
public theorem obsWindowBounds : ObsWindowBounds.Stmt := by
  intro M hM s' s R hs' hs's hR
  have hs := hs'.trans hs's
  have hβ : 0 < M.α / 2 := by unfold ObsModel.α alphaExp; linarith [hM.ε_nonneg]
  have hβ1 : M.α / 2 < 1 := by unfold ObsModel.α alphaExp; linarith [hM.ε_le]
  have hc : 0 ≤ subordConst M.ε :=
    div_nonneg hβ.le (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)).le
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  let r := s / Real.exp 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r ≤ s := div_le_self hs.le he.le
  have hR' : ENNReal.ofReal s' ≤ R := (ENNReal.ofReal_le_ofReal hs's.le).trans hR
  have hRr : ENNReal.ofReal r ≤ R := (ENNReal.ofReal_le_ofReal hrs).trans hR
  change _ ∧ _ ∧ _ ∧ _ ≤ M.window r R - M.window s R
  rw [obsWindow_symbol M hβ hs hR, obsWindow_symbol M hβ hs' hR', obsWindow_symbol M hβ hr hRr]
  change _ ∧ _ ≤ (M.d s) • windowSymbolMatrix (fun u => Real.exp (-(s ^ 2) * u)) ∧ _ ∧
    ((Real.exp M.α - 1) * M.d s) • windowSymbolMatrix (fun u => Real.exp (-(s ^ 2) * u)) ≤ _
  rw [← windowSymbolMatrix_smul, ← windowSymbolMatrix_smul, ← windowSymbolMatrix_smul,
    ← windowSymbolMatrix_sub]
  refine ⟨windowSymbolMatrix_nonneg _ (fun u _ => mul_nonneg hc (windowIntegral_nonneg (sq_nonneg s))),
    windowSymbolMatrix_le _ _ (fun u hu => ?_), windowSymbolMatrix_le _ _ (fun u hu => ?_),
    windowSymbolMatrix_le _ _ (fun u hu => ?_)⟩
  · rw [← subord_mul_window_mass M hβ]
    simpa only [mul_assoc, mul_comm (Real.exp _)] using
      mul_le_mul_of_nonneg_left (windowIntegral_upper hβ hu hs (measurableSet_windowCap R)) hc
  · let c := (s / s') ^ 2
    have hc1 : 1 ≤ c := one_le_pow₀ ((le_div_iff₀ hs').2 (by simpa using hs's.le))
    have hc0 : 0 < c := one_pos.trans_le hc1
    have hcut : c * s' ^ 2 = s ^ 2 := by dsimp [c]; field_simp
    have hpow : c ^ (-(M.α / 2)) = (s' / s) ^ M.α := by
      dsimp [c]
      rw [← Real.rpow_natCast (s / s') 2, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [show (2 : ℝ) * -(M.α / 2) = -M.α by ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [← hcut, windowIntegral_scale (by positivity) hc0, hpow]
    have hpre : MeasurableSet ((fun t : ℝ => c * t) ⁻¹' windowCap R) :=
      (measurableSet_windowCap R).preimage (continuous_const.mul continuous_id).measurable
    have hsubset (t : ℝ) (ht : t ∈ Ioi (s' ^ 2))
        (htB : t ∈ (fun t : ℝ => c * t) ⁻¹' windowCap R) : t ∈ windowCap R := by
      change c * t ∈ windowCap R at htB
      have ht0 : 0 ≤ t := (sq_nonneg s').trans (le_of_lt ht)
      exact windowCap_down (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 ht0) htB
    have huv : u ≤ c * u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hu
    have h := windowIntegral_mono_freq hβ hu huv (show 0 < s' ^ 2 by positivity)
      hpre (measurableSet_windowCap R) hsubset
    simpa only [mul_left_comm (subordConst M.ε)] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity) _)) hc
  · have hcap : Ioc (r ^ 2) (s ^ 2) ⊆ windowCap R :=
      fun _ ht => windowCap_down ht.2 (windowCap_for_length hs.le hR)
    have h := windowIntegral_lower_band hβ hu hr hrs (measurableSet_windowCap R) hcap
    have hrpow : r ^ (-(2 * (M.α / 2))) =
        Real.exp M.α * s ^ (-(2 * (M.α / 2))) := by
      dsimp only [r]
      rw [show -(2 * (M.α / 2)) = -M.α by ring,
        Real.div_rpow hs.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
        Real.exp_neg, div_inv_eq_mul, mul_comm]
    rw [hrpow, mul_div_assoc, ← sub_one_mul] at h
    have hh := mul_le_mul_of_nonneg_left h hc
    rw [mul_sub] at hh
    rwa [show subordConst M.ε * (Real.exp (-(s ^ 2) * u) *
        ((Real.exp M.α - 1) * (s ^ (-(2 * (M.α / 2))) / (M.α / 2)))) =
        ((Real.exp M.α - 1) * M.d s) * Real.exp (-(s ^ 2) * u) by
          rw [← subord_mul_window_mass M hβ]; ring] at hh

end Phi44Eps.Proofs
