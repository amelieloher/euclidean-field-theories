module

public import SigmaModel.Statements.Main
public import SigmaModel.Proofs.FormCalc.Moments.Positive
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Tools.SphereBasics.Box
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Coefficient comparison for even moments, as used in MobTrialValue at L5527–L5529. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialValueTools

private theorem integral_sum_pow_le {Ω I : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : I → Ω → ℝ)
    (hf : ∀ i, Continuous (f i)) (m : ℕ)
    (hpos : ∀ a : Fin m → I, 0 ≤ ∫ q, ∏ j, f (a j) q ∂μ)
    (c : I → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    (∫ q, (∑ i, c i * f i q) ^ m ∂μ) ≤ ∫ q, (∑ i, f i q) ^ m ∂μ := by
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_const_mul]
    apply mul_le_of_le_one_left (hpos a)
    calc
      _ ≤ |∏ j, c (a j)| := le_abs_self _
      _ = ∏ j, |c (a j)| := by rw [Finset.abs_prod]
      _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hc _)
  · intro a _
    exact (continuous_finsetProd _ fun j _ => hf (a j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro a _
    exact (continuous_const.mul (continuous_finsetProd _ fun j _ =>
      hf (a j))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Even absolute moments of a linear combination with coefficients bounded by one
are bounded by those of the unweighted sum, under positivity of coordinate products. -/
theorem real_even_moment_le {Ω I : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : I → Ω → ℝ)
    (hf : ∀ i, Continuous (f i)) (m : ℕ) (hm : 0 < m) (heven : Even m)
    (hpos : ∀ a : Fin m → I, 0 ≤ ∫ q, ∏ j, f (a j) q ∂μ)
    (c : I → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    eLpNorm (fun q => ∑ i, c i * f i q) (m : ℝ≥0∞) μ ≤
      eLpNorm (fun q => ∑ i, f i q) (m : ℝ≥0∞) μ := by
  have h₁ : Continuous (fun q => ∑ i, c i * f i q) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hf i)
  have h₂ : Continuous (fun q => ∑ i, f i q) := continuous_finsetSum _ fun i _ => hf i
  have h₁L := h₁.memLp_of_hasCompactSupport (μ := μ) (p := (m : ℝ≥0∞))
    (HasCompactSupport.of_compactSpace _)
  have h₂L := h₂.memLp_of_hasCompactSupport (μ := μ) (p := (m : ℝ≥0∞))
    (HasCompactSupport.of_compactSpace _)
  apply (ENNReal.toReal_le_toReal h₁L.eLpNorm_ne_top h₂L.eLpNorm_ne_top).mp
  change lpNorm _ _ _ ≤ lpNorm _ _ _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hm.ne') (by simp)
    h₁.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hm.ne') (by simp)
      h₂.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, heven.pow_abs]
  apply Real.rpow_le_rpow _ (integral_sum_pow_le μ f hf m hpos c hc) (by positivity)
  exact integral_nonneg fun q => heven.pow_nonneg _

/-- Products of first coordinates have nonnegative expectations under the full Gibbs law. -/
theorem torus_firstCoord_product_nonneg {R n : ℕ} [NeZero R] (hn : 0 < n)
    {β : ℝ} (hβ : 0 ≤ β) {I : Type*} [Fintype I] (a : I → Site R R) :
    0 ≤ ∫ q : Config (Site R R) n, ∏ j, firstCoord (q (a j) : Amb n)
      ∂torusLaw β R R n := by
  classical
  let c := FormCalc.bondCount (id : Site R R → Site R R)
  let U := FormCalc.pairPotential (n := n) β c (fun _ => 0)
  obtain ⟨d, hd⟩ := (Bg.LawInstances.proof n R R hn β).2
  let k (x : Site R R) (i : Fin n) :=
    if i = ⟨0, hn⟩ then (Finset.univ.filter fun j => a j = x).card else 0
  have hprod (q : Config (Site R R) n) :
      (∏ j, firstCoord (q (a j) : Amb n)) = ∏ x, ∏ i, (q x : Amb n) i ^ k x i := by
    rw [← Finset.prod_fiberwise Finset.univ a (fun j => firstCoord (q (a j) : Amb n))]
    apply Finset.prod_congr rfl
    intro x _
    have he : (∏ i, (q x : Amb n) i ^ k x i) =
        (q x : Amb n) ⟨0, hn⟩ ^ (Finset.univ.filter fun j => a j = x).card := by
      rw [Finset.prod_eq_single ⟨0, hn⟩]
      · simp [k]
      · intro i _ hi
        simp [k, hi]
      · simp
    rw [he, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [firstCoord, hn, hj]
  simp_rw [hprod]
  have heq : torusLaw β R R n = ENNReal.ofReal (Real.exp (-d)) • FormCalc.expLaw U := by
    rw [hd]
    unfold FormCalc.expLaw
    change ((productUnif (Site R R) n).withDensity fun q =>
      ENNReal.ofReal (Real.exp (-(U (ambient q) + d)))) = _
    have he : (fun q : Config (Site R R) n => ENNReal.ofReal (Real.exp (-(U (ambient q) + d)))) =
        ENNReal.ofReal (Real.exp (-d)) • (fun q => ENNReal.ofReal (Real.exp (-U (ambient q)))) := by
      funext q
      rw [show -(U (ambient q) + d) = -d + -U (ambient q) by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    rw [he, withDensity_smul]
    exact ((by unfold U FormCalc.pairPotential ambient; fun_prop :
      Continuous (fun q : Config (Site R R) n => Real.exp (-U (ambient q)))).measurable
      ).ennreal_ofReal
  rw [heq, integral_smul_measure]
  exact mul_nonneg ENNReal.toReal_nonneg
    (FormCalc.MomentsPositive.proof _ n β c hβ
      (fun x y => Tools.bondCount_nonneg id x y) k)

/-- Complex coefficients bounded by a common amplitude cost at most twice that amplitude
in an even absolute moment, provided all real coordinate products have positive means. -/
theorem complex_even_moment_le {Ω I : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : I → Ω → ℝ)
    (hf : ∀ i, Continuous (f i)) (m : ℕ) (hm : 0 < m) (heven : Even m)
    (hpos : ∀ a : Fin m → I, 0 ≤ ∫ q, ∏ j, f (a j) q ∂μ)
    (c : I → ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (hc : ∀ i, ‖c i‖ ≤ δ) :
    eLpNorm (fun q => ∑ i, c i * (f i q : ℂ)) (m : ℝ≥0∞) μ ≤
      ENNReal.ofReal (2 * δ) * eLpNorm (fun q => ∑ i, f i q) (m : ℝ≥0∞) μ := by
  by_cases hz : δ = 0
  · have hc' : ∀ i, c i = 0 := fun i =>
      norm_le_zero_iff.mp (hz ▸ hc i)
    simp [hc', hz]
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
  let p : ℝ≥0∞ := m
  have hp : 1 ≤ p := by
    change (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ m by omega)
  let F (q : Ω) := ∑ i, c i * (f i q : ℂ)
  have hF : Continuous F := by unfold F; fun_prop
  have hr (g : I → ℝ) (hg : ∀ i, |g i| ≤ δ) :
      eLpNorm (fun q => ∑ i, g i * f i q) p μ ≤
        ENNReal.ofReal δ * eLpNorm (fun q => ∑ i, f i q) p μ := by
    have h := real_even_moment_le μ f hf m hm heven hpos (fun i => g i / δ)
      (fun i => by rw [abs_div, abs_of_pos hd, div_le_one hd]; exact hg i)
    have he : (fun q => ∑ i, g i * f i q) =
        δ • (fun q => ∑ i, (g i / δ) * f i q) := by
      funext q
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_right h _
  have hre : Continuous (fun q => F q |>.re) := Complex.continuous_re.comp hF
  have him : Continuous (fun q => F q |>.im) := Complex.continuous_im.comp hF
  calc
    _ ≤ eLpNorm ((fun q => |(F q).re|) + fun q => |(F q).im|) p μ :=
      eLpNorm_mono_real (g := (fun q => |(F q).re|) + fun q => |(F q).im|)
        hF.aestronglyMeasurable (fun q => Complex.norm_le_abs_re_add_abs_im _)
    _ ≤ eLpNorm (fun q => |(F q).re|) p μ + eLpNorm (fun q => |(F q).im|) p μ :=
      eLpNorm_add_le hp
    _ = eLpNorm (fun q => (F q).re) p μ + eLpNorm (fun q => (F q).im) p μ := by
      change eLpNorm (fun q => ‖(F q).re‖) p μ +
        eLpNorm (fun q => ‖(F q).im‖) p μ = _
      rw [eLpNorm_norm _ hre.aestronglyMeasurable, eLpNorm_norm _ him.aestronglyMeasurable]
    _ ≤ _ := by
      have h₁ := hr (fun i => (c i).re) (fun i =>
        (Complex.abs_re_le_norm _).trans (hc i))
      have h₂ := hr (fun i => (c i).im) (fun i =>
        (Complex.abs_im_le_norm _).trans (hc i))
      simp only [F, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] 
      rw [show (fun q => ∑ i, (c i).im * f i q) =
        (fun q => ∑ i, (c i).im * f i q) by rfl, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat, mul_assoc, two_mul]
      exact add_le_add h₁ h₂

end SigmaModel.MobTrialValueTools
