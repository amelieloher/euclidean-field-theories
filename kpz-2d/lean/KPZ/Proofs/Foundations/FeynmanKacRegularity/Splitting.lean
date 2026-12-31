module

public import KPZ.Proofs.Foundations.FeynmanKacRegularity.Representation
import KPZ.Proofs.Foundations.FeynmanKac.Laws
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities

/-!
# Splitting the normalized Feynman–Kac kernel

Conditioning at the cut time leaves a Gaussian joining configuration
with the free bridge mean and variance (Section 8.2).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZ.Foundations.FeynmanKacRegularity

variable {n : ℕ}

public noncomputable abbrev gaussianLaw (n : ℕ) : Measure (Config n) :=
  Measure.pi fun _ => stdGaussian Plane

/-- The joining configuration at time `s` for a bridge of duration `s+h`. -/
@[expose] public noncomputable def joining (s h : ℝ) (x y g : Config n) : Config n :=
  x + (s / (s + h)) • (y - x) + Real.sqrt (s * h / (s + h)) • g

public theorem joining_eq (s h : ℝ) (hsh : s + h ≠ 0) (x y g : Config n) :
    joining s h x y g = y + (h / (s + h)) • (x - y) + Real.sqrt (s * h / (s + h)) • g := by
  have he : s / (s + h) = 1 - h / (s + h) := by field_simp; ring
  rw [joining, he, sub_smul, one_smul, smul_sub, smul_sub]
  abel

private noncomputable def free (s : ℝ) (x y : Config n) : ℝ :=
  ∏ i, heatKernel s (y i - x i)

private theorem free_pos {s : ℝ} (hs : 0 < s) (x y : Config n) : 0 < free s x y := by
  apply Finset.prod_pos
  intro i _
  unfold heatKernel
  positivity

private theorem ratio_bounded {V : Config n → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) (s : ℝ) (x y : Config n) :
    ‖ratio V s x y‖ ≤ Real.exp (|s| * M) := by
  unfold ratio
  have he (b : Bridges n) : ‖Real.exp (action V s x y b)‖ ≤ Real.exp (|s| * M) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans (norm_action_le hM _ _ _ _)
  have hc : Continuous (fun b => Real.exp (action V s x y b)) :=
    Real.continuous_exp.comp ((continuous_action hV hM).comp
      ((continuous_const (y := ((s, x, y) : FeynmanKac.Params n))).prodMk continuous_id))
  have hi := Integrable.of_bound (μ := bridgeLaw n) hc.aestronglyMeasurable _
    (ae_of_all _ he)
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono hi.norm (integrable_const _) he)

private theorem joining_map {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (x y : Config n) :
    (gaussianLaw n).map (joining s h x y) =
      volume.withDensity (fun z => ENNReal.ofReal (free s x z * free h z y / free (s + h) x y)) := by
  let m := x + (s / (s + h)) • (y - x)
  let v : ℝ≥0 := ⟨s * h / (s + h), by positivity⟩
  have hv : v ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change s * h / (s + h) ≠ 0
    positivity
  let ρ (i : Fin n) (z : Plane) := ENNReal.ofReal (heatKernel (v : ℝ) (z - m i))
  have hρ (i : Fin n) : Measurable (ρ i) := by
    unfold ρ heatKernel
    fun_prop
  have hμ (i : Fin n) := split_gaussian_density (m i) v hv
  have (i : Fin n) : IsProbabilityMeasure ((volume : Measure Plane).withDensity (ρ i)) := by
    rw [← hμ i]
    exact Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.2 inferInstance
  have hm (i : Fin n) : AEMeasurable (fun z : Plane => m i + Real.sqrt v • z)
      (stdGaussian Plane) := by fun_prop
  change (gaussianLaw n).map (fun g i => m i + Real.sqrt v • g i) = _
  refine (Measure.pi_map_pi hm).trans ?_
  simp_rw [hμ]
  rw [KPZ.LocalTest.pi_withDensity _ _ hρ]
  congr 1
  funext z
  have hpos (τ : ℝ) (hτ : 0 < τ) (u : Plane) : 0 ≤ heatKernel τ u := by
    unfold heatKernel
    positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos v (by change 0 < s * h / (s + h); positivity) _)]
  congr 1
  simp only [free, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (split_heat_ratio s h hs hh (x i) (y i) (z i)).symm

public theorem ratio_split {V : Config n → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (x y : Config n) :
    ratio V (s + h) x y = ∫ g,
      ratio V s x (joining s h x y g) * ratio V h (joining s h x y g) y ∂gaussianLaw n := by
  let R (z : Config n) := ratio V s x z * ratio V h z y
  let d (z : Config n) := free s x z * free h z y / free (s + h) x y
  have hcont := continuous_ratio hV hM
  have hR : Continuous R :=
    (hcont.comp (show Continuous (fun z => ((s, x, z) : FeynmanKac.Params n)) by fun_prop)).mul
      (hcont.comp (show Continuous (fun z => ((h, z, y) : FeynmanKac.Params n)) by fun_prop))
  have hJ : Continuous (joining s h x y) := by
    unfold joining
    fun_prop
  have hR₀ (z : Config n) : 0 ≤ R z :=
    mul_nonneg (ratio_factorization hV hM hs x z).1 (ratio_factorization hV hM hh z y).1
  have hd₀ (z : Config n) : 0 ≤ d z := by
    exact div_nonneg (mul_nonneg (free_pos hs _ _).le (free_pos hh _ _).le)
      (free_pos (add_pos hs hh) _ _).le
  have hd : Measurable (fun z => ENNReal.ofReal (d z)) := by
    unfold d free heatKernel
    fun_prop
  have hI : Integrable (fun g => R (joining s h x y g)) (gaussianLaw n) := by
    refine Integrable.of_bound (hR.comp hJ).aestronglyMeasurable
      (Real.exp (|s| * M) * Real.exp (|h| * M)) (ae_of_all _ fun g => ?_)
    simp only [R, norm_mul]
    exact mul_le_mul (ratio_bounded hV hM _ _ _) (ratio_bounded hV hM _ _ _)
      (norm_nonneg _) (Real.exp_pos _).le
  have hsplit := (feynmanKacKernelLaws n V hV.measurable M
    (fun z => by simpa only [Real.norm_eq_abs] using hM z) 0 s h hs hh x y).2
  rw [(ratio_factorization hV hM (add_pos hs hh) x y).2] at hsplit
  change ENNReal.ofReal (free (s + h) x y * ratio V (s + h) x y) = _ at hsplit
  simp_rw [(ratio_factorization hV hM hs x _).2, (ratio_factorization hV hM hh _ y).2] at hsplit
  have he (z : Config n) :
      ENNReal.ofReal (free s x z * ratio V s x z) * ENNReal.ofReal (free h z y * ratio V h z y) =
        ENNReal.ofReal (free (s + h) x y) * (ENNReal.ofReal (d z) * ENNReal.ofReal (R z)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (free_pos hs _ _).le (ratio_factorization hV hM hs _ _).1),
      ← ENNReal.ofReal_mul (hd₀ z), ← ENNReal.ofReal_mul (free_pos (add_pos hs hh) _ _).le]
    congr 1
    unfold d R
    field_simp [(free_pos (add_pos hs hh) x y).ne']
  change ENNReal.ofReal (_ * _) = ∫⁻ z,
    ENNReal.ofReal (free s x z * ratio V s x z) * ENNReal.ofReal (free h z y * ratio V h z y) at hsplit
  simp_rw [he] at hsplit
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (free_pos (add_pos hs hh) _ _).le] at hsplit
  have hfree : ENNReal.ofReal (free (s + h) x y) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (free_pos (add_pos hs hh) x y)).ne'
  have hc := (ENNReal.mul_right_inj hfree ENNReal.ofReal_ne_top).mp hsplit
  change ENNReal.ofReal (ratio V (s + h) x y) = ∫⁻ z,
    ((fun z => ENNReal.ofReal (d z)) * (fun z => ENNReal.ofReal (R z))) z ∂volume at hc
  rw [← lintegral_withDensity_eq_lintegral_mul volume hd hR.measurable.ennreal_ofReal,
    ← joining_map hs hh,
    lintegral_map hR.measurable.ennreal_ofReal hJ.measurable,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun g => hR₀ _)] at hc
  exact (ENNReal.ofReal_eq_ofReal_iff (ratio_factorization hV hM (add_pos hs hh) _ _).1
    (integral_nonneg fun g => hR₀ (joining s h x y g))).mp hc

end KPZ.Foundations.FeynmanKacRegularity
