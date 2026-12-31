module

public import Phi44.Statements.S1314.Mobility
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Phi44.Proofs.S1314.Cubic.CubeIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuum momentum integral in Lemma 13.10

The Gaussian integration and Schwinger parameter substitution of paper lines 4865–4872.
-/

open MeasureTheory Set
open scoped ENNReal Real

namespace Phi44.Proofs

private theorem gaussianFour (a : ℝ) (ha : 0 < a) :
    (∫⁻ y : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (Real.exp (-a * ‖y‖ ^ 2))) =
      ENNReal.ofReal ((π / a) ^ 2) := by
  let e := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).lintegral_comp_emb e.measurableEmbedding]
  have hprod (y : Fin 4 → ℝ) :
      Real.exp (-a * ‖e y‖ ^ 2) = ∏ i : Fin 4, Real.exp (-a * (y i) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Real.exp_sum]
    simp [e, Real.norm_eq_abs, sq_abs]
  change (∫⁻ y : Fin 4 → ℝ, ENNReal.ofReal (Real.exp (-a * ‖e y‖ ^ 2))) = _
  simp_rw [hprod]
  have hi : Integrable (fun y : Fin 4 → ℝ => ∏ i : Fin 4, Real.exp (-a * (y i) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin 4) (x : ℝ) => Real.exp (-a * x ^ 2))
      (fun _ => integrable_exp_neg_mul_sq ha)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin 4) (fun x : ℝ => Real.exp (-a * x ^ 2)),
    integral_gaussian, Fintype.card_fin]
  congr 1
  calc
    (√(π / a)) ^ 4 = ((√(π / a)) ^ 2) ^ 2 := by ring
    _ = (π / a) ^ 2 := by rw [Real.sq_sqrt (by positivity)]

private theorem completeSquare (a b : ℝ) (hab : 0 < a + b)
    (y w : EuclideanSpace ℝ (Fin 4)) :
    a * ‖y‖ ^ 2 + b * ‖w - y‖ ^ 2 =
      (a + b) * ‖y - (b / (a + b)) • w‖ ^ 2 + a * b / (a + b) * ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real w y, norm_sub_sq_real y, real_inner_smul_right,
    real_inner_comm y w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hab.ne']
  ring

private theorem gaussianPair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : EuclideanSpace ℝ (Fin 4)) :
    (∫⁻ y : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (Real.exp (-(a * ‖y‖ ^ 2 + b * ‖w - y‖ ^ 2)))) =
      ENNReal.ofReal ((π / (a + b)) ^ 2 * Real.exp (-(a * b / (a + b) * ‖w‖ ^ 2))) := by
  have hab : 0 < a + b := add_pos ha hb
  simp_rw [completeSquare a b hab, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_mul_const _ (by fun_prop)]
  rw [lintegral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
    (fun y => ENNReal.ofReal (Real.exp (-((a + b) * ‖y‖ ^ 2))))]
  simp_rw [← neg_mul (a + b), gaussianFour (a + b) hab]
  rw [← ENNReal.ofReal_mul (by positivity)]

private theorem tripleCoefficient {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    (π / (b + c)) ^ 2 * ((π / (a + b * c / (b + c))) ^ 2 *
      Real.exp (-(a * (b * c / (b + c)) / (a + b * c / (b + c)) * r))) =
      (π ^ 4 / (a * b + a * c + b * c) ^ 2) *
        Real.exp (-(a * b * c / (a * b + a * c + b * c) * r)) := by
  have hbc : 0 < b + c := by positivity
  have habc : 0 < a * b + a * c + b * c := by positivity
  have hsum : a + b * c / (b + c) = (a * b + a * c + b * c) / (b + c) := by
    field_simp
  rw [hsum]
  have hratio : a * (b * c / (b + c)) / ((a * b + a * c + b * c) / (b + c)) =
      a * b * c / (a * b + a * c + b * c) := by
    field_simp
  rw [hratio, ← mul_assoc]
  congr 1
  field_simp

/-- The unnormalized Gaussian integral with the constraint `y₁ + y₂ + y₃ = z`. -/
private theorem lintegralTripleGaussian {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (z : EuclideanSpace ℝ (Fin 4)) :
    (∫⁻ y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), ENNReal.ofReal
      (Real.exp (-(a * ‖y.1‖ ^ 2 + b * ‖y.2‖ ^ 2 + c * ‖z - y.1 - y.2‖ ^ 2)))) =
      ENNReal.ofReal ((π ^ 4 / (a * b + a * c + b * c) ^ 2) *
        Real.exp (-(a * b * c / (a * b + a * c + b * c) * ‖z‖ ^ 2))) := by
  rw [show (volume : Measure (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) =
    volume.prod volume from rfl, lintegral_prod _ (by fun_prop)]
  have hsplit (u v : EuclideanSpace ℝ (Fin 4)) :
      -(a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 + c * ‖z - u - v‖ ^ 2) =
        -(a * ‖u‖ ^ 2) + -(b * ‖v‖ ^ 2 + c * ‖z - u - v‖ ^ 2) := by ring
  have hinner (u : EuclideanSpace ℝ (Fin 4)) :
      (∫⁻ v : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal
        (Real.exp (-(a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 + c * ‖z - u - v‖ ^ 2)))) =
        ENNReal.ofReal (Real.exp (-(a * ‖u‖ ^ 2))) *
          ENNReal.ofReal ((π / (b + c)) ^ 2 * Real.exp (-(b * c / (b + c) * ‖z - u‖ ^ 2))) := by
    simp_rw [hsplit, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_const_mul _ (by fun_prop), gaussianPair hb hc]
  simp_rw [hinner]
  have hrecombine (u : EuclideanSpace ℝ (Fin 4)) :
      ENNReal.ofReal (Real.exp (-(a * ‖u‖ ^ 2))) *
        ENNReal.ofReal ((π / (b + c)) ^ 2 * Real.exp (-(b * c / (b + c) * ‖z - u‖ ^ 2))) =
      ENNReal.ofReal ((π / (b + c)) ^ 2) *
        ENNReal.ofReal (Real.exp (-(a * ‖u‖ ^ 2 + b * c / (b + c) * ‖z - u‖ ^ 2))) := by
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  -- Apply the same two-factor Gaussian integral to the remaining momentum.
  simp_rw [hrecombine]
  rw [lintegral_const_mul _ (by fun_prop), gaussianPair ha (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _), tripleCoefficient ha hb hc]

private noncomputable def reciprocalJacobian (d x : ℝ) : ℝ≥0∞ := ENNReal.ofReal |d / x ^ 2|

@[fun_prop] private theorem measurableJacobian (d : ℝ) : Measurable (reciprocalJacobian d) := by
  unfold reciprocalJacobian
  fun_prop

private theorem reciprocalImage {d : ℝ} (hd : 0 < d) :
    (fun x : ℝ => d / x) '' Ioo 0 1 = Ioi d := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (lt_div_iff₀ hy.1).2 (by simpa using mul_lt_mul_of_pos_left hy.2 hd)
  · intro hx
    have hx' : d < x := hx
    have hp : 0 < x := hd.trans hx'
    exact ⟨d / x, ⟨div_pos hd hp, (div_lt_one hp).2 hx'⟩, by field_simp⟩

private theorem reciprocalMap {d : ℝ} (hd : 0 < d) :
    Measure.map (fun x : ℝ => d / x)
        ((volume.restrict (Ioo 0 1)).withDensity (reciprocalJacobian d)) =
      volume.restrict (Ioi d) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (measurableJacobian d)
    (by fun_prop)]
  have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun y : ℝ => d / y) (-(d / x ^ 2)) (Ioo 0 1) x := by
    simpa only [div_eq_mul_inv, mul_neg] using
      ((hasDerivAt_inv hx.1.ne').const_mul d).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => d / x) (Ioo 0 1) := by
    intro x hx y hy heq
    have h := (div_eq_div_iff hx.1.ne' hy.1.ne').1 heq
    exact (mul_left_cancel₀ hd.ne' h).symm
  rw [← reciprocalImage hd, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [reciprocalJacobian]

private theorem restrictTriple (s : Set ℝ) :
    (volume : Measure (ℝ × (ℝ × ℝ))).restrict (s ×ˢ (s ×ˢ s)) =
      (volume.restrict s).prod ((volume.restrict s).prod (volume.restrict s)) := by
  change (volume.prod (volume.prod volume)).restrict _ = _
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]

private theorem reciprocalTripleSubstitution {d : ℝ} (hd : 0 < d)
    {g : ℝ × (ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a in Ioi d ×ˢ (Ioi d ×ˢ Ioi d), g a) =
      ∫⁻ x in Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1),
        (reciprocalJacobian d x.1 * (reciprocalJacobian d x.2.1 * reciprocalJacobian d x.2.2)) *
          g (d / x.1, d / x.2.1, d / x.2.2) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let ν := μ.withDensity (reciprocalJacobian d)
  let f (x : ℝ) := d / x
  have hf : Measurable f := by unfold f; fun_prop
  have hpair := Measure.map_prod_map ν ν hf hf
  have htriple := Measure.map_prod_map ν (ν.prod ν) hf (hf.prodMap hf)
  simp only [restrictTriple]
  -- Use the one-dimensional measure substitution on each factor.
  change (∫⁻ a, g a ∂(volume.restrict (Ioi d)).prod
      ((volume.restrict (Ioi d)).prod (volume.restrict (Ioi d)))) =
    ∫⁻ x, _ ∂μ.prod (μ.prod μ)
  rw [← reciprocalMap hd]
  change (∫⁻ a, g a ∂(Measure.map f ν).prod ((Measure.map f ν).prod (Measure.map f ν))) = _
  rw [hpair, htriple, lintegral_map hg (hf.prodMap (hf.prodMap hf))]
  change (∫⁻ x, g (d / x.1, d / x.2.1, d / x.2.2) ∂
      (μ.withDensity (reciprocalJacobian d)).prod
        ((μ.withDensity (reciprocalJacobian d)).prod (μ.withDensity (reciprocalJacobian d)))) = _
  rw [prod_withDensity (measurableJacobian d) (measurableJacobian d)]
  rw [prod_withDensity (measurableJacobian d) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

private theorem reciprocalAlgebra {d u v w : ℝ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (r : ℝ) :
    (d / u ^ 2 * (d / v ^ 2 * (d / w ^ 2))) *
        (Real.exp (-((d / u) * (d / v) * (d / w) /
          (d / u * (d / v) + d / u * (d / w) + d / v * (d / w)) * r)) /
          (d / u * (d / v) + d / u * (d / w) + d / v * (d / w)) ^ 2) =
      (1 / d) * (Real.exp (-d * r / (u + v + w)) / (u + v + w) ^ 2) := by
  have hs : 0 < u + v + w := by positivity
  have hJ : d / u * (d / v) + d / u * (d / w) + d / v * (d / w) =
      d ^ 2 * (u + v + w) / (u * v * w) := by
    field_simp
    ring
  have hratio : (d / u) * (d / v) * (d / w) / (d ^ 2 * (u + v + w) / (u * v * w)) =
      d / (u + v + w) := by field_simp
  rw [hJ, hratio, show -(d / (u + v + w) * r) = -d * r / (u + v + w) by ring]
  field_simp

/-- Reciprocal substitution in the Schwinger parameter integral. -/
private theorem lintegralSchwingerParameters {d : ℝ} (hd : 0 < d) (r : ℝ) :
    (∫⁻ a : ℝ × (ℝ × ℝ) in Ioi d ×ˢ (Ioi d ×ˢ Ioi d),
      ENNReal.ofReal (Real.exp (-(a.1 * a.2.1 * a.2.2 /
        (a.1 * a.2.1 + a.1 * a.2.2 + a.2.1 * a.2.2) * r)) /
          (a.1 * a.2.1 + a.1 * a.2.2 + a.2.1 * a.2.2) ^ 2)) =
      ENNReal.ofReal (1 / d) *
        ∫⁻ x : ℝ × (ℝ × ℝ) in Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1),
          ENNReal.ofReal (Real.exp (-d * r / (x.1 + x.2.1 + x.2.2)) /
            (x.1 + x.2.1 + x.2.2) ^ 2) := by
  rw [reciprocalTripleSubstitution hd (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  rw [restrictTriple (Icc 0 1)]
  simp only [← restrict_Ioo_eq_restrict_Icc (μ := (volume : Measure ℝ)), ← restrictTriple]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    (μ := (volume : Measure (ℝ × (ℝ × ℝ))))] with x hx
  obtain ⟨hx₁, hx₂, hx₃⟩ := hx
  have hnonneg (u : ℝ) : 0 ≤ d / u ^ 2 := div_nonneg hd.le (sq_nonneg u)
  simp only [reciprocalJacobian, abs_of_nonneg (hnonneg _),
    ← ENNReal.ofReal_mul (hnonneg _),
    ← ENNReal.ofReal_mul (show 0 ≤ d / x.1 ^ 2 * (d / x.2.1 ^ 2 * (d / x.2.2 ^ 2)) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 1 / d by positivity)]
  rw [reciprocalAlgebra hd hx₁.1 hx₂.1 hx₃.1]

private abbrev MomentumPair := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)

private noncomputable def momentumKernel (A d : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (y : MomentumPair) : ℝ :=
  Real.exp (-d * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 + ‖z - y.1 - y.2‖ ^ 2)) /
    ((A * ‖y.1‖ ^ 2) * (A * ‖y.2‖ ^ 2) * (A * ‖z - y.1 - y.2‖ ^ 2))

private noncomputable def parameterKernel (d r : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.exp (-d * r / (x.1 + x.2.1 + x.2.2)) / (x.1 + x.2.1 + x.2.2) ^ 2

private noncomputable def parameterGaussian (z : EuclideanSpace ℝ (Fin 4))
    (y : MomentumPair) (a : ℝ × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.exp (-(a.1 * ‖y.1‖ ^ 2 + a.2.1 * ‖y.2‖ ^ 2 + a.2.2 * ‖z - y.1 - y.2‖ ^ 2)))

private theorem lintegralSchwinger (d : ℝ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ a : ℝ in Ioi d, ENNReal.ofReal (Real.exp (-(a * p)))) =
      ENNReal.ofReal (Real.exp (-d * p) / p) := by
  simp_rw [mul_comm _ p, ← neg_mul p]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) d)
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
    integral_exp_mul_Ioi (neg_neg_of_pos hp) d, neg_div_neg_eq, neg_mul, mul_neg]

private theorem lintegralSchwingerAt (d : ℝ) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (∫⁻ a : ℝ × (ℝ × ℝ) in Ioi d ×ˢ (Ioi d ×ˢ Ioi d),
      ENNReal.ofReal (Real.exp (-(a.1 * p + a.2.1 * q + a.2.2 * r)))) =
      ENNReal.ofReal (Real.exp (-d * (p + q + r)) / (p * q * r)) := by
  have hexp (a : ℝ × (ℝ × ℝ)) :
      ENNReal.ofReal (Real.exp (-(a.1 * p + a.2.1 * q + a.2.2 * r))) =
        ENNReal.ofReal (Real.exp (-(a.1 * p))) *
          (ENNReal.ofReal (Real.exp (-(a.2.1 * q))) * ENNReal.ofReal (Real.exp (-(a.2.2 * r)))) := by
    rw [show -(a.1 * p + a.2.1 * q + a.2.2 * r) =
          -(a.1 * p) + (-(a.2.1 * q) + -(a.2.2 * r)) by ring]
    simp only [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [hexp]
  change (∫⁻ a, _ ∂(volume.prod (volume.prod volume)).restrict (Ioi d ×ˢ (Ioi d ×ˢ Ioi d))) = _
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * p))))
      (g := fun a : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-(a.1 * q))) * ENNReal.ofReal (Real.exp (-(a.2 * r))))
      (by fun_prop) (by fun_prop),
    lintegral_prod_mul (f := fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * q))))
      (g := fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * r)))) (by fun_prop) (by fun_prop),
    lintegralSchwinger d hp, lintegralSchwinger d hq, lintegralSchwinger d hr,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -d * (p + q + r) = (-d * p) + ((-d * q) + (-d * r)) by ring]
  simp only [Real.exp_add]
  ring

private theorem aeTripleNonzero (z : EuclideanSpace ℝ (Fin 4)) :
    ∀ᵐ y : MomentumPair ∂volume, y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ z - y.1 - y.2 ≠ 0 := by
  change ∀ᵐ y ∂volume.prod volume, y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ z - y.1 - y.2 ≠ 0
  have hset : MeasurableSet {y : MomentumPair | y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ z - y.1 - y.2 ≠ 0} := by
    exact ((measurableSet_singleton 0).preimage measurable_fst).compl.inter
      (((measurableSet_singleton 0).preimage measurable_snd).compl.inter
        ((measurableSet_singleton 0).preimage (by fun_prop)).compl)
  refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
  filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin 4))] with u hu
  filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin 4)), Measure.ae_ne volume (z - u)]
    with v hv hv'
  exact ⟨hu, hv, fun he => hv' (sub_eq_zero.mp he).symm⟩

private theorem schwingerExpansion {A : ℝ} (hA : 0 < A) (d : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    (∫⁻ y : MomentumPair, ENNReal.ofReal (momentumKernel A d z y)) =
      ENNReal.ofReal (1 / A ^ 3) *
        ∫⁻ a : ℝ × (ℝ × ℝ) in Ioi d ×ˢ (Ioi d ×ˢ Ioi d), ∫⁻ y : MomentumPair,
          parameterGaussian z y a := by
  let ν : Measure (ℝ × (ℝ × ℝ)) := volume.restrict (Ioi d ×ˢ (Ioi d ×ˢ Ioi d))
  have hm : Measurable (Function.uncurry (parameterGaussian z)) := by
    unfold Function.uncurry parameterGaussian
    fun_prop
  have hInt : Measurable (fun y : MomentumPair => ∫⁻ a, parameterGaussian z y a ∂ν) :=
    hm.lintegral_prod_right
  rw [← lintegral_lintegral_swap (μ := volume) (ν := ν) (f := parameterGaussian z) hm.aemeasurable,
    ← lintegral_const_mul _ hInt]
  apply lintegral_congr_ae
  filter_upwards [aeTripleNonzero z] with y hy
  obtain ⟨h₁, h₂, h₃⟩ := hy
  have hn₁ : 0 < ‖y.1‖ ^ 2 := pow_pos (norm_pos_iff.mpr h₁) 2
  have hn₂ : 0 < ‖y.2‖ ^ 2 := pow_pos (norm_pos_iff.mpr h₂) 2
  have hn₃ : 0 < ‖z - y.1 - y.2‖ ^ 2 := pow_pos (norm_pos_iff.mpr h₃) 2
  dsimp only [parameterGaussian, momentumKernel, Pi.mul_apply]
  rw [lintegralSchwingerAt d hn₁ hn₂ hn₃, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem integratedGaussianParameters {d : ℝ} (hd : 0 < d)
    (z : EuclideanSpace ℝ (Fin 4)) :
    (∫⁻ a : ℝ × (ℝ × ℝ) in Ioi d ×ˢ (Ioi d ×ˢ Ioi d), ∫⁻ y : MomentumPair,
      parameterGaussian z y a) =
      ENNReal.ofReal (π ^ 4) * ENNReal.ofReal (1 / d) *
        ∫⁻ x : ℝ × (ℝ × ℝ) in Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1),
          ENNReal.ofReal (parameterKernel d (‖z‖ ^ 2) x) := by
  let g (a : ℝ × (ℝ × ℝ)) :=
    ENNReal.ofReal (Real.exp (-(a.1 * a.2.1 * a.2.2 /
      (a.1 * a.2.1 + a.1 * a.2.2 + a.2.1 * a.2.2) * ‖z‖ ^ 2)) /
        (a.1 * a.2.1 + a.1 * a.2.2 + a.2.1 * a.2.2) ^ 2)
  have hg : Measurable g := by unfold g; fun_prop
  have hsub : (∫⁻ a in Ioi d ×ˢ (Ioi d ×ˢ Ioi d), g a) =
      ENNReal.ofReal (1 / d) *
        ∫⁻ x in Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1), ENNReal.ofReal (parameterKernel d (‖z‖ ^ 2) x) :=
    lintegralSchwingerParameters hd (‖z‖ ^ 2)
  rw [mul_assoc, ← hsub]
  rw [← lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
    (μ := (volume : Measure (ℝ × (ℝ × ℝ))))] with a ha
  obtain ⟨h₁, h₂, h₃⟩ := ha
  unfold parameterGaussian g
  rw [lintegralTripleGaussian (hd.trans h₁) (hd.trans h₂) (hd.trans h₃),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem laplace_weight {a : ℝ} (ha : 0 < a) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t * Real.exp (-(a * t)))) =
      ENNReal.ofReal (1 / a ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-(a * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos ha)
  have heq : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 ≤ t * Real.exp (-(a * t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg ht.le (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint heq]
  congr 1
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
  have hgamma : Real.Gamma 2 = 1 := by simp
  norm_num [hgamma, Real.rpow_two, one_div, inv_pow] at h ⊢
  exact h

private theorem lintegral_cube :
    (∫⁻ x : ℝ × (ℝ × ℝ) in Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1),
      ENNReal.ofReal (1 / (x.1 + x.2.1 + x.2.2) ^ 2)) =
      ENNReal.ofReal (3 * Real.log (4 / 3)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let k := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (μ.prod (Measure.pi fun _ : Fin 2 => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hk : MeasurePreserving k (μ.prod (Measure.pi fun _ : Fin 2 => μ)) (μ.prod (μ.prod μ)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)
  let f (x : Fin 3 → ℝ) : ℝ := (∑ i, x i)⁻¹ ^ 2
  have hμ : (volume : Measure (Fin 3 → ℝ)).restrict (Set.pi univ (fun _ => Icc 0 1)) =
      Measure.pi (fun _ => μ) := Measure.restrict_pi_pi (μ := fun _ => volume) _
  have hev : (∫ x, f x ∂Measure.pi (fun _ => μ)) = 3 * Real.log (4 / 3) := by
    rw [← hμ]
    exact integral_unitCube_kernel
  have hf : Integrable f (Measure.pi (fun _ => μ)) := by
    by_contra hn
    rw [integral_undef hn] at hev
    exact (mul_pos (by norm_num) (Real.log_pos (by norm_num))).ne' hev.symm
  rw [restrictTriple]
  change (∫⁻ x, ENNReal.ofReal (1 / (x.1 + x.2.1 + x.2.2) ^ 2) ∂μ.prod (μ.prod μ)) = _
  rw [← (hk.comp he).lintegral_comp (by fun_prop)]
  have heval (x : Fin 3 → ℝ) : (k (e x)).1 + (k (e x)).2.1 + (k (e x)).2.2 =
      ∑ i, x i := by
    simp [e, k, Fin.sum_univ_three]
    rfl
  change (∫⁻ x, ENNReal.ofReal (1 / ((k (e x)).1 + (k (e x)).2.1 + (k (e x)).2.2) ^ 2)
    ∂Measure.pi (fun _ => μ)) = _
  simp_rw [heval, one_div, ← inv_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun _ => sq_nonneg _), hev]

private noncomputable def momentumQuadratic (q : MomentumPair) : ℝ :=
  ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2

private noncomputable def momentumProduct (q : MomentumPair) : ℝ :=
  ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 * ‖q.1 + q.2‖ ^ 2

private theorem gaussian_rate {t : ℝ} (ht : 0 < t) :
    (∫⁻ q : MomentumPair, ENNReal.ofReal (Real.exp (-t * momentumQuadratic q) /
        momentumProduct q)) = ENNReal.ofReal (Real.pi ^ 4 / t * (3 * Real.log (4 / 3))) := by
  have h := (schwingerExpansion (A := 1) one_pos t 0).trans
    (congrArg (fun x => ENNReal.ofReal (1 / (1 : ℝ) ^ 3) * x)
      (integratedGaussianParameters ht 0))
  simp only [momentumKernel, zero_sub,
    one_pow, one_mul, div_one, ENNReal.ofReal_one, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div, Real.exp_zero, parameterKernel, lintegral_cube] at h
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
  simpa only [momentumQuadratic, momentumProduct, sub_eq_add_neg, ← neg_add, norm_neg, div_eq_mul_inv,
    one_mul, mul_assoc] using h

private noncomputable def rateKernel (q : MomentumPair) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t * Real.exp (-t) * (Real.exp (-t * momentumQuadratic q) / momentumProduct q))

private theorem lintegral_momentum :
    (∫⁻ q : MomentumPair, ENNReal.ofReal (1 / (momentumProduct q * (1 + momentumQuadratic q) ^ 2))) =
      ENNReal.ofReal (Real.pi ^ 4 * (3 * Real.log (4 / 3))) := by
  have hmeas : Measurable (Function.uncurry rateKernel) := by
    unfold Function.uncurry rateKernel momentumQuadratic momentumProduct
    fun_prop
  calc
    _ = ∫⁻ q : MomentumPair, ∫⁻ t : ℝ in Ioi 0, rateKernel q t := by
      apply lintegral_congr
      intro q
      have hpos : 0 < 1 + momentumQuadratic q := by unfold momentumQuadratic; positivity
      have h (t : ℝ) : rateKernel q t =
          ENNReal.ofReal (1 / momentumProduct q) *
            ENNReal.ofReal (t * Real.exp (-((1 + momentumQuadratic q) * t))) := by
        unfold rateKernel
        rw [← ENNReal.ofReal_mul (by unfold momentumProduct; positivity)]
        congr 1
        rw [show -((1 + momentumQuadratic q) * t) = -t + (-t * momentumQuadratic q) by ring,
          Real.exp_add]
        ring
      simp_rw [h]
      rw [lintegral_const_mul _ (by fun_prop), laplace_weight hpos,
        ← ENNReal.ofReal_mul (by unfold momentumProduct; positivity)]
      congr 1
      simp only [one_div, mul_inv_rev, mul_comm]
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ q : MomentumPair, rateKernel q t :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ENNReal.ofReal (Real.pi ^ 4 * (3 * Real.log (4 / 3))) := by
      calc
        _ = ∫⁻ t : ℝ in Ioi 0,
            ENNReal.ofReal (Real.pi ^ 4 * (3 * Real.log (4 / 3))) *
              ENNReal.ofReal (Real.exp (-t)) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht' : 0 < t := ht
          have h (q : MomentumPair) : rateKernel q t =
              ENNReal.ofReal (t * Real.exp (-t)) *
                ENNReal.ofReal (Real.exp (-t * momentumQuadratic q) / momentumProduct q) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            rfl
          simp_rw [h]
          rw [lintegral_const_mul _ (by unfold momentumQuadratic momentumProduct; fun_prop),
            gaussian_rate ht', ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop),
            ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
              (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
            integral_exp_neg_Ioi_zero, ENNReal.ofReal_one, mul_one]

/-- The continuum momentum integral in Lemma 13.10, paper lines 4865–4867. -/
public theorem cubic_momentum_integral :
    let K := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      1 / (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 *
        (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2) ^ 2)
    Integrable K volume ∧ (6 / (2 * Real.pi) ^ 8) * (∫ q, K q) = cubicIntegral := by
  let K (q : MomentumPair) := 1 / (momentumProduct q * (1 + momentumQuadratic q) ^ 2)
  have heq (q : MomentumPair) : 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ‖q.1 + q.2‖ ^ 2 =
      1 + momentumQuadratic q := by unfold momentumQuadratic; ring
  simp_rw [heq]
  change Integrable K volume ∧ (6 / (2 * Real.pi) ^ 8) * (∫ q, K q) = cubicIntegral
  have hpos : ∀ q, 0 ≤ K q := by intro q; unfold K momentumProduct momentumQuadratic; positivity
  have hmeas : Measurable K := by unfold K momentumProduct momentumQuadratic; fun_prop
  have hl := lintegral_momentum
  change (∫⁻ q, ENNReal.ofReal (K q)) = _ at hl
  have hK := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hpos)).1 (hl ▸ ENNReal.ofReal_ne_top)
  refine ⟨hK, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hK (Filter.Eventually.of_forall hpos)] at hl
  rw [(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hpos)
    (by have := Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num); positivity)).mp hl, cubicIntegral]
  field_simp [Real.pi_ne_zero]
  ring

end Phi44.Proofs
