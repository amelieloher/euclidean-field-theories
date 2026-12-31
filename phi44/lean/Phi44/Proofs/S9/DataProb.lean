module

public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-! Finite-volume normalisation and spin moments for the Gibbs laws of lines 2699–2705. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

private noncomputable def squareSum {I : Type*} [Fintype I] (z : I → ℝ) : ℝ :=
  ∑ i, z i ^ 2

private theorem squareSum_nonneg {I : Type*} [Fintype I] (z : I → ℝ) :
    0 ≤ squareSum z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def QuadraticBound {I : Type*} [Fintype I] (f : (I → ℝ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z, |f z| ≤ c * (1 + squareSum z)

private theorem QuadraticBound.const {I : Type*} [Fintype I] (a : ℝ) :
    QuadraticBound (fun _ : I → ℝ => a) := by
  refine ⟨|a|, abs_nonneg _, fun z => ?_⟩
  have := mul_nonneg (abs_nonneg a) (squareSum_nonneg z)
  linarith

private theorem QuadraticBound.evalSq {I : Type*} [Fintype I] (i : I) :
    QuadraticBound (fun z : I → ℝ => z i ^ 2) := by
  classical
  refine ⟨1, zero_le_one, fun z => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have hi : z i ^ 2 ≤ squareSum z :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  linarith

private theorem QuadraticBound.add {I : Type*} [Fintype I] {f h : (I → ℝ) → ℝ}
    (hf : QuadraticBound f) (hh : QuadraticBound h) :
    QuadraticBound (fun z => f z + h z) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hh⟩ := hh
  refine ⟨a + b, add_nonneg ha hb, fun z => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf z) (hh z))

private theorem QuadraticBound.coeff {I : Type*} [Fintype I] {f : (I → ℝ) → ℝ}
    (hf : QuadraticBound f) (a : ℝ) : QuadraticBound (fun z => a * f z) := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨|a| * c, mul_nonneg (abs_nonneg _) hc, fun z => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)

private theorem QuadraticBound.sub {I : Type*} [Fintype I] {f h : (I → ℝ) → ℝ}
    (hf : QuadraticBound f) (hh : QuadraticBound h) :
    QuadraticBound (fun z => f z - h z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hh.coeff (-1))

private theorem QuadraticBound.sum {I J : Type*} [Fintype I] (s : Finset J)
    {f : J → (I → ℝ) → ℝ} (hf : ∀ j ∈ s, QuadraticBound (f j)) :
    QuadraticBound (fun z => ∑ j ∈ s, f j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (QuadraticBound.const (I := I) 0)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem QuadraticBound.of_square {I : Type*} [Fintype I] {f : (I → ℝ) → ℝ}
    (hf : QuadraticBound (fun z => f z ^ 2)) : QuadraticBound f := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨1 + c, by positivity, fun z => ?_⟩
  have hs : |f z| ≤ 1 + f z ^ 2 := by
    nlinarith only [sq_nonneg (|f z| - 1), sq_abs (f z)]
  have h := hf z
  rw [abs_of_nonneg (sq_nonneg _)] at h
  nlinarith only [hs, h, squareSum_nonneg z]

private theorem QuadraticBound.mul_of_squares {I : Type*} [Fintype I]
    {f h : (I → ℝ) → ℝ} (hf : QuadraticBound (fun z => f z ^ 2))
    (hh : QuadraticBound (fun z => h z ^ 2)) : QuadraticBound (fun z => f z * h z) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hh⟩ := hh
  refine ⟨(c + d) / 2, by positivity, fun z => ?_⟩
  have hfz := hf z
  have hhz := hh z
  rw [abs_of_nonneg (sq_nonneg _)] at hfz hhz
  rw [abs_mul]
  nlinarith only [hfz, hhz, sq_nonneg (|f z| - |h z|), sq_abs (f z), sq_abs (h z)]

private theorem glueSquareBound (U : Finset Site) (η : Field) (x : Site) :
    QuadraticBound (fun z => glue U z η x ^ 2) := by
  by_cases hx : x ∈ U
  · simpa only [glue, dite_eq_left hx] using QuadraticBound.evalSq (⟨x, hx⟩ : U)
  · simpa only [glue, dite_eq_right hx] using (QuadraticBound.const (I := U) (η x ^ 2))

-- Each bond is bounded through the squares of its two endpoints.
private theorem bondBound {I : Type*} [Fintype I] {f h : (I → ℝ) → ℝ}
    (hf : QuadraticBound (fun z => f z ^ 2)) (hh : QuadraticBound (fun z => h z ^ 2))
    (s : ℝ) :
    QuadraticBound (fun z => (h z ^ 2 + f z ^ 2) / 2 - s * f z * h z) := by
  simpa only [div_eq_inv_mul, mul_assoc] using
    ((hh.add hf).coeff (2 : ℝ)⁻¹).sub ((hf.mul_of_squares hh).coeff s)

-- Completing the same square as in Foundations/S7/Bg/Posterior allows any prescribed
-- Gaussian decay rate, so a portion of the decay can pay for all the spin factors.
private theorem gaussianBound {I : Type*} [Fintype I] {g : ℝ} (hg : 0 < g)
    {R H : (I → ℝ) → ℝ} (hR : QuadraticBound R)
    (hH : ∀ z, H z = (∑ i, g / 4 * z i ^ 4) + R z) (a : ℝ) :
    ∃ C : ℝ, ∀ z, -H z ≤ C - a * squareSum z := by
  obtain ⟨c, _, hc⟩ := hR
  let d := (a + c) ^ 2 / g
  refine ⟨(∑ _ : I, d) + c, fun z => ?_⟩
  have hs (i : I) : (a + c) * z i ^ 2 - g / 4 * z i ^ 4 ≤ d := by
    have hq : 0 ≤ g / 4 * (z i ^ 2 - 2 * (a + c) / g) ^ 2 := by positivity
    dsimp [d]
    field_simp [hg.ne'] at hq ⊢
    nlinarith only [hq]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hs i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  change (a + c) * squareSum z - (∑ i, g / 4 * z i ^ 4) ≤ _ at hsum
  rw [hH]
  have hr := (neg_le_neg (hc z)).trans (neg_abs_le (R z))
  nlinarith only [hsum, hr]

private theorem weightedMoment {I J : Type*} [Fintype I] [Fintype J] {g : ℝ} (hg : 0 < g)
    {R H : (I → ℝ) → ℝ} (hR : QuadraticBound R)
    (hH : ∀ z, H z = (∑ i, g / 4 * z i ^ 4) + R z) (hHm : Measurable H)
    (F : J → (I → ℝ) → ℝ) (hFm : ∀ j, Measurable (F j))
    (hF : ∀ j, QuadraticBound (F j)) :
    Integrable (fun z => Real.exp (-H z) * ∏ j, F j z) := by
  classical
  choose c hc hcz using hF
  let m : ℝ := Fintype.card J
  obtain ⟨C, hC⟩ := gaussianBound hg hR hH (m + 1)
  have hgaussian : Integrable (fun z : I → ℝ => Real.exp (-squareSum z)) := by
    simp only [squareSum, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ t => Real.exp (-(t ^ 2)))
      (fun _ => by simpa only [neg_mul, one_mul] using
        (integrable_exp_neg_mul_sq (b := 1) zero_lt_one))
  apply (hgaussian.const_mul ((∏ j, c j) * Real.exp C)).mono'
  · exact (hHm.neg.exp.mul (Finset.measurable_prod _ fun j _ => hFm j)).aestronglyMeasurable
  · filter_upwards [] with z
    have hp : (∏ j, |F j z|) ≤ (∏ j, c j) * Real.exp (m * squareSum z) := by
      calc
        _ ≤ ∏ j, (c j * Real.exp (squareSum z)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
            have he : 1 + squareSum z ≤ Real.exp (squareSum z) := by
              rw [add_comm]
              exact Real.add_one_le_exp _
            exact (hcz j z).trans (mul_le_mul_of_nonneg_left he (hc j))
        _ = _ := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          simp [m, nsmul_eq_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Finset.abs_prod]
    calc
      _ ≤ Real.exp (C - (m + 1) * squareSum z) *
          ((∏ j, c j) * Real.exp (m * squareSum z)) :=
        mul_le_mul (Real.exp_le_exp.mpr (hC z)) hp (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem densityOfBound {I : Type*} [Fintype I] {g : ℝ} (hg : 0 < g)
    {R H : (I → ℝ) → ℝ} (hR : QuadraticBound R)
    (hH : ∀ z, H z = (∑ i, g / 4 * z i ^ 4) + R z) (hHm : Measurable H) :
    HasGibbsDensity H := by
  have hi : Integrable (fun z => Real.exp (-H z)) := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
      weightedMoment hg hR hH hHm (fun _ : Fin 0 => fun _ => 0)
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  exact ⟨hi, integral_exp_pos hi⟩

private noncomputable def localRemainder (D : SiteData Site) (U : Finset Site)
    (η : Field) (z : U → ℝ) : ℝ :=
  ∑ x ∈ U, ((∑ k, (bondEnergy D (glue U z η) x k +
      if x - unitVec k ∈ U then 0 else bondEnergy D (glue U z η) (x - unitVec k) k)) +
    D.mass x / 2 * glue U z η x ^ 2 - D.field x * glue U z η x)

private theorem localRemainder_bound (D : SiteData Site) (U : Finset Site) (η : Field) :
    QuadraticBound (localRemainder D U η) := by
  have hb (x : Site) (k : Fin 4) : QuadraticBound (fun z => bondEnergy D (glue U z η) x k) :=
    bondBound (glueSquareBound U η x) (glueSquareBound U η (x + unitVec k)) (D.bond x k)
  apply QuadraticBound.sum
  intro x _
  refine ((QuadraticBound.sum Finset.univ ?_).add
    ((glueSquareBound U η x).coeff (D.mass x / 2))).sub
      ((glueSquareBound U η x).of_square.coeff (D.field x))
  intro k _
  apply (hb x k).add
  by_cases hk : x - unitVec k ∈ U
  · simpa only [ite_eq_left hk] using (QuadraticBound.const (I := U) 0)
  · simpa only [ite_eq_right hk] using hb (x - unitVec k) k

private theorem localEnergy_split (g : ℝ) (D : SiteData Site) (U : Finset Site) (η : Field)
    (z : U → ℝ) :
    dataLocalEnergy g D U (glue U z η) = (∑ i, g / 4 * z i ^ 4) + localRemainder D U η z := by
  have h : (∑ i : U, g / 4 * z i ^ 4) = ∑ x ∈ U, g / 4 * glue U z η x ^ 4 := by
    calc
      _ = ∑ i : U, g / 4 * glue U z η i ^ 4 :=
        Finset.sum_congr rfl fun i _ => by simp only [glue, dite_eq_left i.property]
      _ = _ := Finset.sum_coe_sort U (fun x => g / 4 * glue U z η x ^ 4)
  rw [h, localRemainder, dataLocalEnergy, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem localEnergy_measurable (g : ℝ) (D : SiteData Site)
    (U : Finset Site) (η : Field) :
    Measurable (fun z : U → ℝ => dataLocalEnergy g D U (glue U z η)) := by
  have he (x : Site) : Measurable fun z : U → ℝ => glue U z η x :=
    (measurable_pi_apply x).comp (measurable_glue U η)
  have hb (x : Site) (k : Fin 4) :
      Measurable fun z : U → ℝ => bondEnergy D (glue U z η) x k := by
    unfold bondEnergy
    exact (((he _).pow_const 2 |>.add ((he _).pow_const 2)).div_const 2).sub
      ((measurable_const.mul (he _)).mul (he _))
  unfold dataLocalEnergy
  apply Finset.measurable_sum
  intro x _
  refine Measurable.sub (Measurable.add (Measurable.add ?_ ?_) ?_) (measurable_const.mul (he x))
  · apply Finset.measurable_sum
    intro k _
    apply (hb x k).add
    by_cases hk : x - unitVec k ∈ U
    · simp only [ite_eq_left hk]
      exact measurable_const
    · simp only [ite_eq_right hk]
      exact hb _ _
  · exact measurable_const.mul ((he x).pow_const 2)
  · exact measurable_const.mul ((he x).pow_const 4)

private theorem localLaw (g : ℝ) (hg : 0 < g) (D : SiteData Site) (U : Finset Site) (η : Field) :
    IsProbabilityMeasure (dataSpecification g D U η) ∧
      ∀ (n : ℕ) (xs : Fin n → Site),
        Integrable (fun φ : Field => ∏ i, φ (xs i)) (dataSpecification g D U η) := by
  let H (z : U → ℝ) := dataLocalEnergy g D U (glue U z η)
  have he (x : Site) : Measurable fun z : U → ℝ => glue U z η x :=
    (measurable_pi_apply x).comp (measurable_glue U η)
  have hH : Measurable H := localEnergy_measurable g D U η
  have hsplit : ∀ z, H z = (∑ i, g / 4 * z i ^ 4) + localRemainder D U η z :=
    localEnergy_split g D U η
  have hR := localRemainder_bound D U η
  obtain ⟨hi, hpos⟩ := densityOfBound hg hR hsplit hH
  let Z := ∫⁻ z, dataWeight g D U η z
  have hZ : Z = ENNReal.ofReal (∫ z, Real.exp (-H z)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ =>
      Real.exp_nonneg _)).symm
  have hZ0 : Z ≠ 0 := by rw [hZ]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hZt : Z ≠ ⊤ := by rw [hZ]; exact ENNReal.ofReal_ne_top
  constructor
  · refine ⟨?_⟩
    rw [dataSpecification, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_glue U η) MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hZ0 hZt
  · intro n xs
    have hm : Measurable (fun φ : Field => ∏ i, φ (xs i)) := by fun_prop
    rw [dataSpecification]
    refine Integrable.smul_measure
      ((integrable_map_measure hm.aestronglyMeasurable (measurable_glue U η).aemeasurable).2 ?_)
      (ENNReal.inv_ne_top.mpr hZ0)
    have hw : Measurable (dataWeight g D U η) := hH.neg.exp.ennreal_ofReal
    rw [integrable_withDensity_iff_integrable_smul' hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change Integrable (fun z => (ENNReal.ofReal (Real.exp (-H z))).toReal •
      ∏ i, glue U z η (xs i))
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
      weightedMoment hg hR hsplit hH (fun i z => glue U z η (xs i))
        (fun i => he (xs i)) (fun i => (glueSquareBound U η (xs i)).of_square)

private noncomputable def torusRemainder (N : ℕ) [NeZero N] (D : SiteData (TorusSite N))
    (z : TorusField N) : ℝ :=
  ∑ x, ((∑ k, ((z (x + unitSite k) ^ 2 + z x ^ 2) / 2 -
      D.bond x k * z x * z (x + unitSite k))) + D.mass x / 2 * z x ^ 2 - D.field x * z x)

private theorem torusRemainder_bound (N : ℕ) [NeZero N] (D : SiteData (TorusSite N)) :
    QuadraticBound (torusRemainder N D) := by
  apply QuadraticBound.sum
  intro x _
  have hx := QuadraticBound.evalSq x
  refine ((QuadraticBound.sum Finset.univ ?_).add
    (hx.coeff (D.mass x / 2))).sub (hx.of_square.coeff (D.field x))
  exact fun k _ => bondBound hx (QuadraticBound.evalSq (x + unitSite k)) (D.bond x k)

private theorem torusEnergy_split (N : ℕ) [NeZero N] (g : ℝ) (D : SiteData (TorusSite N))
    (z : TorusField N) :
    dataTorusEnergy N g D z = (∑ i, g / 4 * z i ^ 4) + torusRemainder N D z := by
  rw [dataTorusEnergy, torusRemainder, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem torusEnergy_measurable (N : ℕ) [NeZero N] (g : ℝ) (D : SiteData (TorusSite N)) :
    Measurable (dataTorusEnergy N g D) := by
  unfold dataTorusEnergy
  fun_prop

private theorem torusDensity (N : ℕ) [NeZero N] (g : ℝ) (hg : 0 < g)
    (D : SiteData (TorusSite N)) : HasGibbsDensity (dataTorusEnergy N g D) :=
  densityOfBound hg (torusRemainder_bound N D) (torusEnergy_split N g D)
    (torusEnergy_measurable N g D)

private theorem torusLaw_moments (N : ℕ) [NeZero N] (g : ℝ) (hg : 0 < g)
    (D : SiteData (TorusSite N)) :
    IsProbabilityMeasure (dataTorusGibbs N g D) ∧
      ∀ (n : ℕ) (xs : Fin n → TorusSite N),
        Integrable (fun φ : TorusField N => ∏ i, φ (xs i)) (dataTorusGibbs N g D) := by
  have hi := (torusDensity N g hg D).1
  refine ⟨isProbabilityMeasure_tilted hi, fun n xs => ?_⟩
  apply (integrable_tilted_iff hi _).2
  exact weightedMoment hg (torusRemainder_bound N D) (torusEnergy_split N g D)
    (torusEnergy_measurable N g D) (fun i z => z (xs i))
    (fun i => measurable_pi_apply (xs i)) (fun i => (QuadraticBound.evalSq (xs i)).of_square)

public theorem dataGibbsIsProbability : DataGibbsIsProbability.Stmt := by
  intro g hg
  refine ⟨localLaw g hg, fun N _ D => torusLaw_moments N g hg D, ?_⟩
  intro N _ mass h
  have hd (b : ℝ) : HasGibbsDensity (torusFieldEnergy N mass g b) := by
    have he : dataTorusEnergy N g (SiteData.uniform mass b) = torusFieldEnergy N mass g b :=
      funext (dataTorusEnergy_uniform N mass g b)
    rw [← he]
    exact torusDensity N g hg _
  refine ⟨hd h, ?_⟩
  have hz : torusFieldEnergy N mass g 0 = gibbsEnergy N mass g :=
    funext fun z => by rw [torusFieldEnergy, zero_mul, sub_zero]
  rw [← hz]
  exact hd 0

end Phi44.Proofs
