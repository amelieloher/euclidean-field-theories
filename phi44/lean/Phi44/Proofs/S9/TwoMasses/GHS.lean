module

public import Phi44.Proofs.S9.TwoMasses.Pressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! The use of the third-cumulant inequality in Step 1 of Proposition 9.3. -/

open Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace Phi44.Proofs

private theorem cumulant_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Fin 3 → Ω → ℝ) :
    jointCumulant μ F =
      (∫ x, F 0 x * F 1 x * F 2 x ∂μ) -
      (∫ x, F 0 x * F 1 x ∂μ) * (∫ x, F 2 x ∂μ) -
      (∫ x, F 0 x * F 2 x ∂μ) * (∫ x, F 1 x ∂μ) -
      (∫ x, F 1 x * F 2 x ∂μ) * (∫ x, F 0 x ∂μ) +
      2 * (∫ x, F 0 x ∂μ) * (∫ x, F 1 x ∂μ) * (∫ x, F 2 x ∂μ) := by
  let L : Finset (Finpartition (univ : Finset (Fin 3))) := univ
  let P (blocks : Finset (Finset (Fin 3))) : ℝ :=
    (-1 : ℝ) ^ (blocks.card - 1) * (blocks.card - 1).factorial *
      ∏ B ∈ blocks, ∫ x, ∏ i ∈ B, F i x ∂μ
  have hL : L.image Finpartition.parts =
      {{univ}, {{0, 1}, {2}}, {{0, 2}, {1}}, {{1, 2}, {0}}, {{0}, {1}, {2}}} := by
    decide +kernel
  change (∑ A ∈ L, P A.parts) = _
  rw [← sum_image (f := P) (fun _ _ _ _ h => Finpartition.ext h), hL]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hA : ({univ} : Finset (Finset (Fin 3))) ∉
      ({{{0, 1}, {2}}, {{0, 2}, {1}}, {{1, 2}, {0}}, {{0}, {1}, {2}}} :
        Finset (Finset (Finset (Fin 3)))) := by decide
  have hB : ({{0, 1}, {2}} : Finset (Finset (Fin 3))) ∉
      ({{{0, 2}, {1}}, {{1, 2}, {0}}, {{0}, {1}, {2}}} :
        Finset (Finset (Finset (Fin 3)))) := by decide
  have hC : ({{0, 2}, {1}} : Finset (Finset (Fin 3))) ∉
      ({{{1, 2}, {0}}, {{0}, {1}, {2}}} : Finset (Finset (Finset (Fin 3)))) := by decide
  have hD : ({{1, 2}, {0}} : Finset (Finset (Fin 3))) ≠ {{0}, {1}, {2}} := by decide
  have hE : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide
  have hF : ({0, 2} : Finset (Fin 3)) ≠ {1} := by decide
  have hG : ({1, 2} : Finset (Fin 3)) ≠ {0} := by decide
  have hH : ({0} : Finset (Fin 3)) ∉ ({{1}, {2}} : Finset (Finset (Fin 3))) := by decide
  have hI : ({1} : Finset (Fin 3)) ≠ {2} := by decide
  rw [sum_insert hA, sum_insert hB, sum_insert hC, sum_pair hD]
  simp only [P, card_singleton, prod_singleton, Fin.prod_univ_three, card_pair hE, card_pair hF,
    card_pair hG, card_insert_of_notMem hH, card_pair hI, prod_pair hE, prod_pair hF, prod_pair hG,
    prod_insert hH, prod_pair hI, prod_pair h01, prod_pair h02, prod_pair h12]
  norm_num [card_pair h01, card_pair h02, card_pair h12]
  ring

private theorem spinSum_cumulant_nonpos
    (hd : DataGibbsIsProbability.Stmt) (hGHS : GHSInequality.Stmt)
    {N : ℕ} [NeZero N] {g : ℝ} (hg : 0 < g) (mass h : ℝ) (hh : 0 ≤ h) :
    jointCumulant (torusGibbsField N mass g h) (fun _ : Fin 3 => twoMassesSpinSum) ≤ 0 := by
  classical
  let μ := torusGibbsField N mass g h
  let S := twoMassesSpinSum (N := N)
  let a (i : TorusSite N) := ∫ φ, φ i ∂μ
  let d (i j : TorusSite N) := ∫ φ, φ i * φ j ∂μ
  let e (i j k : TorusSite N) := ∫ φ, φ i * φ j * φ k ∂μ
  have hm := ((hd g hg).2.1 N (SiteData.uniform mass h)).2
  have hI₁ (i : TorusSite N) : Integrable (fun φ => φ i) μ := by
    simpa only [μ, dataTorusGibbs, dataTorusEnergy_uniform, torusGibbsField, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] using hm 1 ![i]
  have hI₂ (i j : TorusSite N) : Integrable (fun φ => φ i * φ j) μ := by
    simpa only [μ, dataTorusGibbs, dataTorusEnergy_uniform, torusGibbsField, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons] using hm 2 ![i, j]
  have hI₃ (i j k : TorusSite N) : Integrable (fun φ => φ i * φ j * φ k) μ := by
    simpa only [μ, dataTorusGibbs, dataTorusEnergy_uniform, torusGibbsField, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hm 3 ![i, j, k]
  have h₁ : ∫ φ, S φ ∂μ = ∑ i, a i := integral_finsetSum _ (fun i _ => hI₁ i)
  have h₂ : (∫ φ, S φ * S φ ∂μ) = ∑ i, ∑ j, d i j := by
    simp_rw [S, twoMassesSpinSum, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI₂ i j)]
    exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hI₂ i j
  have h₃ : (∫ φ, S φ * S φ * S φ ∂μ) = ∑ i, ∑ j, ∑ k, e i j k := by
    simp_rw [S, twoMassesSpinSum, Finset.sum_mul_sum, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun j _ => hI₃ i j k)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun j _ => hI₃ i j k)]
    have he (k : TorusSite N) : (∫ φ, ∑ j, φ i * φ j * φ k ∂μ) = ∑ j, e i j k :=
      integral_finsetSum _ fun j _ => hI₃ i j k
    simp_rw [he]
    exact sum_comm
  have hA : (∑ i, ∑ j, ∑ k, d i j * a k) = (∑ i, ∑ j, d i j) * ∑ k, a k := by
    simp_rw [← mul_sum, ← sum_mul]
  have hB : (∑ i, ∑ j, ∑ k, d i k * a j) = (∑ i, ∑ j, d i j) * ∑ k, a k := by
    simp_rw [← sum_mul, ← mul_sum]
    rw [← sum_mul]
  have hC : (∑ i, ∑ j, ∑ k, d j k * a i) = (∑ i, ∑ j, d i j) * ∑ k, a k := by
    simp_rw [← sum_mul, ← mul_sum]
  have hE : (∑ i, ∑ j, ∑ k, 2 * a i * a j * a k) = 2 * (∑ i, a i) * (∑ j, a j) * ∑ k, a k := by
    calc
      _ = (∑ i, ∑ j, 2 * a i * a j) * ∑ k, a k := by
        simp_rw [← mul_sum, ← sum_mul]
        rw [← Fintype.sum_mul_sum]
      _ = _ := by rw [← Fintype.sum_mul_sum (fun i => 2 * a i) a, ← mul_sum univ a 2]
  have hneg : ∀ i j k, e i j k - d i j * a k - d i k * a j - d j k * a i +
      2 * a i * a j * a k ≤ 0 := by
    intro i j k
    simpa only [cumulant_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using (hGHS g hg N mass h hh ![i, j, k]).2
  change jointCumulant μ (fun _ : Fin 3 => S) ≤ 0
  calc
    _ = ∑ i, ∑ j, ∑ k, (e i j k - d i j * a k - d i k * a j - d j k * a i +
        2 * a i * a j * a k) := by
      rw [cumulant_three, h₁, h₂, h₃]
      simp only [sum_add_distrib, sum_sub_distrib, hA, hB, hC, hE]
    _ ≤ 0 := sum_nonpos fun i _ => sum_nonpos fun j _ => sum_nonpos fun k _ => hneg i j k

private theorem hasDerivAt_cgf_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : integrableExpSet S μ = Set.univ) (t : ℝ) :
    HasDerivAt (iteratedDeriv 2 (cgf S μ))
      (jointCumulant (μ.tilted fun x => t * S x) (fun _ : Fin 3 => S)) t := by
  let M (k : ℕ) (u : ℝ) := ∫ x, S x ^ k * Real.exp (u * S x) ∂μ
  let Z := mgf S μ
  have ht (u : ℝ) : u ∈ interior (integrableExpSet S μ) := by
    rw [hS, interior_univ]
    exact Set.mem_univ _
  have hZ (u : ℝ) : 0 < Z u := by
    have hu : u ∈ integrableExpSet S μ := interior_subset (ht u)
    exact mgf_pos hu
  have hZd : HasDerivAt Z (M 1 t) t := by
    simpa only [M, pow_one] using hasDerivAt_mgf (ht t)
  have hM (k : ℕ) : HasDerivAt (M k) (M (k + 1) t) t :=
    hasDerivAt_integral_pow_mul_exp_real (ht t) k
  have hMoment (k : ℕ) :
      (∫ x, S x ^ k ∂(μ.tilted fun x => t * S x)) = M k t / Z t := by
    rw [integral_tilted_mul_eq_mgf, ← integral_div]
    congr 1
    funext x
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
  have he : iteratedDeriv 2 (cgf S μ) = fun u => M 2 u / Z u - (M 1 u / Z u) ^ 2 := by
    funext u
    rw [iteratedDeriv_two_cgf (ht u), deriv_cgf (ht u)]
    simp only [M, Z, pow_one]
  have h1 : (∫ x, S x ∂(μ.tilted fun x => t * S x)) = M 1 t / Z t := by
    simpa only [pow_one] using hMoment 1
  have h2 : (∫ x, S x * S x ∂(μ.tilted fun x => t * S x)) = M 2 t / Z t := by
    simpa only [pow_two] using hMoment 2
  have h3 : (∫ x, S x * S x * S x ∂(μ.tilted fun x => t * S x)) = M 3 t / Z t := by
    simpa only [show ∀ x : ℝ, x ^ 3 = x * x * x by intro x; ring] using hMoment 3
  rw [he, cumulant_three, h1, h2, h3]
  convert ((hM 2).div hZd (hZ t).ne').sub (((hM 1).div hZd (hZ t).ne').pow 2) using 1
  simp only [Pi.div_apply]
  have hz := (hZ t).ne'
  generalize Z t = z at hz ⊢
  field_simp [hz]
  ring_nf
  field_simp [hz]
  ring

/-- The GHS part of Step 1, paper line 2822, applied to the sum of all the spins. -/
public theorem twoMasses_pressure_upper
    (hd : DataGibbsIsProbability.Stmt) (hGHS : GHSInequality.Stmt)
    {N : ℕ} [NeZero N] {g mass h : ℝ} (hg : 0 < g) (hh : 0 ≤ h) :
    torusPressure N mass g h - torusPressure N mass g 0 ≤
      ((∫ φ, twoMassesSpinSum φ ^ 2 ∂torusGibbs N mass g) * h ^ 2 / 2) / (N : ℝ) ^ 4 := by
  let μ := torusGibbs N mass g
  let S := twoMassesSpinSum (N := N)
  have hd' := (hd g hg).2.2 N mass
  have h0 := (hd' 0).2
  let : IsProbabilityMeasure μ := h0.isProbabilityMeasure
  have hS : integrableExpSet S μ = Set.univ :=
    twoMasses_integrableExpSet (fun u => (hd' u).1) h0
  have hmem (u : ℝ) : u ∈ interior (integrableExpSet S μ) := by
    rw [hS, interior_univ]
    exact Set.mem_univ _
  have hmean : ∫ φ, S φ ∂μ = 0 := twoMasses_spinSum_mean
  have hsecond : iteratedDeriv 2 (cgf S μ) 0 = ∫ φ, S φ ^ 2 ∂μ := by
    rw [iteratedDeriv_two_cgf (hmem 0), deriv_cgf_zero (hmem 0)]
    simp only [hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      zero_mul, Real.exp_zero, mul_one, mgf_zero, probReal_univ, div_one]
  have hanti : AntitoneOn (iteratedDeriv 2 (cgf S μ)) (Set.Ici 0) := by
    have hder := hasDerivAt_cgf_second hS
    have hdiff : Differentiable ℝ (iteratedDeriv 2 (cgf S μ)) :=
      fun u => (hder u).differentiableAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u hu => ?_
    have hu' : 0 ≤ u := interior_subset hu
    rw [(hder u).deriv, twoMasses_field_tilt h0 u]
    exact spinSum_cumulant_nonpos hd hGHS hg mass u hu'
  rw [twoMasses_pressure_cgf h0 (hd' h).1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases hh.eq_or_lt with rfl | hh'
  · simp
  obtain ⟨u, hu, he⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hh' hmean
    (fun t _ => hmem t)
  change cgf S μ h ≤ _
  rw [he, ← hsecond]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hanti (Set.mem_Ici.mpr le_rfl) hu.1.le hu.1.le)
      (sq_nonneg h)) (by norm_num)

end Phi44.Proofs
