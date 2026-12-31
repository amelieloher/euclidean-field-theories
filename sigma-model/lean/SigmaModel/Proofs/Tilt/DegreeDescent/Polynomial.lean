module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Defs.Stable.Law
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Coefficients and spatial means, for `TiltDegreeDescent` (P2:L5400–5418)

A moment discrepancy is at most the coefficient norm of `momentPolynomial`; a monomial of
degree `m` is a product over `m` occurrences; the spatial mean discrepancy is subadditive.
-/

public section

open MeasureTheory MvPolynomial SigmaModel.Tilt

namespace SigmaModel.TiltDegreeDescent

theorem abs_coeff_le_rotorCoeffNorm {σ : Type*} (p : MvPolynomial σ ℝ) (d : σ →₀ ℕ) :
    |p.coeff d| ≤ rotorCoeffNorm p := by
  by_cases hd : d ∈ p.support
  · exact Finset.single_le_sum (f := fun d => ‖p.coeff d‖) (fun _ _ => norm_nonneg _) hd
  · rw [notMem_support_iff.mp hd, abs_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- A monomial of degree `m` is a product of `m` variables. -/
theorem exists_occurrences {σ : Type*} {m : ℕ} (d : σ →₀ ℕ) (hd : ∑ i ∈ d.support, d i = m) :
    ∃ c : Fin m → σ, ∀ v : σ → ℝ, (d.prod fun i e => v i ^ e) = ∏ i, v (c i) := by
  classical
  have hlen : (Finsupp.toMultiset d).toList.length = m := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    exact hd
  subst hlen
  refine ⟨fun i => (Finsupp.toMultiset d).toList.get i, fun v => ?_⟩
  have h : ∏ i, v ((Finsupp.toMultiset d).toList.get i) =
      ((Finsupp.toMultiset d).map v).prod := by
    simp only [List.get_eq_getElem]
    rw [Fin.prod_univ_fun_getElem, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rw [h, Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  exact Finset.prod_congr rfl fun i _ => by rw [Finsupp.count_toMultiset]

/-- Every ordered moment discrepancy of order `m` is bounded by the coefficient norm of the
discrepancy of the homogeneous power. -/
theorem abs_moment_le {Ω D : Type*} [MeasurableSpace Ω] [Fintype D] (P T : Measure Ω)
    (f : Ω → EuclideanSpace ℝ D) {m : ℕ} (c₀ : Fin m → D) :
    |(∫ z, ∏ i, f z (c₀ i) ∂T) - ∫ z, ∏ i, f z (c₀ i) ∂P| ≤
      rotorCoeffNorm (momentPolynomial P T f m) := by
  classical
  set Δ : (Fin m → D) → ℝ := fun c =>
    (∫ z, ∏ i, f z (c i) ∂T) - ∫ z, ∏ i, f z (c i) ∂P with hΔ
  set d : (Fin m → D) → D →₀ ℕ := fun c => ∑ i, Finsupp.single (c i) 1 with hd
  have hX : ∀ c : Fin m → D,
      (∏ i, X (c i) : MvPolynomial D ℝ) = monomial (d c) 1 := fun c => by
    rw [hd, monomial_sum_one]
    rfl
  have hsame : ∀ c, d c = d c₀ → Δ c = Δ c₀ := by
    intro c hc
    have h : ∀ v : D → ℝ, ∏ i, v (c i) = ∏ i, v (c₀ i) := fun v => by
      have := congrArg (eval v) (show (∏ i, X (c i) : MvPolynomial D ℝ) = ∏ i, X (c₀ i) by
        rw [hX, hX, hc])
      simpa only [map_prod, eval_X] using this
    have h' : (fun z => ∏ i, f z (c i)) = fun z => ∏ i, f z (c₀ i) :=
      funext fun z => h fun a => f z a
    simp only [hΔ, h']
  have hcoeff : (momentPolynomial P T f m).coeff (d c₀) =
      ((Finset.univ.filter fun c => d c = d c₀).card : ℝ) * Δ c₀ := by
    have h : momentPolynomial P T f m = ∑ c : Fin m → D, C (Δ c) * monomial (d c) 1 := by
      unfold momentPolynomial
      exact Finset.sum_congr rfl fun c _ => by rw [hX]
    rw [h, coeff_sum]
    simp only [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun c hc => hsame c (Finset.mem_filter.mp hc).2
  have hpos : (1 : ℝ) ≤ ((Finset.univ.filter fun c => d c = d c₀).card : ℝ) := by
    have hmem : c₀ ∈ Finset.univ.filter fun c => d c = d c₀ := by simp
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨c₀, hmem⟩)
  calc |Δ c₀| ≤ ((Finset.univ.filter fun c => d c = d c₀).card : ℝ) * |Δ c₀| :=
        le_mul_of_one_le_left (abs_nonneg _) hpos
    _ = |(momentPolynomial P T f m).coeff (d c₀)| := by
        rw [hcoeff, abs_mul, Nat.abs_cast]
    _ ≤ rotorCoeffNorm (momentPolynomial P T f m) := abs_coeff_le_rotorCoeffNorm _ _

variable {Ω ι : Type*} [MeasurableSpace Ω] {R : ℕ}

/-- The spatial mean discrepancy is subadditive over finite linear combinations. -/
theorem meanGap_sum_le (P T : Measure Ω) (D : Finset (Site R R)) (I : Finset ι) (w : ι → ℝ)
    (F : ι → Site R R → Ω → ℝ) (hP : ∀ i ∈ I, ∀ x, Integrable (F i x) P)
    (hT : ∀ i ∈ I, ∀ x, Integrable (F i x) T) :
    meanGap P T D (fun x z => ∑ i ∈ I, w i * F i x z) ≤ ∑ i ∈ I, |w i| * meanGap P T D (F i) := by
  unfold meanGap
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun i hi => (hT i hi x).const_mul (w i),
    integral_finsetSum _ fun i hi => (hP i hi x).const_mul (w i), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]

/-- A bound at every site bounds the spatial mean. -/
theorem meanGap_le_of_forall (P T : Measure Ω) (D : Finset (Site R R))
    (f : Site R R → Ω → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ x ∈ D, |(∫ z, f x z ∂T) - ∫ z, f x z ∂P| ≤ W) : meanGap P T D f ≤ W := by
  unfold meanGap
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hW ?_
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The mean discrepancy of a uniform average of observables, when all of them satisfy the
bound `W` and those outside an exceptional set satisfy the bound `G`. -/
theorem meanGap_average_le [Fintype ι] (P T : Measure Ω) (D : Finset (Site R R))
    (F : ι → Site R R → Ω → ℝ) (hP : ∀ i x, Integrable (F i x) P)
    (hT : ∀ i x, Integrable (F i x) T) {w G W : ℝ} (hw : 0 ≤ w)
    (htot : (Fintype.card ι : ℝ) * w = 1) (hG : 0 ≤ G) (bad : ι → Prop)
    [DecidablePred bad] (good : ∀ i, ¬ bad i → meanGap P T D (F i) ≤ G)
    (all : ∀ i, meanGap P T D (F i) ≤ W) :
    meanGap P T D (fun x z => ∑ i, w * F i x z) ≤
      G + ((Finset.univ.filter bad).card : ℝ) * w * W := by
  have h : ∀ i, |w| * meanGap P T D (F i) ≤ w * G + if bad i then w * W else 0 := by
    intro i
    rw [abs_of_nonneg hw]
    split_ifs with h
    · exact le_add_of_nonneg_of_le (mul_nonneg hw hG) (mul_le_mul_of_nonneg_left (all i) hw)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (good i h) hw
  refine (meanGap_sum_le P T D Finset.univ (fun _ => w) F (fun i _ x => hP i x)
    (fun i _ x => hT i x)).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, htot, one_mul, ← mul_assoc]

end SigmaModel.TiltDegreeDescent
