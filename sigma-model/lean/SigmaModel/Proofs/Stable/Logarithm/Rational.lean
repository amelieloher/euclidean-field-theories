module

public import SigmaModel.Statements.Stable.TwoField
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rational functions in the one-sided rotor bound

The pole argument of L6521–L6526 for real rational functions with nonnegative
imaginary part in the upper half-plane.
-/

public section

open Complex Filter Metric Polynomial Set
open scoped Topology Real

namespace SigmaModel.RotorLogarithm

@[expose] noncomputable def realPolyEval (p : ℝ[X]) (z : ℂ) : ℂ := p.eval₂ Complex.ofRealHom z

private theorem ray_sign {G : ℂ → ℂ} {a c : ℝ} {k : ℕ}
    (hc : ContinuousAt G (a : ℂ)) (h0 : G (a : ℂ) = (c : ℂ))
    (h : ∀ z : ℂ, 0 < z.im → 0 ≤ (G z / (z - a) ^ k).im)
    (θ : ℝ) (hθ : 0 < θ) (hπ : θ < π) :
    0 ≤ -(c * Real.sin (k * θ)) := by
  let e := Complex.exp ((θ : ℂ) * I)
  have hei : e.im = Real.sin θ := by simp [e, Complex.exp_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, Complex.mul_im]
  let z : ℝ → ℂ := fun t => a + (t : ℂ) * e
  have ht : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) := by
    have hcc : Continuous z := by dsimp [z]; fun_prop
    simpa [z] using (hcc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun t => (G (z t) / e ^ k).im) (𝓝[>] (0 : ℝ)) (𝓝 ((c / e ^ k).im)) := by
    simpa only [h0, Function.comp_def] using continuous_im.continuousAt.tendsto.comp
      ((hc.tendsto.comp ht).div_const (e ^ k))
  have he0 : 0 ≤ ((c : ℂ) / e ^ k).im := by
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    apply ge_of_tendsto ht'
    filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
    have hz : (z t).im = t * e.im := by simp [z, Complex.mul_im]
    have hn := h (z t) (by rw [hz, hei]; exact mul_pos htp (Real.sin_pos_of_pos_of_lt_pi hθ hπ))
    have hd : z t - (a : ℂ) = (t : ℂ) * e := by dsimp [z]; ring
    rw [hd, mul_pow, mul_comm, ← div_div, ← Complex.ofReal_pow, Complex.div_ofReal_im] at hn
    exact (le_div_iff₀ (pow_pos htp _)).mp hn |>.trans' (by simp)
  have hePow : e ^ k = Complex.exp (((k * θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  have heInv : (e ^ k)⁻¹ = Complex.exp (((-(k * θ) : ℝ) : ℂ) * I) := by
    rw [hePow, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
  rw [div_eq_mul_inv, heInv, Complex.exp_mul_I] at he0
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos] at he0
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    I_re, I_im, mul_one, mul_zero, zero_mul, zero_add, add_zero, add_im, Real.sin_neg,
    mul_neg] at he0
  exact he0

private theorem order_of_pole {G : ℂ → ℂ} {a c : ℝ} {k : ℕ} (hk : 0 < k)
    (hc : ContinuousAt G (a : ℂ)) (h0 : G (a : ℂ) = (c : ℂ)) (hne : c ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → 0 ≤ (G z / (z - a) ^ k).im) : k = 1 ∧ c ≤ 0 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let θ : ℝ := π / 2 / k
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hθπ : θ < π := by
    dsimp [θ]
    rw [div_lt_iff₀ hk']
    nlinarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hk1)]
  have harg : (k : ℝ) * θ = π / 2 := by dsimp [θ]; field_simp
  have hneg := ray_sign hc h0 h θ hθ hθπ
  rw [harg, Real.sin_pi_div_two, mul_one, neg_nonneg] at hneg
  refine ⟨?_, hneg⟩
  by_contra hkEq
  have hk2 : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have h3θ : 3 * θ < π := by
    have he : 3 * θ = (3 * π / 2) / k := by dsimp [θ]; ring
    rw [he, div_lt_iff₀ hk']
    nlinarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hk2)]
  have harg3 : (k : ℝ) * (3 * θ) = π + π / 2 := by
    rw [← mul_left_comm, harg]
    ring
  have hpos := ray_sign hc h0 h (3 * θ) (by positivity) h3θ
  rw [harg3, add_comm, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one, neg_neg] at hpos
  exact hne (le_antisymm hneg hpos)

private theorem simple_roots {p q : ℝ[X]} (hq : q ≠ 0) (hc : IsCoprime p q)
    (hi : ∀ z : ℂ, 0 < z.im → 0 ≤ (realPolyEval p z / realPolyEval q z).im)
    {a : ℝ} (ha : a ∈ q.roots) : q.rootMultiplicity a = 1 := by
  have har := isRoot_of_mem_roots ha
  obtain ⟨t, ht, hta⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq a
  have hte : t.eval a ≠ 0 := fun he => hta (dvd_iff_isRoot.mpr he)
  have hpe : p.eval a ≠ 0 := by
    intro he
    obtain ⟨u, v, huv⟩ := hc
    have hh := congrArg (eval a) huv
    simp [he, show q.eval a = 0 from har] at hh
  let G : ℂ → ℂ := fun z => realPolyEval p z / realPolyEval t z
  have ev (s : ℝ[X]) : realPolyEval s (a : ℂ) = ((s.eval a : ℝ) : ℂ) :=
    eval₂_at_apply Complex.ofRealHom a
  have hG : ContinuousAt G (a : ℂ) :=
    (p.continuous_eval₂ _).continuousAt.div (t.continuous_eval₂ _).continuousAt
      (by rw [ev]; exact_mod_cast hte)
  have hval : G (a : ℂ) = ((p.eval a / t.eval a : ℝ) : ℂ) := by
    change realPolyEval p (a : ℂ) / realPolyEval t (a : ℂ) = _
    rw [ev, ev, Complex.ofReal_div]
  have he (z : ℂ) : realPolyEval q z = (z - a) ^ q.rootMultiplicity a * realPolyEval t z := by
    conv_lhs => rw [ht]
    simp [realPolyEval, eval₂_mul, eval₂_pow]
  have hpicked (z : ℂ) (hz : 0 < z.im) : 0 ≤ (G z / (z - a) ^ q.rootMultiplicity a).im := by
    change 0 ≤ ((realPolyEval p z / realPolyEval t z) / (z - a) ^ q.rootMultiplicity a).im
    rw [div_div, mul_comm (realPolyEval t z), ← he]
    exact hi z hz
  exact (order_of_pole ((rootMultiplicity_pos hq).mpr har) hG hval
    (div_ne_zero hpe hte) hpicked).1

private theorem fraction_expansion {p q : ℝ[X]} (hq : q ≠ 0) (hs : q.Splits)
    (hm : ∀ a ∈ q.roots, q.rootMultiplicity a = 1) :
    ∃ (P : ℝ[X]) (c : ℝ → ℝ), ∀ z : ℂ, realPolyEval q z ≠ 0 →
      realPolyEval p z / realPolyEval q z =
        realPolyEval P z + ∑ a ∈ q.roots.toFinset, (c a : ℂ) / (z - a) := by
  classical
  let s := q.roots.toFinset
  let g (a : ℝ) : ℝ[X] := X - C a
  let d := q.leadingCoeff
  have hd : d ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hfactor : q = C d * ∏ a ∈ s, g a := by
    conv_lhs => rw [hs.eq_prod_roots, prod_multiset_root_eq_finset_root]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    change g a ^ q.rootMultiplicity a = g a
    rw [hm a (Multiset.mem_toFinset.mp ha), pow_one]
  have hcop : Set.Pairwise (s : Set ℝ) fun a b => IsCoprime (g a) (g b) :=
    fun a _ b _ hab => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  obtain ⟨P, t, ht, hform⟩ := eq_quo_mul_prod_add_sum_rem_mul_prod
    (C d⁻¹ * p) (fun a _ => monic_X_sub_C a) hcop
  let c (a : ℝ) := (t a).coeff 0
  have ht' (a : ℝ) (ha : a ∈ s) : t a = C (c a) := by
    have hdeg : (t a).degree < (1 : WithBot ℕ) := by
      simpa only [degree_X_sub_C, Nat.cast_one] using ht a ha
    by_cases hz : t a = 0
    · simp [hz, c]
    · exact eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp
        ((natDegree_lt_iff_degree_lt hz).mpr (by simpa only [Nat.cast_one] using hdeg)))
  refine ⟨P, c, fun z hz => ?_⟩
  let D := ∏ a ∈ s, (z - (a : ℂ))
  have hqv : realPolyEval q z = (d : ℂ) * D := by
    conv_lhs => rw [hfactor]
    change (eval₂RingHom Complex.ofRealHom z) (C d * ∏ a ∈ s, g a) = (d : ℂ) * D
    rw [map_mul, map_prod]
    have hd' : (eval₂RingHom Complex.ofRealHom z) (C d) = (d : ℂ) := eval₂_C _ _
    rw [hd']
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    change eval₂ Complex.ofRealHom z (X - C a) = _
    simp
  have hnD : D ≠ 0 := fun hD => hz (by rw [hqv, hD, mul_zero])
  have hscale : ((d : ℂ)⁻¹ * realPolyEval p z) =
      realPolyEval P z * D + ∑ a ∈ s, (c a : ℂ) * ∏ b ∈ s.erase a, (z - (b : ℂ)) := by
    have he := congrArg (fun f : ℝ[X] => realPolyEval f z) hform
    change (eval₂RingHom Complex.ofRealHom z) _ = (eval₂RingHom Complex.ofRealHom z) _ at he
    simp only [map_mul, map_add, map_sum, map_prod, coe_eval₂RingHom,
      eval₂_C, eval₂_sub, eval₂_X] at he
    rw [← Complex.ofReal_inv]
    change Complex.ofRealHom d⁻¹ * eval₂ Complex.ofRealHom z p = _
    rw [he]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [ht' a ha, eval₂_C]
    rfl
  rw [hqv, div_mul_eq_div_div, div_eq_inv_mul (realPolyEval p z) (↑d : ℂ), hscale,
    add_div, mul_div_cancel_right₀ _ hnD, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hprod : D = (z - (a : ℂ)) * ∏ b ∈ s.erase a, (z - (b : ℂ)) :=
    (Finset.mul_prod_erase _ _ ha).symm
  have hne : (∏ b ∈ s.erase a, (z - (b : ℂ))) ≠ 0 :=
    fun h => hnD (by rw [hprod, h, mul_zero])
  rw [hprod, mul_div_mul_right _ _ hne]

private theorem eval_reverse {p : ℝ[X]} {z : ℂ} (hz : z ≠ 0) :
    realPolyEval p (-z⁻¹) =
      realPolyEval p.reverse (-z) * (-1 : ℂ) ^ p.natDegree / z ^ p.natDegree := by
  let := invertibleOfNonzero (neg_ne_zero.mpr (inv_ne_zero hz))
  have h := eval₂_reverse_mul_pow Complex.ofRealHom (-z⁻¹) p
  rw [invOf_eq_inv, inv_neg, inv_inv] at h
  change eval₂ Complex.ofRealHom (-z⁻¹) p = _
  rw [← h]
  change realPolyEval p.reverse (-z) * (-z⁻¹) ^ p.natDegree = _
  rw [show -z⁻¹ = (-1 : ℂ) * z⁻¹ by simp, mul_pow, ← mul_assoc, inv_pow, ← div_eq_mul_inv]

private theorem poly_part {s : Finset ℝ} {c : ℝ → ℝ} {P : ℝ[X]}
    (hi : ∀ z : ℂ, 0 < z.im →
      0 ≤ (realPolyEval P z + ∑ a ∈ s, (c a : ℂ) / (z - a)).im) :
    ∃ A B : ℝ, 0 ≤ A ∧ P = C B + C A * X := by
  by_cases hP : P.natDegree = 0
  · exact ⟨0, P.coeff 0, le_rfl, by simpa using (eq_C_of_natDegree_eq_zero hP)⟩
  let k := P.natDegree
  let d : ℝ := (-1) ^ k * P.leadingCoeff
  let G : ℂ → ℂ := fun z => realPolyEval P.reverse (-z) * (-1 : ℂ) ^ k +
    z ^ k * ∑ a ∈ s, (c a : ℂ) * z / (-1 - (a : ℂ) * z)
  have hk : 0 < k := Nat.pos_of_ne_zero hP
  have hG : ContinuousAt G 0 := by
    refine (((P.reverse.continuous_eval₂ _).continuousAt.comp
      (continuous_neg.continuousAt (x := 0))).mul continuousAt_const).add ?_
    apply (continuousAt_id.pow _).mul
    exact tendsto_finsetSum _ fun a _ =>
      ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simp))
  have h0 : G (0 : ℂ) = (d : ℂ) := by
    simp [G, d, realPolyEval, coeff_zero_reverse,
      zero_pow hk.ne', mul_comm]
  have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (leadingCoeff_ne_zero.mpr fun h => hP (by simp [h]))
  have hh (z : ℂ) (hz : 0 < z.im) : 0 ≤ (G z / (z - ((0 : ℝ) : ℂ)) ^ k).im := by
    have hzn : z ≠ 0 := fun h => by simp [h] at hz
    have him : 0 < (-z⁻¹).im := by
      rw [neg_im, inv_im, neg_div, neg_neg]
      exact div_pos hz (Complex.normSq_pos.mpr hzn)
    have hh' (a : ℝ) : (c a : ℂ) * z / (-1 - (a : ℂ) * z) =
        (c a : ℂ) / (-z⁻¹ - a) := by
      rw [show -1 - (a : ℂ) * z = (-z⁻¹ - (a : ℂ)) * z by field_simp]
      exact mul_div_mul_right _ _ hzn
    have hf := hi (-z⁻¹) him
    rw [eval_reverse (p := P) hzn] at hf
    simpa [G, Complex.ofReal_zero, sub_zero, add_div, mul_div_cancel_left₀ _ (pow_ne_zero k hzn),
      hh'] using hf
  obtain ⟨hk1, hdneg⟩ := order_of_pole hk hG h0 hd hh
  have hA : 0 ≤ P.leadingCoeff := by
    simpa [d, hk1] using hdneg
  refine ⟨P.leadingCoeff, P.coeff 0, hA, ?_⟩
  have hdeg : P.natDegree = 1 := hk1
  calc
    P = _ := P.as_sum_range
    _ = C (P.coeff 0) + C P.leadingCoeff * X := by
      rw [hdeg, show 1 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
        ← hdeg, coeff_natDegree, monomial_zero_left, C_mul_X_eq_monomial, hdeg]

private theorem residue_nonpos {s : Finset ℝ} {c : ℝ → ℝ} {P : ℝ[X]}
    (hi : ∀ z : ℂ, 0 < z.im →
      0 ≤ (realPolyEval P z + ∑ a ∈ s, (c a : ℂ) / (z - a)).im)
    {a : ℝ} (ha : a ∈ s) : c a ≤ 0 := by
  classical
  by_cases hca : c a = 0
  · exact hca.le
  let E : ℂ → ℂ := fun z => realPolyEval P z + ∑ b ∈ s.erase a, (c b : ℂ) / (z - b)
  let G : ℂ → ℂ := fun z => (z - a) * E z + c a
  have hE : ContinuousAt E (a : ℂ) := (P.continuous_eval₂ _).continuousAt.add
    (tendsto_finsetSum _ fun b hb =>
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by
        exact sub_ne_zero.mpr (by exact_mod_cast (Finset.ne_of_mem_erase hb).symm)))
  have hG : ContinuousAt G (a : ℂ) :=
    ((continuousAt_id.sub continuousAt_const).mul hE).add continuousAt_const
  have h0 : G (a : ℂ) = (c a : ℂ) := by simp [G]
  refine (order_of_pole Nat.one_pos hG h0 hca fun z hz => ?_).2
  have hza : z - (a : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im (sub_eq_zero.mp he)
    simp at hh
    exact hz.ne' hh
  change 0 ≤ (((z - a) * E z + c a) / (z - a) ^ 1).im
  rw [pow_one, add_div, mul_div_cancel_left₀ _ hza]
  have hi' := hi z hz
  rw [← Finset.sum_erase_add _ _ ha, ← add_assoc] at hi'
  exact hi'

private theorem representation {p q : ℝ[X]} (hq : q ≠ 0) (hs : q.Splits)
    (hn : ∀ z : ℂ, 0 < z.im → realPolyEval q z ≠ 0)
    (hi : ∀ z : ℂ, 0 < z.im → 0 ≤ (realPolyEval p z / realPolyEval q z).im) :
    ∃ (s : Finset ℝ) (A B : ℝ) (c : ℝ → ℝ),
      0 ≤ A ∧ (∀ a ∈ s, 0 ≤ c a ∧ q.IsRoot a) ∧
      ∀ z : ℂ, realPolyEval q z ≠ 0 → realPolyEval p z / realPolyEval q z =
        (B : ℂ) + (A : ℂ) * z - ∑ a ∈ s, (c a : ℂ) / (z - a) := by
  classical
  let d := GCDMonoid.gcd p q
  let n := p / d
  let t := q / d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hq
  have hp' : d * n = p := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left p q)
  have hq' : d * t = q := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right p q)
  have ht : t ≠ 0 := right_div_gcd_ne_zero hq
  have hc : IsCoprime n t := isCoprime_div_gcd_div_gcd hq
  have hts : t.Splits := hs.of_dvd hq ⟨d, hq'.symm.trans (mul_comm d t)⟩
  have he z (hz : realPolyEval q z ≠ 0) :
      realPolyEval t z ≠ 0 ∧
        realPolyEval p z / realPolyEval q z = realPolyEval n z / realPolyEval t z := by
    have ev (f g : ℝ[X]) : realPolyEval (f * g) z = realPolyEval f z * realPolyEval g z :=
      eval₂_mul _ _
    rw [← hq', ev] at hz
    exact ⟨(mul_ne_zero_iff.mp hz).2, by
      rw [← hp', ← hq', ev, ev, mul_div_mul_left _ _ (mul_ne_zero_iff.mp hz).1]⟩
  have hi' (z : ℂ) (hz : 0 < z.im) : 0 ≤ (realPolyEval n z / realPolyEval t z).im := by
    rw [← (he z (hn z hz)).2]
    exact hi z hz
  obtain ⟨P, c, hP⟩ := fraction_expansion ht hts (fun a ha => simple_roots ht hc hi' ha)
  have hPick (z : ℂ) (hz : 0 < z.im) :
      0 ≤ (realPolyEval P z + ∑ a ∈ t.roots.toFinset, (c a : ℂ) / (z - a)).im := by
    rw [← hP z (he z (hn z hz)).1]
    exact hi' z hz
  obtain ⟨A, B, hA, hlin⟩ := poly_part hPick
  refine ⟨t.roots.toFinset, A, B, fun a => -c a, hA, ?_, ?_⟩
  · intro a ha
    refine ⟨neg_nonneg.mpr (residue_nonpos hPick ha), ?_⟩
    have hta : t.eval a = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
    rw [IsRoot.def, ← hq', eval_mul, hta, mul_zero]
  · intro z hz
    rw [(he z hz).2, hP z (he z hz).1, hlin]
    simp [realPolyEval, eval₂_mul, neg_div, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem derivative_representation {p q : ℝ[X]} {s : Finset ℝ} {A B : ℝ} {c : ℝ → ℝ}
    (hs : ∀ a ∈ s, q.IsRoot a)
    (he : ∀ z : ℂ, realPolyEval q z ≠ 0 → realPolyEval p z / realPolyEval q z =
      (B : ℂ) + (A : ℂ) * z - ∑ a ∈ s, (c a : ℂ) / (z - a))
    {z : ℂ} (hz : realPolyEval q z ≠ 0) :
    deriv (fun w => realPolyEval p w / realPolyEval q w) z =
      (A : ℂ) + ∑ a ∈ s, (c a : ℂ) / (z - a) ^ 2 := by
  have hEq : (fun w => realPolyEval p w / realPolyEval q w) =ᶠ[𝓝 z] _ :=
    ((q.continuous_eval₂ _).continuousAt.eventually_ne hz).mono fun w hw => he w hw
  rw [hEq.deriv_eq]
  have hn (a : ℝ) (ha : a ∈ s) : z - (a : ℂ) ≠ 0 := by
    intro heq
    apply hz
    rw [sub_eq_zero.mp heq]
    have h := eval₂_at_apply (p := q) Complex.ofRealHom a
    rw [show q.eval a = 0 from hs a ha, map_zero] at h
    exact h
  have hd (a : ℝ) (ha : a ∈ s) :
      HasDerivAt (fun w : ℂ => (c a : ℂ) / (w - a))
        (-(c a : ℂ) / (z - a) ^ 2) z := by
    convert (hasDerivAt_const z (c a : ℂ)).div
      ((hasDerivAt_id' z).sub_const (a : ℂ)) (hn a ha) using 1; simp
  have hD := ((hasDerivAt_id' z).const_mul (A : ℂ)).const_add (B : ℂ)
  simpa [neg_div, Finset.sum_neg_distrib] using (hD.fun_sub (HasDerivAt.fun_sum hd)).deriv

theorem rational_deriv_bound {p q : ℝ[X]} {r : ℝ} (hr : 0 < r) (hs : q.Splits)
    (hn : ∀ z : ℂ, 0 < z.im → realPolyEval q z ≠ 0)
    (hi : ∀ z : ℂ, 0 < z.im → 0 ≤ (realPolyEval p z / realPolyEval q z).im)
    (hd : ∀ z : ℂ, ‖z‖ ≤ r → realPolyEval q z ≠ 0) :
    let H := fun z => deriv (fun w => realPolyEval p w / realPolyEval q w) z
    H 0 = ((H 0).re : ℂ) ∧ 0 ≤ (H 0).re ∧
      ∀ z : ℂ, ‖z‖ ≤ r / 2 → ‖H z‖ ≤ 4 * (H 0).re := by
  let H := fun z => deriv (fun w => realPolyEval p w / realPolyEval q w) z
  have hq : q ≠ 0 := fun h => hd 0 (by simpa using hr.le) (by simp [h, realPolyEval])
  obtain ⟨s, A, B, c, hA, hc, hEq⟩ := representation hq hs hn hi
  have hR (a : ℝ) (ha : a ∈ s) : r < |a| := by
    by_contra! hle
    apply hd (a : ℂ) (by simpa using hle)
    have h := eval₂_at_apply (p := q) Complex.ofRealHom a
    rw [show q.eval a = 0 from (hc a ha).2, map_zero] at h
    exact h
  have hForm z hz : H z = (A : ℂ) + ∑ a ∈ s, (c a : ℂ) / (z - a) ^ 2 :=
    derivative_representation (fun a ha => (hc a ha).2) hEq (hd z hz)
  let W (a : ℝ) : ℝ := c a / a ^ 2
  have hW a ha : 0 ≤ W a := div_nonneg (hc a ha).1 (sq_nonneg _)
  have hAt0 : H 0 = ((A + ∑ a ∈ s, W a : ℝ) : ℂ) := by
    rw [hForm 0 (by simpa using hr.le)]
    push_cast
    simp [W]
  have hre : (H 0).re = A + ∑ a ∈ s, W a := by rw [hAt0, Complex.ofReal_re]
  change H 0 = ((H 0).re : ℂ) ∧ 0 ≤ (H 0).re ∧ _
  refine ⟨by rw [hre, hAt0], by rw [hre]; exact add_nonneg hA (Finset.sum_nonneg hW), ?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ r := hz.trans (half_le_self hr.le)
  have ht (a : ℝ) (ha : a ∈ s) : ‖(c a : ℂ) / (z - a) ^ 2‖ ≤ 4 * W a := by
    have hrev : |a| ≤ ‖z‖ + ‖z - (a : ℂ)‖ := by
      have h := dist_triangle (a : ℂ) z 0
      simpa [dist_eq_norm, norm_sub_rev (a : ℂ) z, add_comm] using h
    have hhalf : |a| / 2 ≤ ‖z - (a : ℂ)‖ := by
      linarith [hR a ha]
    have hpos : 0 < ‖z - (a : ℂ)‖ := by linarith [hR a ha]
    have hsq : a ^ 2 ≤ 4 * ‖z - (a : ℂ)‖ ^ 2 := by
      calc
        _ = |a| ^ 2 := (sq_abs a).symm
        _ ≤ (2 * ‖z - (a : ℂ)‖) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc a ha).1]
    change c a / ‖z - (a : ℂ)‖ ^ 2 ≤ 4 * (c a / a ^ 2)
    have ha' : 0 < a ^ 2 := sq_pos_of_ne_zero (fun h => by simpa [h] using hr.trans (hR a ha))
    rw [div_le_iff₀ (sq_pos_of_pos hpos), mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc,
      le_div_iff₀ ha']
    nlinarith only [mul_le_mul_of_nonneg_left hsq (hc a ha).1]
  change ‖H z‖ ≤ 4 * (H 0).re
  rw [hForm z hz', hre]
  calc
    _ ≤ ‖(A : ℂ)‖ + ∑ a ∈ s, ‖(c a : ℂ) / (z - a) ^ 2‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ A + ∑ a ∈ s, 4 * W a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      exact add_le_add_right (Finset.sum_le_sum ht) _
    _ ≤ 4 * (A + ∑ a ∈ s, W a) := by rw [← Finset.mul_sum]; linarith

end SigmaModel.RotorLogarithm
