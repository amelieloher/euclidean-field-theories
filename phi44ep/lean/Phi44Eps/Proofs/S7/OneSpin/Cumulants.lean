module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.OneSpin.Law
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cumulant bounds for a single spin

For (e.flow.onespin, lines 1951–1954), differentiate the equation for the response
`f = (log E[exp(tφ)])'`. The resulting recursion improves the power of `g` by one
at each induction stage, starting from uniform moment bounds. The equations
at derivative orders one, three and five give the two leading coefficients.
-/

open MeasureTheory Finset
open scoped ContDiff ENNReal

namespace Phi44Eps.Proofs

namespace OneSpin

private noncomputable def coefficient (r : ℕ) (m g : ℝ) : ℝ :=
  iteratedDeriv r (response m g) 0

private noncomputable def quadratic (r : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (r + 1), (r.choose i : ℝ) * c i * c (r - i + 1)

private noncomputable def cubic (r : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (r + 1), (r.choose i : ℝ) * c i *
    ∑ j ∈ range (r - i + 1), ((r - i).choose j : ℝ) * c j * c (r - i - j)

private theorem coefficient_recursion {m g : ℝ} (hg : 0 < g) (r : ℕ) :
    let c := fun j => coefficient j m g
    m * c r + g * (c (r + 2) + 3 * quadratic r c + cubic r c) = if r = 1 then 1 else 0 := by
  let f := response m g
  have hf : ContDiff ℝ ∞ f := response_smooth hg
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv' (n := ∞)
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := hf'.deriv' (n := ∞)
  have at_zero {u : ℝ → ℝ} (h : ContDiff ℝ ∞ u) (k : ℕ) : ContDiffAt ℝ k u 0 :=
    (h.of_le (by exact_mod_cast le_top)).contDiffAt
  have hq : iteratedDeriv r (fun t => f t * deriv f t) 0 = quadratic r (fun j => coefficient j m g) := by
    rw [iteratedDeriv_fun_mul (at_zero hf r) (at_zero hf' r)]
    simp only [quadratic, coefficient, iteratedDeriv_succ', f]
  have hc : iteratedDeriv r (fun t => f t ^ 3) 0 = cubic r (fun j => coefficient j m g) := by
    simp only [pow_succ, pow_zero, one_mul]
    have he : (fun t => f t * f t * f t) = fun t => f t * (f t * f t) :=
      funext fun _ => mul_assoc _ _ _
    rw [he, iteratedDeriv_fun_mul (at_zero hf r) (at_zero (hf.mul hf) r)]
    unfold cubic
    refine sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_fun_mul (at_zero hf _) (at_zero hf _)]
    rfl
  have hd : iteratedDeriv r (deriv (deriv f)) 0 = coefficient (r + 2) m g := by
    simp only [coefficient, iteratedDeriv_succ', f]
  have he : (fun t => m * f t + g * (deriv (deriv f) t + 3 * (f t * deriv f t) + f t ^ 3)) = fun t => t := by
    simpa only [f, mul_assoc] using response_equation (m := m) hg
  have h := congrArg (fun u : ℝ → ℝ => iteratedDeriv r u 0) he
  change iteratedDeriv r _ 0 = iteratedDeriv r (fun t : ℝ => t) 0 at h
  rw [iteratedDeriv_fun_add (at_zero (contDiff_const.mul hf) r)
    (at_zero (contDiff_const.mul ((hf''.add (contDiff_const.mul (hf.mul hf'))).add (hf.pow 3))) r),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (at_zero (hf''.add (contDiff_const.mul (hf.mul hf'))) r) (at_zero (hf.pow 3) r),
    iteratedDeriv_fun_add (at_zero hf'' r) (at_zero (contDiff_const.mul (hf.mul hf')) r),
    iteratedDeriv_const_mul_field, hq, hc, hd, iteratedDeriv_fun_id_zero] at h
  exact h

private def UniformBound (a : ℝ) (p : ℕ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m g : ℝ, a ≤ m → 0 < g → g ≤ 1 → |u m g| ≤ C * g ^ p

namespace UniformBound

variable {a : ℝ} {p q : ℕ} {u v : ℝ → ℝ → ℝ}

private theorem congr (hu : UniformBound a p u) (h : ∀ m g, a ≤ m → 0 < g → g ≤ 1 → u m g = v m g) :
    UniformBound a p v := by
  obtain ⟨C, hC, hCu⟩ := hu
  exact ⟨C, hC, fun m g hm hg hg₁ => h m g hm hg hg₁ ▸ hCu m g hm hg hg₁⟩

private theorem zero (a : ℝ) (p : ℕ) : UniformBound a p (fun _ _ => 0) :=
  ⟨0, le_rfl, by simp⟩

private theorem of_zero (h : ∀ m g, a ≤ m → 0 < g → g ≤ 1 → u m g = 0) :
    UniformBound a p u :=
  (zero a p).congr fun m g hm hg hg₁ => (h m g hm hg hg₁).symm

private theorem weaken (hu : UniformBound a q u) (hpq : p ≤ q) : UniformBound a p u := by
  obtain ⟨C, hC, hu⟩ := hu
  exact ⟨C, hC, fun m g hm hg hg₁ => (hu m g hm hg hg₁).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le hg₁ hpq) hC)⟩

private theorem add (hu : UniformBound a p u) (hv : UniformBound a p v) :
    UniformBound a p (fun m g => u m g + v m g) := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨D, hD, hv⟩ := hv
  refine ⟨C + D, add_nonneg hC hD, fun m g hm hg hg₁ => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu m g hm hg hg₁) (hv m g hm hg hg₁))

private theorem mul (hu : UniformBound a p u) (hv : UniformBound a q v) :
    UniformBound a (p + q) (fun m g => u m g * v m g) := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨D, hD, hv⟩ := hv
  refine ⟨C * D, mul_nonneg hC hD, fun m g hm hg hg₁ => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm C D]
  exact mul_le_mul (hu m g hm hg hg₁) (hv m g hm hg hg₁) (abs_nonneg _) (by positivity)

private theorem const (a c : ℝ) : UniformBound a 0 (fun _ _ => c) :=
  ⟨|c|, abs_nonneg _, by simp⟩

private theorem const_mul (hu : UniformBound a p u) (c : ℝ) :
    UniformBound a p (fun m g => c * u m g) := by
  simpa only [zero_add] using (const a c).mul hu

private theorem coupling (a : ℝ) : UniformBound a 1 (fun _ g => g) :=
  ⟨1, zero_le_one, fun _ _ _ hg _ => by simp [abs_of_pos hg]⟩

private theorem mass_cancel (ha : 0 < a) (hu : UniformBound a p (fun m g => m * u m g)) :
    UniformBound a p u := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨C / a, div_nonneg hC ha.le, fun m g hm hg hg₁ => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  have h := hu m g hm hg hg₁
  rw [abs_mul, abs_of_nonneg (ha.le.trans hm)] at h
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans h

private theorem sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ s, UniformBound a p (u i)) : UniformBound a p (fun m g => ∑ i ∈ s, u i m g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero a p
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem prod {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ s, UniformBound a 0 (u i)) : UniformBound a 0 (fun m g => ∏ i ∈ s, u i m g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using const a 1
  | insert i s hi ih =>
    simpa only [prod_insert hi] using (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem pow_zero_order (hu : UniformBound a 0 u) (k : ℕ) :
    UniformBound a 0 (fun m g => u m g ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const a 1
  | succ k ih => simpa only [pow_succ] using ih.mul hu

end UniformBound

private theorem even_moment_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ m g : ℝ, a ≤ m → 0 < g → (∫ φ, spin φ ^ (2 * k) ∂law m g) ≤ C := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun m g _ hg => ?_⟩
    have instOneSpinProbability : IsProbabilityMeasure (law m g) := (hasExpMoments hg).1
    simp
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨(2 * (k : ℝ) + 1) * C / a, by positivity, fun m g hm hg => ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, le_div_iff₀ ha, mul_comm _ a]
    have hpos (j : ℕ) : 0 ≤ ∫ φ, spin φ ^ (2 * j) ∂law m g :=
      integral_nonneg fun φ => (even_two.mul_right j).pow_nonneg _
    have hpos₁ : 0 ≤ ∫ φ, spin φ ^ (2 * k + 2) ∂law m g := by simpa [Nat.mul_add] using hpos (k + 1)
    have hpos₂ : 0 ≤ ∫ φ, spin φ ^ (2 * k + 4) ∂law m g := by simpa [Nat.mul_add] using hpos (k + 2)
    calc
      _ ≤ m * (∫ φ, spin φ ^ (2 * k + 2) ∂law m g) := mul_le_mul_of_nonneg_right hm hpos₁
      _ ≤ _ := by
        rw [← moment_recursion hg k]
        exact le_add_of_nonneg_right (mul_nonneg hg.le hpos₂)
      _ ≤ _ := mul_le_mul_of_nonneg_left (h m g hm hg) (by positivity)

private theorem moment_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    UniformBound a 0 (fun m g => ∫ φ, spin φ ^ k ∂law m g) := by
  obtain ⟨C, hC, h⟩ := even_moment_bound ha k
  refine ⟨1 + C, by positivity, fun m g hm hg _ => ?_⟩
  rw [pow_zero, mul_one]
  have instOneSpinProbability : IsProbabilityMeasure (law m g) := (hasExpMoments hg).1
  have hi := pow_integrable (m := m) hg k
  calc
    |∫ φ, spin φ ^ k ∂law m g| ≤ ∫ φ, ‖spin φ ^ k‖ ∂law m g := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ φ, 1 + spin φ ^ (2 * k) ∂law m g := by
      refine integral_mono hi.norm ((integrable_const 1).add (pow_integrable hg _)) fun φ => ?_
      rw [Real.norm_eq_abs, abs_pow, mul_comm 2 k, pow_mul, ← sq_abs, abs_pow]
      nlinarith only [sq_nonneg (|spin φ| ^ k - 1)]
    _ ≤ 1 + C := by
      rw [integral_add (integrable_const 1) (pow_integrable hg _), integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact add_le_add le_rfl (h m g hm hg)

private theorem coefficient_bounded {a : ℝ} (ha : 0 < a) (r : ℕ) :
    UniformBound a 0 (coefficient r) := by
  have h : UniformBound a 0 (fun m g => jointCumulant (law m g) (fun (_ : Fin (r + 1)) => spin)) := by
    unfold jointCumulant
    apply UniformBound.sum
    intro π _
    apply UniformBound.const_mul
    apply UniformBound.prod
    intro Q _
    refine (moment_bound ha Q.card).congr fun m g _ _ _ => ?_
    simp only [prod_const]
  exact h.congr fun m g _ hg _ => (response_deriv_eq_cumulant hg r).symm

private theorem coefficient_zero {a : ℝ} {p r : ℕ} (hr : Even r) : UniformBound a p (coefficient r) :=
  UniformBound.of_zero fun _ _ _ hg _ => response_even_deriv_eq_zero hg hr

/-- At each stage, an odd derivative of order `r` gains a power up to `r / 2`.
In the cubic term the three orders add to `r`, so their half-orders add to `r / 2 - 1`. -/
private theorem coefficient_order {a : ℝ} (ha : 0 < a) (p r : ℕ) :
    UniformBound a (min p (r / 2)) (coefficient r) := by
  induction p generalizing r with
  | zero => simpa only [zero_min] using coefficient_bounded ha r
  | succ p ih =>
    by_cases hr : Even r
    · exact coefficient_zero hr
    by_cases hp : r / 2 ≤ p
    · simpa only [min_eq_right hp, min_eq_right (hp.trans (Nat.le_succ p))] using ih r
    have hpr : p + 1 ≤ r / 2 := by omega
    rw [min_eq_left hpr]
    have hrmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hr)
    have hl : UniformBound a p (coefficient (r + 2)) :=
      (ih (r + 2)).weaken (by omega)
    have hq : UniformBound a p (fun m g => quadratic r (fun j => coefficient j m g)) := by
      unfold quadratic
      apply UniformBound.sum
      intro i hi
      have hir := mem_range.mp hi
      by_cases hi₀ : Even i
      · exact UniformBound.of_zero fun m g _ hg _ => by
          simp [coefficient, response_even_deriv_eq_zero hg hi₀]
      by_cases hi₁ : Even (r - i + 1)
      · exact UniformBound.of_zero fun m g _ hg _ => by
          simp [coefficient, response_even_deriv_eq_zero hg hi₁]
      have hmod₀ := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hi₀)
      have hmod₁ := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hi₁)
      exact (((ih i).const_mul _).mul (ih (r - i + 1))).weaken (by omega)
    have hc : UniformBound a p (fun m g => cubic r (fun j => coefficient j m g)) := by
      simp only [cubic, mul_sum]
      apply UniformBound.sum
      intro i hi
      apply UniformBound.sum
      intro j hj
      have hir := mem_range.mp hi
      have hjr := mem_range.mp hj
      by_cases hi₀ : Even i
      · exact UniformBound.of_zero fun m g _ hg _ => by
          simp [coefficient, response_even_deriv_eq_zero hg hi₀]
      by_cases hj₀ : Even j
      · exact UniformBound.of_zero fun m g _ hg _ => by
          simp [coefficient, response_even_deriv_eq_zero hg hj₀]
      by_cases hk₀ : Even (r - i - j)
      · exact UniformBound.of_zero fun m g _ hg _ => by
          simp [coefficient, response_even_deriv_eq_zero hg hk₀]
      have himod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hi₀)
      have hjmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hj₀)
      have hkmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hk₀)
      exact (((ih i).const_mul _).mul (((ih j).const_mul _).mul (ih (r - i - j)))).weaken (by omega)
    have h := ((hl.add (hq.const_mul 3)).add hc).mul (UniformBound.coupling a)
    apply UniformBound.mass_cancel ha
    refine (h.const_mul (-1)).congr fun m g _ hg _ => ?_
    have heq := coefficient_recursion (m := m) hg r
    rw [ite_eq_right (by omega : r ≠ 1)] at heq
    linear_combination -heq

private theorem coefficient_low_orders {m g : ℝ} (hg : 0 < g) :
    let c := fun j => coefficient j m g
    m * c 1 + g * (c 3 + 3 * c 1 ^ 2) = 1 ∧
    m * c 3 + g * (c 5 + 12 * c 1 * c 3 + 6 * c 1 ^ 3) = 0 ∧
    m * c 5 + g * (c 7 + 18 * c 1 * c 5 + 30 * c 3 ^ 2 + 60 * c 1 ^ 2 * c 3) = 0 := by
  have he {r : ℕ} (hr : Even r) : coefficient r m g = 0 := response_even_deriv_eq_zero hg hr
  have h0 := he (r := 0) (by decide)
  have h2 := he (r := 2) (by decide)
  have h4 := he (r := 4) (by decide)
  have h6 := he (r := 6) (by decide)
  have h₁ := coefficient_recursion (m := m) hg 1
  have h₃ := coefficient_recursion (m := m) hg 3
  have h₅ := coefficient_recursion (m := m) hg 5
  dsimp only at h₁ h₃ h₅ ⊢
  norm_num [quadratic, cubic, sum_range_succ, Nat.choose, h0, h2, h4, h6] at h₁ h₃ h₅
  exact ⟨by linear_combination h₁, by linear_combination h₃, by linear_combination h₅⟩

private theorem coefficient_at_order {a : ℝ} (ha : 0 < a) (r : ℕ) :
    UniformBound a (r / 2) (coefficient r) := by
  simpa only [min_self] using coefficient_order ha (r / 2) r

private theorem variance_error {a : ℝ} (ha : 0 < a) :
    UniformBound a 1 (fun m g => 1 - m * coefficient 1 m g) := by
  have h₁ : UniformBound a 0 (coefficient 1) := coefficient_at_order ha 1
  have h₃ : UniformBound a 0 (coefficient 3) := (coefficient_at_order ha 3).weaken (by decide)
  have h := (UniformBound.coupling a).mul (h₃.add ((h₁.pow_zero_order 2).const_mul 3))
  refine h.congr fun m g _ hg _ => ?_
  have hrec := (coefficient_low_orders (m := m) hg).1
  dsimp only at hrec
  linear_combination hrec

private noncomputable def fourthError (m g : ℝ) : ℝ :=
  -coefficient 3 m g - 6 * g * coefficient 1 m g ^ 4

private theorem fourth_error {a : ℝ} (ha : 0 < a) : UniformBound a 2 fourthError := by
  have h₁ : UniformBound a 0 (coefficient 1) := coefficient_at_order ha 1
  have h₃ : UniformBound a 1 (coefficient 3) := coefficient_at_order ha 3
  have h₅ : UniformBound a 1 (coefficient 5) := (coefficient_at_order ha 5).weaken (by decide)
  have hg := UniformBound.coupling a
  have hleft := hg.mul (h₅.add ((h₁.mul h₃).const_mul 12))
  have hright := ((hg.mul (h₁.pow_zero_order 3)).mul (variance_error ha)).const_mul 6
  apply UniformBound.mass_cancel ha
  refine (hleft.add hright).congr fun m g _ hg _ => ?_
  have hrec := (coefficient_low_orders (m := m) hg).2.1
  dsimp only [fourthError] at hrec ⊢
  linear_combination hrec

private theorem sixth_error {a : ℝ} (ha : 0 < a) :
    UniformBound a 3 (fun m g => coefficient 5 m g - 360 * g ^ 2 * coefficient 1 m g ^ 7) := by
  have h₁ : UniformBound a 0 (coefficient 1) := coefficient_at_order ha 1
  have h₃ : UniformBound a 1 (coefficient 3) := coefficient_at_order ha 3
  have h₅ : UniformBound a 2 (coefficient 5) := coefficient_at_order ha 5
  have h₇ : UniformBound a 2 (coefficient 7) := (coefficient_at_order ha 7).weaken (by decide)
  have hg := UniformBound.coupling a
  have hleft := (hg.mul ((h₇.add ((h₁.mul h₅).const_mul 18)).add ((h₃.mul h₃).const_mul 30))).const_mul (-1)
  have hmid := ((hg.mul (h₁.pow_zero_order 2)).mul (fourth_error ha)).const_mul 60
  have hright := (((hg.mul hg).mul (h₁.pow_zero_order 6)).mul (variance_error ha)).const_mul 360
  apply UniformBound.mass_cancel ha
  refine ((hleft.add hmid).add hright).congr fun m g _ hg _ => ?_
  have hrec := (coefficient_low_orders (m := m) hg).2.2
  dsimp only [fourthError] at hrec ⊢
  linear_combination -hrec

private theorem signed_eq {m g : ℝ} (hg : 0 < g) {k : ℕ} (hk : 1 ≤ k) :
    signedCumulant (law m g) (fun _ : Fin (2 * k) => ()) = (-1 : ℝ) ^ (k - 1) * coefficient (2 * k - 1) m g := by
  have h (l : ℕ) (hl : 0 < l) : coefficient (l - 1) m g =
      jointCumulant (law m g) (fun (_ : Fin l) => spin) := by
    cases l with
    | zero => omega
    | succ r => exact response_deriv_eq_cumulant hg r
  rw [signedCumulant, Fintype.card_fin, show 2 * k / 2 = k by omega, h (2 * k) (by omega)]
  rfl

end OneSpin

open OneSpin in
/-- The uniform cumulant estimates for a single spin (e.flow.onespin, paper lines 1951–1954). -/
public theorem oneSpinCumulants : OneSpinCumulants.Stmt := by
  intro a A ha n hn
  obtain ⟨Cn, _, hCn⟩ := coefficient_at_order ha (2 * n - 1)
  obtain ⟨C₄, _, hC₄⟩ := fourth_error ha
  obtain ⟨C₆, _, hC₆⟩ := sixth_error ha
  let C := max Cn (max C₄ C₆)
  refine ⟨C, fun m hm g hg => ?_⟩
  let v (k : ℕ) := signedCumulant (law m g) (fun _ : Fin (2 * k) => ())
  change HasExpMoments (law m g) ∧ |v n| ≤ C * g ^ (n - 1) ∧
    |v 2 - 6 * g * v 1 ^ 4| ≤ C * g ^ 2 ∧ |v 3 - 360 * g ^ 2 * v 1 ^ 7| ≤ C * g ^ 3
  have hv (k : ℕ) (hk : 1 ≤ k) : v k = (-1 : ℝ) ^ (k - 1) * coefficient (2 * k - 1) m g := signed_eq hg.1 hk
  refine ⟨hasExpMoments hg.1, ?_, ?_, ?_⟩
  · rw [hv n hn, abs_mul, abs_neg_one_pow, one_mul]
    have h := hCn m g hm.1 hg.1 hg.2
    rw [show (2 * n - 1) / 2 = n - 1 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hg.1.le _))
  · have h := hC₄ m g hm.1 hg.1 hg.2
    rw [hv 2 (by decide), hv 1 (by decide)]
    norm_num [fourthError] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left C₄ C₆).trans (le_max_right Cn _)) (pow_nonneg hg.1.le _))
  · have h := hC₆ m g hm.1 hg.1 hg.2
    rw [hv 3 (by decide), hv 1 (by decide)]
    norm_num at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right C₄ C₆).trans (le_max_right Cn _)) (pow_nonneg hg.1.le _))

end Phi44Eps.Proofs
