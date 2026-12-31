module

public import SigmaModel.Proofs.Step.FormalBounds.CoefficientNorm
public import SigmaModel.Proofs.Step.FormalBounds.WickHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted norms of the finite Wick polynomials (L1930–L1932, L1943, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open MvPolynomial

variable {X X' : Type}

/-- The norm of a polynomial is a finite absolute coefficient sum. -/
@[expose] noncomputable def polynomialMass (ω : Leg X X' → ℝ) (p : WickPolynomial X X') : ℝ :=
  ∑ m ∈ p.support, |p.coeff m| * monomialWeight ω m

theorem polynomialMass_nonneg {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (p : WickPolynomial X X') : 0 ≤ polynomialMass ω p :=
  Finset.sum_nonneg fun m _ =>
    mul_nonneg (abs_nonneg _) (zero_le_one.trans (monomialWeight_one_le hω m))

theorem polynomialMass_le {ω : Leg X X' → ℝ} {p : WickPolynomial X X'} {N : ℝ}
    (h : Gram.NormLe (p : Gram X X') ω N) : polynomialMass ω p ≤ N := by
  simpa only [polynomialMass, monomialWeight, coeff_coe] using h.2 p.support

theorem normLe_polynomialMass {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (p : WickPolynomial X X') : Gram.NormLe (p : Gram X X') ω (polynomialMass ω p) := by
  classical
  refine ⟨fun a => zero_le_one.trans (hω a), fun S => ?_⟩
  let f := fun m => |p.coeff m| * monomialWeight ω m
  change (∑ m ∈ S, f m) ≤ ∑ m ∈ p.support, f m
  calc
    _ ≤ ∑ m ∈ S ∪ p.support, f m := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun m _ _ =>
        mul_nonneg (abs_nonneg _) (zero_le_one.trans (monomialWeight_one_le hω m)))
    _ = _ := (Finset.sum_subset Finset.subset_union_right
      (fun m _ hm => by simp [f, notMem_support_iff.mp hm])).symm

theorem polynomialMass_monomial {ω : Leg X X' → ℝ} (m : Monomial X X') (c : ℝ) :
    polynomialMass ω (MvPolynomial.monomial m c) = |c| * monomialWeight ω m := by
  classical
  by_cases hc : c = 0
  · simp [hc, polynomialMass]
  · simp [polynomialMass, support_monomial, hc]

theorem normLe_poly_sum {ι : Type*} {ω : Leg X X' → ℝ} {F : ι → WickPolynomial X X'}
    {b : ι → ℝ} (hω : ∀ a, 0 ≤ ω a) (S : Finset ι)
    (hF : ∀ i ∈ S, Gram.NormLe ((F i : WickPolynomial X X') : Gram X X') ω (b i)) :
    Gram.NormLe ((∑ i ∈ S, F i : WickPolynomial X X') : Gram X X') ω (∑ i ∈ S, b i) := by
  change Gram.NormLe (coeToMvPowerSeries.ringHom (∑ i ∈ S, F i)) ω _
  rw [map_sum]
  exact normLe_sum hω S hF

theorem letterWeight_one_le {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (s : Sym2 (Leg X X')) : 1 ≤ letterWeight ω s := by
  induction s using Sym2.ind with
  | _ a b => exact one_le_mul_of_one_le_of_one_le (hω a) (hω b)

private theorem weight_single (ω : Leg X X' → ℝ) (s : Sym2 (Leg X X')) :
    monomialWeight ω (Finsupp.single s 1) = letterWeight ω s := by
  classical
  simp [monomialWeight, Finsupp.prod_single_index]

private theorem derivative_monomial_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (s : Sym2 (Leg X X')) (m : Monomial X X') (c : ℝ) :
    Gram.NormLe (pderiv s (MvPolynomial.monomial m c) : Gram X X') ω
      (|c| * (m s : ℝ) * monomialWeight ω m / letterWeight ω s) := by
  classical
  rw [pderiv_monomial, coe_monomial]
  have hw : 0 < letterWeight ω s := zero_lt_one.trans_le (letterWeight_one_le hω s)
  by_cases hm : m s = 0
  · simp only [hm, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    simpa using normLe_zero (fun a => zero_le_one.trans (hω a))
  · have he : m - Finsupp.single s 1 + Finsupp.single s 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm))
    have hw' := monomialWeight_add ω (m - Finsupp.single s 1) (Finsupp.single s 1)
    rw [he, weight_single] at hw'
    have h := normLe_monomial (fun a => zero_le_one.trans (hω a))
      (m - Finsupp.single s 1) (c * (m s : ℝ))
    convert h using 1
    rw [hw', abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m s))]
    field_simp [hw.ne']

private theorem derivative_mass_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (s : Sym2 (Leg X X')) (p : WickPolynomial X X') :
    letterWeight ω s * polynomialMass ω (pderiv s p) ≤
      ∑ m ∈ p.support, |p.coeff m| * (m s : ℝ) * monomialWeight ω m := by
  classical
  have hw : 0 < letterWeight ω s := zero_lt_one.trans_le (letterWeight_one_le hω s)
  have he : pderiv s p = ∑ m ∈ p.support, pderiv s (MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  have h : Gram.NormLe (pderiv s p : Gram X X') ω
      (∑ m ∈ p.support, |p.coeff m| * (m s : ℝ) * monomialWeight ω m / letterWeight ω s) := by
    rw [he]
    exact normLe_poly_sum (fun a => zero_le_one.trans (hω a)) p.support
      (fun m _ => derivative_monomial_bound hω s m (p.coeff m))
  have h' := polynomialMass_le h
  rw [← Finset.sum_div] at h'
  exact (mul_comm (letterWeight ω s) _).trans_le ((le_div_iff₀ hw).mp h')

private theorem sum_exponents_le (p : WickPolynomial X X') (m : Monomial X X')
    (hm : m ∈ p.support) (S : Finset (Sym2 (Leg X X'))) :
    (∑ s ∈ S, (m s : ℝ)) ≤ p.totalDegree := by
  classical
  have h : (∑ s ∈ S, m s) ≤ m.sum (fun _ k => k) := by
    calc
      _ ≤ ∑ s ∈ S ∪ m.support, m s :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
      _ = _ := (Finset.sum_subset Finset.subset_union_right
        (fun s _ hs => Finsupp.notMem_support_iff.mp hs)).symm
  exact_mod_cast h.trans (le_totalDegree hm)

theorem derivative_sum_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (p : WickPolynomial X X') (S : Finset (Sym2 (Leg X X'))) {D : ℕ}
    (hD : p.totalDegree ≤ D) :
    (∑ s ∈ S, letterWeight ω s * polynomialMass ω (pderiv s p)) ≤ D * polynomialMass ω p := by
  classical
  calc
    _ ≤ ∑ s ∈ S, ∑ m ∈ p.support, |p.coeff m| * (m s : ℝ) * monomialWeight ω m :=
      Finset.sum_le_sum fun s _ => derivative_mass_bound hω s p
    _ = ∑ m ∈ p.support, |p.coeff m| * monomialWeight ω m * ∑ s ∈ S, (m s : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ m ∈ p.support, |p.coeff m| * monomialWeight ω m * D := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left ((sum_exponents_le p m hm S).trans (by exact_mod_cast hD))
        (mul_nonneg (abs_nonneg _) (zero_le_one.trans (monomialWeight_one_le hω m)))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]; rfl

private theorem derivative_degree_le (s : Sym2 (Leg X X')) (p : WickPolynomial X X') :
    (pderiv s p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  have hc : p.coeff (m + Finsupp.single s 1) ≠ 0 := by
    intro hz
    have h := mem_support_iff.mp hm
    simp [coeff_pderiv, hz] at h
  have h := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index] at h
  · exact (Nat.le_add_right _ _).trans h
  · rfl

theorem legCov_bound {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ x y, |C x y| ≤ B) (a b : Leg X X') : |legCov C a b| ≤ B := by
  cases a <;> cases b <;> simp only [legCov, abs_zero, hB]
  rename_i x y
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [abs_add_le (C x y) (C y x), hC x y, hC y x]

private theorem trace_bound {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ x y, |C x y| ≤ B) (n : ℕ) (s : Sym2 (Leg X X')) :
    |letterTrace n C s| ≤ n * B := by
  induction s using Sym2.ind with
  | _ a b =>
    change |(n : ℝ) * legCov C a b| ≤ _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (legCov_bound hB hC a b) (Nat.cast_nonneg _)

private theorem joined_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (a b c d : Leg X X') :
    Gram.NormLe (legCov C a c • letter b d) ω (B * (ω a * ω b) * (ω c * ω d)) := by
  apply normLe_mono (normLe_smul (normLe_letter hω b d) (legCov C a c))
  have hb : 0 ≤ ω b := zero_le_one.trans (hω b)
  have hd : 0 ≤ ω d := zero_le_one.trans (hω d)
  have h1 := le_mul_of_one_le_left hb (hω a)
  have h2 := le_mul_of_one_le_left hd (hω c)
  calc
    _ ≤ B * (ω b * ω d) := mul_le_mul_of_nonneg_right (legCov_bound hB hC a c)
      (mul_nonneg hb hd)
    _ ≤ B * ((ω a * ω b) * (ω c * ω d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hd (zero_le_one.trans
        (one_le_mul_of_one_le_of_one_le (hω a) (hω b)))) hB
    _ = _ := by ring

theorem letterJoin_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (s t : Sym2 (Leg X X')) :
    Gram.NormLe (letterJoin C s t : Gram X X') ω (4 * B * letterWeight ω s * letterWeight ω t) := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk, coe_add, coe_smul]
      have h1 := joined_norm hω hB hC a b c d
      have h2 := joined_norm hω hB hC a b d c
      have h3 := joined_norm hω hB hC b a c d
      have h4 := joined_norm hω hB hC b a d c
      have h := normLe_add (normLe_add (normLe_add h1 h2) h3) h4
      change Gram.NormLe (legCov C a c • letter b d + legCov C a d • letter b c +
        legCov C b c • letter a d + legCov C b d • letter a c) ω
        (4 * B * (ω a * ω b) * (ω c * ω d))
      convert h using 1
      ring

private theorem trace_sum_mass {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) :
    Gram.NormLe ((∑ s ∈ p.vars, letterTrace n C s • pderiv s p : WickPolynomial X X') :
      Gram X X') ω (n * B * (D * polynomialMass ω p)) := by
  let b := fun s => n * B * (letterWeight ω s * polynomialMass ω (pderiv s p))
  have h (s : Sym2 (Leg X X')) : Gram.NormLe
      ((letterTrace n C s • pderiv s p : WickPolynomial X X') : Gram X X') ω (b s) := by
    rw [coe_smul]
    apply normLe_mono (normLe_smul (normLe_polynomialMass hω _) _)
    have h1 := trace_bound hB hC n s
    have h2 := letterWeight_one_le hω s
    dsimp [b]
    calc
      _ ≤ n * B * polynomialMass ω (pderiv s p) := mul_le_mul_of_nonneg_right h1
        (polynomialMass_nonneg hω _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (polynomialMass_nonneg hω _) h2) (mul_nonneg (Nat.cast_nonneg _) hB)
  apply normLe_mono (normLe_poly_sum (fun a => zero_le_one.trans (hω a)) p.vars (fun s _ => h s))
  simp only [b, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (derivative_sum_bound hω p p.vars hD)
    (mul_nonneg (Nat.cast_nonneg _) hB)

private theorem second_derivative_sum_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (p : WickPolynomial X X') (S : Finset (Sym2 (Leg X X'))) {D : ℕ} (hD : p.totalDegree ≤ D) :
    (∑ s ∈ S, ∑ t ∈ S, letterWeight ω s * letterWeight ω t *
      polynomialMass ω (pderiv s (pderiv t p))) ≤ D * D * polynomialMass ω p := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ t ∈ S, letterWeight ω t * ∑ s ∈ S,
        letterWeight ω s * polynomialMass ω (pderiv s (pderiv t p)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ t ∈ S, letterWeight ω t * (D * polynomialMass ω (pderiv t p)) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (derivative_sum_bound hω _ S
        ((derivative_degree_le t p).trans hD)) (zero_le_one.trans (letterWeight_one_le hω t))
    _ = D * ∑ t ∈ S, letterWeight ω t * polynomialMass ω (pderiv t p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ D * (D * polynomialMass ω p) :=
      mul_le_mul_of_nonneg_left (derivative_sum_bound hω p S hD) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem join_sum_mass {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) :
    Gram.NormLe ((∑ s ∈ p.vars, ∑ t ∈ p.vars,
      letterJoin C s t * pderiv s (pderiv t p) : WickPolynomial X X') : Gram X X')
      ω (4 * B * (D * D * polynomialMass ω p)) := by
  let b := fun s t => 4 * B * letterWeight ω s * letterWeight ω t *
    polynomialMass ω (pderiv s (pderiv t p))
  have h (s t : Sym2 (Leg X X')) : Gram.NormLe
      ((letterJoin C s t * pderiv s (pderiv t p) : WickPolynomial X X') : Gram X X')
        ω (b s t) := by
    rw [coe_mul]
    exact normLe_mul (letterJoin_bound hω hB hC s t) (normLe_polynomialMass hω _)
  have hnon : ∀ a, 0 ≤ ω a := fun a => zero_le_one.trans (hω a)
  apply normLe_mono (normLe_poly_sum hnon p.vars (b := fun s => ∑ t ∈ p.vars, b s t)
    (fun s _ => normLe_poly_sum hnon p.vars (fun t _ => h s t)))
  calc
    _ = 4 * B * ∑ s ∈ p.vars, ∑ t ∈ p.vars, letterWeight ω s * letterWeight ω t *
        polynomialMass ω (pderiv s (pderiv t p)) := by
      simp only [Finset.mul_sum, b]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (second_derivative_sum_bound hω p p.vars hD)
      (by positivity)

/-- A single heat operation has a uniform weighted norm bound on bounded-degree polynomials. -/
theorem heat_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) :
    polynomialMass ω (gramHeat n C p) ≤
      (n * B * D + 2 * B * (D : ℝ) ^ 2) * polynomialMass ω p := by
  apply polynomialMass_le
  unfold gramHeat
  rw [coe_add, coe_smul]
  apply normLe_mono (normLe_add (trace_sum_mass hω hB hC n p hD)
    (normLe_smul (join_sum_mass hω hB hC p hD) (1 / 2)))
  norm_num
  ring_nf
  exact le_rfl

open Classical in
private theorem outer_monomial (m : Monomial X X') (c : ℝ) :
    aeval (fun s => if IsOuter s then MvPolynomial.X s else 0) (MvPolynomial.monomial m c) =
      if ∀ s ∈ m.support, IsOuter s then MvPolynomial.monomial m c else 0 := by
  classical
  rw [aeval_monomial]
  split
  · rename_i h
    rw [monomial_eq, algebraMap_eq]
    congr 1
    unfold Finsupp.prod
    exact Finset.prod_congr rfl fun s hs => by simp only [ite_eq_left (h s hs)]
  · rename_i h
    push Not at h
    obtain ⟨s, hs, hn⟩ := h
    have hz : (m.prod fun i k => (if IsOuter i then MvPolynomial.X i else
        (0 : WickPolynomial X X')) ^ k) = 0 := by
      unfold Finsupp.prod
      apply Finset.prod_eq_zero hs
      simp only [ite_eq_right hn, zero_pow (Finsupp.mem_support_iff.mp hs)]
    rw [hz, mul_zero]

open Classical in
theorem outer_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a) (p : WickPolynomial X X') :
    polynomialMass ω (aeval (fun s => if IsOuter s then MvPolynomial.X s else 0) p) ≤
      polynomialMass ω p := by
  classical
  apply polynomialMass_le
  have he : aeval (fun s => if IsOuter s then (MvPolynomial.X s : WickPolynomial X X') else 0) p =
      ∑ m ∈ p.support, aeval (fun s => if IsOuter s then (MvPolynomial.X s : WickPolynomial X X')
        else 0)
        (MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [he]
  apply normLe_poly_sum (fun a => zero_le_one.trans (hω a)) p.support
  intro m hm
  rw [outer_monomial]
  split
  · rw [coe_monomial]
    exact normLe_monomial (fun a => zero_le_one.trans (hω a)) m _
  · rw [coe_zero]
    exact normLe_mono (normLe_zero (fun a => zero_le_one.trans (hω a)))
      (mul_nonneg (abs_nonneg _) (zero_le_one.trans (monomialWeight_one_le hω m)))

/-- A uniform constant for the finite heat exponential on degree at most D. -/
@[expose] noncomputable def wickConstant (n D : ℕ) (B : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (D + 1), (k.factorial : ℝ)⁻¹ *
    (n * B * D + 2 * B * (D : ℝ) ^ 2) ^ k

private theorem heat_iterate_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) (k : ℕ) :
    polynomialMass ω ((gramHeat n C)^[k] p) ≤
      (n * B * D + 2 * B * (D : ℝ) ^ 2) ^ k * polynomialMass ω p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    let M := (n : ℝ) * B * D + 2 * B * (D : ℝ) ^ 2
    have hM : 0 ≤ M := by dsimp [M]; positivity
    calc
      _ ≤ M * polynomialMass ω ((gramHeat n C)^[k] p) :=
        heat_norm hω hB hC n _ ((heat_iterate_degree n C k p).trans hD)
      _ ≤ M * (M ^ k * polynomialMass ω p) := mul_le_mul_of_nonneg_left ih hM
      _ = _ := by ring

private theorem polyMean_mass {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) :
    polynomialMass ω (polyMean n C p) ≤ wickConstant n D B * polynomialMass ω p := by
  classical
  rw [polyMean_fixed n C p D hD]
  apply (outer_norm hω _).trans
  apply polynomialMass_le
  rw [wickConstant, Finset.sum_mul]
  apply normLe_poly_sum (fun a => zero_le_one.trans (hω a)) _
  intro k _
  rw [coe_smul]
  apply normLe_mono (normLe_smul (normLe_polynomialMass hω _) _)
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (heat_iterate_norm hω hB hC n p hD k)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem polyMean_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) :
    Gram.NormLe (polyMean n C p : Gram X X') ω (wickConstant n D B * polynomialMass ω p) :=
  normLe_mono (normLe_polynomialMass hω (polyMean n C p)) (polyMean_mass hω hB hC n p hD)

end SigmaModel.FormalBoundsEstimates
