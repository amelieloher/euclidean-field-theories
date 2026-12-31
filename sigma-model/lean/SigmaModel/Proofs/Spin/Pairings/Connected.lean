module

public import SigmaModel.Statements.Spin.Pairings
import SigmaModel.Proofs.Bg.Gauss2.Wick.Connected
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SpinConnectedPairings

The affine Gaussian expansion and weighted sums of connected pairings at L3489,
L3693–L3698 and L3727.
-/

public section

open Classical Finset MeasureTheory
open SigmaModel.Bg

namespace SigmaModel

noncomputable section

namespace SpinPairings

variable {r : ℕ} {n : Fin r → ℕ} {I : Type} [Fintype I] [DecidableEq I]

private abbrev Labels (n : Fin r → ℕ) := (j : Fin r) → Fin (n j) → I
private abbrev Mask (n : Fin r → ℕ) := (j : Fin r) → Finset (Fin (n j))
private abbrev Terms (n : Fin r → ℕ) (I : Type) := (j : Fin r) →
  (Fin (n j) → I) × Finset (Fin (n j))

/-- In each group the mask selects the occurrences taken from the centred field. -/
private abbrev Active (t : Mask n) := Σ j : Fin r, {i : Fin (n j) // i ∈ t j}

private def leg (t : Mask n) :
    Fin (Fintype.card (Active t)) ≃ Active t :=
  (Fintype.equivFin _).symm

private def group (t : Mask n) (i : Fin (Fintype.card (Active t))) : Fin r :=
  (leg t i).1

private def label (v : Labels (I := I) n) (t : Mask n)
    (i : Fin (Fintype.card (Active t))) : I :=
  v (leg t i).1 (leg t i).2.1

private def pairings (t : Mask n) :=
  (univ : Finset (Finpartition (univ : Finset (Fin (Fintype.card (Active t)))))).filter
    (fun π => IsPairing π ∧ ConnectsGroups (group t) π)

omit [Fintype I] [DecidableEq I] in
private theorem group_prod (v : Labels (I := I) n) (t : Mask n) (j : Fin r) (z : I → ℝ) :
    (∏ i ∈ univ.filter (fun i => group t i = j), z (label v t i)) =
      ∏ i ∈ t j, z (v j i) := by
  symm
  refine Finset.prod_bij (fun i hi => (leg t).symm ⟨j, ⟨i, hi⟩⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by simp [group]⟩
  · intro i hi l hl h
    have e := congrArg (leg t) h
    simpa only [Equiv.apply_symm_apply, Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq,
      true_and] using e
  · intro i hi
    have h : (leg t i).1 = j := (mem_filter.mp hi).2
    generalize he : leg t i = w at h ⊢
    rcases w with ⟨l, a, ha⟩
    change l = j at h
    subst l
    exact ⟨a, ha, (leg t).symm_apply_eq.mpr he.symm⟩
  · intro i hi
    unfold label
    rw [(leg t).apply_symm_apply]

private def centered {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (z : X) : ℝ := f z - ∫ x, f x ∂μ

private def meanWeight {a : ℕ} (m : I → ℝ) (v : Fin a → I) (s : Finset (Fin a)) : ℝ :=
  ∏ i ∈ sᶜ, m (v i)

omit [DecidableEq I] in
private theorem affine_eval {a : ℕ} (m z : I → ℝ) (A : (Fin a → I) → ℝ) :
    spinWickEval A (m + z) =
      ∑ u : (Fin a → I) × Finset (Fin a),
        (A u.1 * meanWeight m u.1 u.2) * ∏ i ∈ u.2, z (u.1 i) := by
  rw [Fintype.sum_prod_type]
  unfold spinWickEval
  refine sum_congr rfl fun v _ => ?_
  simp only [Pi.add_apply, add_comm (m _), Fintype.prod_add, mul_sum, meanWeight]
  exact sum_congr rfl fun s _ => by ring

private theorem affine_center {a : ℕ} (P : Matrix I I ℝ) (m z : I → ℝ)
    (A : (Fin a → I) → ℝ) :
    centered (gaussianCoords 0 P) (fun x => spinWickEval A (m + x)) z =
      ∑ u : (Fin a → I) × Finset (Fin a),
        (A u.1 * meanWeight m u.1 u.2) *
          centered (gaussianCoords 0 P) (fun x => ∏ i ∈ u.2, x (u.1 i)) z := by
  simp only [centered, affine_eval]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, ← sum_sub_distrib, ← mul_sub]
  · intro u _
    exact (WickPairings.integrable_coordProduct P u.1 u.2).const_mul _

private theorem monomial_expansion (P : Matrix I I ℝ) (hP : P.PosSemidef)
    (hr : r = 2 ∨ r = 3) (v : Labels (I := I) n) (t : Mask n) :
    let μ := gaussianCoords 0 P
    let F := fun z => ∏ j, centered μ (fun x => ∏ i ∈ t j, x (v j i)) z
    Integrable F μ ∧ (∫ z, F z ∂μ) =
      ∑ π ∈ pairings t, pairingWeight P (label v t) π := by
  have h := WickConnected.proof P hP _ _ (label v t) (group t) hr
  dsimp only at h ⊢
  simp_rw [group_prod v t] at h
  exact h.2

private def coefficient (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) (m : I → ℝ)
    (u : Terms n I) : ℝ :=
  ∏ j, A j (u j).1 * meanWeight m (u j).1 (u j).2

private theorem affine_expansion (P : Matrix I I ℝ) (hP : P.PosSemidef)
    (hr : r = 2 ∨ r = 3) (m : I → ℝ) (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) :
    let μ := gaussianCoords 0 P
    (∫ z, ∏ j, centered μ (fun x => spinWickEval (A j) (m + x)) z ∂μ) =
      ∑ u : Terms n I, coefficient A m u *
        ∑ π ∈ pairings (fun j => (u j).2),
          pairingWeight P (label (fun j => (u j).1) (fun j => (u j).2)) π := by
  intro μ
  simp only [μ, affine_center P, Fintype.prod_sum, prod_mul_distrib]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun u _ => ?_
    rw [integral_const_mul, (monomial_expansion P hP hr (fun j => (u j).1)
      (fun j => (u j).2)).2]
    rw [coefficient, prod_mul_distrib]
  · intro u _
    exact (monomial_expansion P hP hr (fun j => (u j).1) (fun j => (u j).2)).1.const_mul _

private theorem centered_translate (P : Matrix I I ℝ) (m : I → ℝ)
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) :
    (∫ z, ∏ j, centered (gaussianCoords m P) (spinWickEval (A j)) z ∂gaussianCoords m P) =
      ∫ z, ∏ j, centered (gaussianCoords 0 P) (fun x => spinWickEval (A j) (m + x)) z
        ∂gaussianCoords 0 P := by
  have hT : Measurable (fun z : I → ℝ => m + z) := by fun_prop
  have hA (j : Fin r) : Measurable (spinWickEval (A j)) := by
    unfold spinWickEval
    fun_prop
  have hF : Measurable (fun z => ∏ j,
      centered (gaussianCoords m P) (spinWickEval (A j)) z) := by
    unfold centered
    fun_prop
  have hm (j : Fin r) : (∫ x, spinWickEval (A j) x ∂gaussianCoords m P) =
      ∫ x, spinWickEval (A j) (m + x) ∂gaussianCoords 0 P := by
    rw [← Homotopy.gaussian_coords_translate m P]
    exact integral_map hT.aemeasurable (hA j).aestronglyMeasurable
  calc
    _ = ∫ z, ∏ j, centered (gaussianCoords m P) (spinWickEval (A j)) (m + z)
        ∂gaussianCoords 0 P := by
      have h := integral_map (μ := gaussianCoords 0 P) hT.aemeasurable
        hF.aestronglyMeasurable
      rw [Homotopy.gaussian_coords_translate m P] at h
      exact h
    _ = _ := by simp only [centered, hm]


/-- A connected pairing crosses the cut separating any one group from the others. -/
private theorem crosses {a : ℕ} (g : Fin a → Fin r)
    {π : Finpartition (univ : Finset (Fin a))} (hc : ConnectsGroups g π)
    (hr : 2 ≤ r) (j : Fin r) :
    ∃ b ∈ π.parts, ∃ i ∈ b, ∃ l ∈ b, g i = j ∧ g l ≠ j := by
  by_contra h
  have hclosed (b : Finset (Fin a)) (hb : b ∈ π.parts) :
      (∀ i ∈ b, g i ∈ ({j} : Finset (Fin r))) ∨
        (∀ i ∈ b, g i ∉ ({j} : Finset (Fin r))) := by
    by_cases hi : ∃ i ∈ b, g i = j
    · obtain ⟨i, hi, hij⟩ := hi
      left
      intro l hl
      exact mem_singleton.mpr (by_contra fun hlj => h ⟨b, hb, i, hi, l, hl, hij, hlj⟩)
    · right
      exact fun i hbi hj => hi ⟨i, hbi, mem_singleton.mp hj⟩
  rcases hc {j} hclosed with he | he
  · simp at he
  · have hj := congrArg card he
    simp at hj
    omega

private def kernel (d : I → I → ℝ) (η : ℝ) (P : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => Real.exp (η * d i j) * |P i j|

private def spread {a : ℕ} (d : I → I → ℝ) (v : Fin a → I) (q : I) : ℝ :=
  ∑ i, d q (v i)

private def length {a : ℕ} (d : I → I → ℝ) (v : Fin a → I) (b : Finset (Fin a)) : ℝ :=
  if h : b.Nonempty then d (v (b.min' h)) (v (b.max' h)) else 0

private def totalLength (d : I → I → ℝ) (v : Labels (I := I) n) (q : Fin r → I)
    (t : Mask n) (π : Finpartition (univ : Finset (Fin (Fintype.card (Active t))))) : ℝ :=
  (∑ j, spread d (v j) (q j)) + ∑ b ∈ π.parts, length d (label v t) b

omit [Fintype I] [DecidableEq I] in
private theorem pair_length {a : ℕ} (d : I → I → ℝ) (hs : ∀ i j, d i j = d j i)
    (v : Fin a → I) (i l : Fin a) :
    length d v {i, l} = d (v i) (v l) := by
  rw [length, dite_eq_left (insert_nonempty _ _), min'_pair, max'_pair]
  rcases le_total i l with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, hs]

private theorem pair_of_two_mem {a : ℕ} {b : Finset (Fin a)}
    (hcard : b.card = 2) {i l : Fin a} (hi : i ∈ b) (hl : l ∈ b) (hne : i ≠ l) :
    b = {i, l} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hi (singleton_subset_iff.mpr hl)
  · simpa [hne] using hcard.le

omit [Fintype I] [DecidableEq I] in
private theorem no_four_groups (hr : r ≤ 3) {a b c e : Fin r} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hec : e ≠ c) : e = a ∨ e = b := by
  by_contra h
  push Not at h
  have hs : ({e, c, a, b} : Finset (Fin r)).card ≤ r := by
    simpa only [Fintype.card_fin] using card_le_univ ({e, c, a, b} : Finset (Fin r))
  simp [card_insert_of_notMem, hec, h.1, h.2, hca, hcb, hab] at hs
  omega

omit [Fintype I] [DecidableEq I] in
private theorem center_distance (hr : r ≤ 3) (d : I → I → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (q : Fin r → I)
    (S : ℝ) (hS : 0 ≤ S)
    (hnear : ∀ a, ∃ b, a ≠ b ∧ d (q a) (q b) ≤ 3 * S) (a c : Fin r) :
    d (q a) (q c) ≤ 6 * S := by
  obtain ⟨b, hab, hb⟩ := hnear a
  by_cases hca : c = a
  · subst c
    rw [hd]
    linarith
  by_cases hcb : c = b
  · subst c
    linarith
  obtain ⟨e, hce, he⟩ := hnear c
  rcases no_four_groups hr hab hca hcb hce.symm with hea | heb
  · rw [hea] at he
    rw [hs]
    linarith
  · rw [heb] at he
    have h := ht (q a) (q b) (q c)
    rw [hs (q b) (q c)] at h
    linarith

omit [Fintype I] [DecidableEq I] in
/-- The total displacement bounds paths between centres and from a centre to any leg. -/
private theorem length_bounds (hr : r = 2 ∨ r = 3) (d : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (v : Labels (I := I) n) (q : Fin r → I)
    (t : Mask n) (π : Finpartition (univ : Finset (Fin (Fintype.card (Active t)))))
    (hπ : π ∈ pairings t) :
    let S := totalLength d v q t π
    0 ≤ S ∧ (∀ a b, d (q a) (q b) ≤ 6 * S) ∧
      ∀ a b i, d (q a) (v b i) ≤ 7 * S := by
  intro S
  obtain ⟨hp, hc⟩ := (mem_filter.mp hπ).2
  have hSpread j : 0 ≤ spread d (v j) (q j) := sum_nonneg fun i _ => hn _ _
  have hLength b : 0 ≤ length d (label v t) b := by
    unfold length
    split
    · exact hn _ _
    · exact le_rfl
  have hS : 0 ≤ S := add_nonneg (sum_nonneg fun j _ => hSpread j)
    (sum_nonneg fun b _ => hLength b)
  have hleg j i : d (q j) (v j i) ≤ S :=
    ((single_le_sum (fun l _ => hn (q j) (v j l)) (mem_univ i)).trans
      (single_le_sum (fun l _ => hSpread l) (mem_univ j))).trans
      (le_add_of_nonneg_right (sum_nonneg fun b _ => hLength b))
  have hNear a : ∃ b, a ≠ b ∧ d (q a) (q b) ≤ 3 * S := by
    obtain ⟨b, hb, i, hi, l, hl, hia, hla⟩ := crosses (group t) hc (by omega) a
    have he : b = {i, l} := pair_of_two_mem (hp b hb) hi hl (by
      intro h
      exact hla (h ▸ hia))
    have hEdge : length d (label v t) b ≤ S :=
      (single_le_sum (fun b _ => hLength b) hb).trans
        (le_add_of_nonneg_left (sum_nonneg fun j _ => hSpread j))
    rw [he, pair_length d hs] at hEdge
    have hi' : d (q a) (label v t i) ≤ S := by
      rw [← hia]
      exact hleg _ (leg t i).2.1
    have hl' : d (q (group t l)) (label v t l) ≤ S := hleg _ (leg t l).2.1
    refine ⟨group t l, hla.symm, ?_⟩
    have h₁ := ht (q a) (label v t i) (q (group t l))
    have h₂ := ht (label v t i) (label v t l) (q (group t l))
    rw [hs (label v t l)] at h₂
    linarith
  have hCenters := center_distance (by omega : r ≤ 3) d hs hd ht q S hS hNear
  exact ⟨hS, hCenters, fun a b i => by
    have h := ht (q a) (q b) (v b i)
    linarith [hCenters a b, hleg b i]⟩


private theorem exponential_budget (η : ℝ) (hη : 0 < η) (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ S : ℝ, 0 ≤ S → (1 + 7 * S) ^ p ≤ B * Real.exp (η / 2 * S) := by
  let δ : ℝ := η / (2 * ((p : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let R : ℝ := 1 + 7 / δ
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R ^ p, pow_pos hR _, fun S hS => ?_⟩
  have he : 1 ≤ Real.exp (δ * S) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hδ.le hS)
  have hlin := Real.add_one_le_exp (δ * S)
  have hbase : 1 + 7 * S ≤ R * Real.exp (δ * S) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show δ * S ≤ Real.exp (δ * S) by linarith) (show 0 ≤ 7 / δ by positivity)
    have heq : 7 / δ * (δ * S) = 7 * S := by field_simp
    rw [heq] at hmul
    dsimp [R]
    rw [add_mul, one_mul]
    linarith
  have hsmall : δ * (p : ℝ) ≤ η / 2 := by
    have hh : δ * ((p : ℝ) + 1) = η / 2 := by
      dsimp [δ]
      field_simp
    linarith
  calc
    _ ≤ (R * Real.exp (δ * S)) ^ p := pow_le_pow_left₀ (by positivity) hbase _
    _ = R ^ p * Real.exp (δ * (p : ℝ) * S) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsmall hS)) (by positivity)

private def degree (n : Fin r → ℕ) : ℕ := ∑ j, n j

private theorem parts_card {t : Mask n}
    (π : Finpartition (univ : Finset (Fin (Fintype.card (Active t))))) :
    π.parts.card ≤ degree n := by
  apply π.card_parts_le_card.trans
  simp only [card_univ, Fintype.card_fin, Fintype.card_sigma, degree]
  exact sum_le_sum fun j _ =>
    (Fintype.card_subtype_le (fun i : Fin (n j) => i ∈ t j)).trans_eq (Fintype.card_fin _)

private def anchorWeight {a : ℕ} (d : I → I → ℝ) (η : ℝ) (q : I)
    (A : (Fin a → I) → ℝ) (v : Fin a → I) : ℝ :=
  |A v| * Real.exp (η * spread d v q)

omit [Fintype I] [DecidableEq I] in
private theorem mean_prod_bound (d : I → I → ℝ) (k : ℕ) (m : I → ℝ) (o : I) (A₀ : ℝ)
    (hA₀ : 1 ≤ A₀) (hm : ∀ i, |m i| ≤ A₀ * (1 + d o i) ^ k)
    (v : Labels (I := I) n) (t : Mask n) (S : ℝ) (hS : 0 ≤ S)
    (hv : ∀ j i, d o (v j i) ≤ 7 * S) (hn : ∀ i j, 0 ≤ d i j) :
    (∏ j, |meanWeight m (v j) (t j)|) ≤ A₀ ^ degree n * (1 + 7 * S) ^ (k * degree n) := by
  let E := A₀ * (1 + 7 * S) ^ k
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le hA₀ (one_le_pow₀ (by linarith))
  have hterm (j : Fin r) (i : Fin (n j)) : |m (v j i)| ≤ E :=
    (hm _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hn o (v j i)])
      (by linarith [hv j i]) _) (by linarith))
  unfold meanWeight
  simp only [abs_prod]
  calc
    _ ≤ ∏ j, E ^ n j := by
      refine prod_le_prod₀ (fun j _ => prod_nonneg fun i _ => abs_nonneg _) (fun j _ => ?_)
      calc
        _ ≤ ∏ _i ∈ (t j)ᶜ, E := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hterm j i)
        _ = E ^ ((t j)ᶜ).card := prod_const _
        _ ≤ _ := pow_le_pow_right₀ hE (by simpa using card_le_univ ((t j)ᶜ))
    _ = _ := by rw [prod_pow_eq_pow_sum, ← show degree n = ∑ j, n j from rfl,
      show E = A₀ * (1 + 7 * S) ^ k from rfl, mul_pow, pow_mul]

omit [Fintype I] [DecidableEq I] in
private theorem weighted_pairing {a : ℕ} (d : I → I → ℝ) (η : ℝ) (P : Matrix I I ℝ)
    (v : Fin a → I) (π : Finpartition (univ : Finset (Fin a))) :
    |pairingWeight P v π| * Real.exp (η * ∑ b ∈ π.parts, length d v b) =
      pairingWeight (kernel d η P) v π := by
  simp only [pairingWeight, mul_sum, Real.exp_sum, abs_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  by_cases h : b.Nonempty
  · simp [h, length, kernel, mul_comm]
  · simp [h, length]

omit [DecidableEq I] in
private theorem kernel_row_bound (d : I → I → ℝ) (η K : ℝ) (P : Matrix I I ℝ)
    (hrow : ∀ i, ∑ j, kernel d η P i j ≤ K) (i j : I) :
    kernel d η P i j ≤ max 1 K :=
  (single_le_sum (fun l _ => show 0 ≤ kernel d η P i l from
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (mem_univ j)).trans
    ((hrow i).trans (le_max_right _ _))

omit [DecidableEq I] in
private theorem weighted_product_bound (d : I → I → ℝ) (η K : ℝ) (P : Matrix I I ℝ)
    (hrow : ∀ i, ∑ j, kernel d η P i j ≤ K)
    (v : Labels (I := I) n) (t : Mask n)
    (π : Finpartition (univ : Finset (Fin (Fintype.card (Active t)))))
    {s : Finset (Finset (Fin (Fintype.card (Active t))))} (hs : s ⊆ π.parts) :
    (∏ b ∈ s, WickPairings.blockWeight (kernel d η P) (label v t) b) ≤
      max 1 K ^ degree n := by
  have hn b : 0 ≤ WickPairings.blockWeight (kernel d η P) (label v t) b := by
    unfold WickPairings.blockWeight
    split
    · unfold kernel
      positivity
    · exact zero_le_one
  calc
    _ ≤ ∏ _b ∈ s, max 1 K := by
      refine prod_le_prod₀ (fun b _ => hn b) (fun b _ => ?_)
      unfold WickPairings.blockWeight
      split
      · exact kernel_row_bound d η K P hrow _ _
      · exact le_max_left _ _
    _ = max 1 K ^ s.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) ((card_le_card hs).trans (parts_card π))


omit [Fintype I] [DecidableEq I] in
private theorem term_bound (hr : r = 2 ∨ r = 3) (d : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (η : ℝ) (hη : 0 < η)
    (P : Matrix I I ℝ) (m : I → ℝ) (k : ℕ) (A₀ B : ℝ)
    (hA₀ : 1 ≤ A₀) (hB : 0 < B)
    (hBudget : ∀ S : ℝ, 0 ≤ S → (1 + 7 * S) ^ (k * degree n) ≤ B * Real.exp (η / 2 * S))
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) (v : Labels (I := I) n)
    (q : Fin r → I) (a b : Fin r) (hm : ∀ i, |m i| ≤ A₀ * (1 + d (q a) i) ^ k)
    (t : Mask n) (π : Finpartition (univ : Finset (Fin (Fintype.card (Active t)))))
    (hπ : π ∈ pairings t)
    (G : ℝ) (hG : 0 ≤ G) (hWeighted : pairingWeight (kernel d η P) (label v t) π ≤ G) :
    |coefficient A m (fun j => (v j, t j)) * pairingWeight P (label v t) π| ≤
      (B * A₀ ^ degree n * Real.exp (-(η / 12) * d (q a) (q b))) *
        ((∏ j, anchorWeight d η (q j) (A j) (v j)) * G) := by
  let S := totalLength d v q t π
  have h := length_bounds hr d hn hs hd ht v q t π hπ
  have hA : 0 ≤ A₀ := by linarith
  have hmean := (mean_prod_bound d k m (q a) A₀ hA₀ hm v t S h.1 (h.2.2 a) hn).trans
    (mul_le_mul_of_nonneg_left (hBudget S h.1) (pow_nonneg hA _))
  have hdecay : Real.exp (-(η / 2) * S) ≤ Real.exp (-(η / 12) * d (q a) (q b)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr (h.2.1 a b))]
  have hw : (∏ j, anchorWeight d η (q j) (A j) (v j)) =
      (∏ j, |A j (v j)|) * Real.exp (η * ∑ j, spread d (v j) (q j)) := by
    simp only [anchorWeight, prod_mul_distrib, mul_sum, Real.exp_sum]
  have hexp : Real.exp (η * (∑ j, spread d (v j) (q j))) *
      Real.exp (η * ∑ b ∈ π.parts, length d (label v t) b) *
        Real.exp (-(η / 2) * S) = Real.exp (η / 2 * S) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [S, totalLength]
    ring
  calc
    _ ≤ ((∏ j, |A j (v j)|) * (A₀ ^ degree n * (B * Real.exp (η / 2 * S)))) *
        |pairingWeight P (label v t) π| := by
      simp only [coefficient, abs_mul, abs_prod, prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmean (prod_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)
    _ = (B * A₀ ^ degree n) *
        ((∏ j, anchorWeight d η (q j) (A j) (v j)) *
          pairingWeight (kernel d η P) (label v t) π * Real.exp (-(η / 2) * S)) := by
      rw [hw, ← weighted_pairing, ← hexp]
      ring
    _ ≤ (B * A₀ ^ degree n) * ((∏ j, anchorWeight d η (q j) (A j) (v j)) * G *
        Real.exp (-(η / 12) * d (q a) (q b))) := by
      have hweights : 0 ≤ ∏ j, anchorWeight d η (q j) (A j) (v j) :=
        prod_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hWeighted hweights) hdecay
          (Real.exp_pos _).le (mul_nonneg hweights hG))
        (mul_nonneg hB.le (pow_nonneg hA _))
    _ = _ := by ring

private def centeredProduct (P : Matrix I I ℝ) (m : I → ℝ)
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) : ℝ :=
  ∫ z, ∏ j, centered (gaussianCoords m P) (spinWickEval (A j)) z ∂gaussianCoords m P

private theorem abs_sum_pairs {α : Type*} [Fintype α] {β : α → Type*}
    (s : (a : α) → Finset (β a)) (f : (a : α) → β a → ℝ) :
    |∑ a, ∑ b ∈ s a, f a b| ≤ ∑ a, ∑ b ∈ s a, |f a b| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs (f a) (s a))

omit [DecidableEq I] in
private theorem rearrange_terms {β : Mask n → Type*}
    (s : (t : Mask n) → Finset (β t)) (f : (t : Mask n) → β t → Labels (I := I) n → ℝ) :
    (∑ u : Terms n I, ∑ π ∈ s (fun j => (u j).2), f _ π (fun j => (u j).1)) =
      ∑ t : Mask n, ∑ π ∈ s t, ∑ v : Labels (I := I) n, f t π v := by
  let e : Terms n I ≃ Mask n × Labels (I := I) n :=
    ⟨fun u => (fun j => (u j).2, fun j => (u j).1), fun x j => (x.2 j, x.1 j),
      fun u => by funext j; exact Prod.eta _, fun _ => rfl⟩
  calc
    _ = ∑ x : Mask n × Labels (I := I) n, ∑ π ∈ s x.1, f x.1 π x.2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun t _ => sum_comm (s := univ) (t := s t)

private theorem absolute_expansion (P : Matrix I I ℝ) (hP : P.PosSemidef)
    (hr : r = 2 ∨ r = 3) (m : I → ℝ) (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) :
    |centeredProduct P m A| ≤ ∑ t : Mask n, ∑ π ∈ pairings t, ∑ v : Labels (I := I) n,
      |coefficient A m (fun j => (v j, t j)) * pairingWeight P (label v t) π| := by
  rw [centeredProduct, centered_translate, affine_expansion P hP hr]
  simp only [mul_sum]
  have h := abs_sum_pairs (fun u : Terms n I => pairings (fun j => (u j).2))
    (fun u π => coefficient A m u *
      pairingWeight P (label (fun j => (u j).1) (fun j => (u j).2)) π)
  refine h.trans_eq ?_
  exact rearrange_terms pairings
    (fun t π v => |coefficient A m (fun j => (v j, t j)) * pairingWeight P (label v t) π|)



omit [DecidableEq I] in
private theorem anchor_sum (d : I → I → ℝ) (η : ℝ) (q : Fin r → I)
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) :
    (∑ v : Labels (I := I) n, ∏ j, anchorWeight d η (q j) (A j) (v j)) =
      ∏ j, spinWickAnchor d η (q j) (A j) :=
  (Fintype.prod_sum _).symm

/-- Fixing the insertion endpoint allows its tuple sum to use a single covariance row. -/
private theorem incident_sum {a : ℕ} (d : I → I → ℝ) (η K M : ℝ) (P : Matrix I I ℝ)
    (hrow : ∀ x, ∑ y, kernel d η P x y ≤ K) (hM : 0 ≤ M)
    (D : (Fin a → I) → ℝ) (hD : ∀ x, spinWickIncident d η x D ≤ M)
    (i : Fin a) (x : I) :
    (∑ v, anchorWeight d η (v i) D v * kernel d η P x (v i)) ≤ K * M := by
  rw [← sum_fiberwise univ (fun v : Fin a → I => v i)]
  calc
    _ ≤ ∑ y, kernel d η P x y * M := by
      refine sum_le_sum fun y _ => ?_
      have hf (v : Fin a → I) (hv : v ∈ univ.filter (fun v => v i = y)) :
          anchorWeight d η (v i) D v * kernel d η P x (v i) =
            kernel d η P x y * anchorWeight d η y D v := by
        rw [(mem_filter.mp hv).2, mul_comm]
      rw [sum_congr rfl hf, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold kernel; positivity)
      apply (sum_le_sum_of_subset_of_nonneg _ _).trans (hD y)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨i, hv⟩
      · intro v _ _
        positivity
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow x) hM

private theorem prod_split {F : Type*} [CommMonoid F] (j : Fin r) (f : Fin r → F) :
    (∏ g, f g) = f j * ∏ g : {g // g ≠ j}, f g := by
  rw [← Finset.prod_subtype (univ.erase j) (fun g => by simp) f,
    mul_prod_erase _ _ (mem_univ j)]

private theorem insertion_sum (d : I → I → ℝ) (η K M : ℝ) (P : Matrix I I ℝ)
    (hrow : ∀ x, ∑ y, kernel d η P x y ≤ K) (hM : 0 ≤ M) (q : Fin r → I)
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ))
    (j l : Fin r) (hl : l ≠ j) (i : Fin (n j)) (h : Fin (n l))
    (hD : ∀ x, spinWickIncident d η x (A j) ≤ M) :
    (∑ v : Labels (I := I) n,
      ((∏ g, anchorWeight d η (Function.update q j (v j i) g) (A g) (v g)) *
        kernel d η P (v l h) (v j i))) ≤
      K * M * ∏ g : {g // g ≠ j}, spinWickAnchor d η (q g) (A g) := by
  let W (v : (g : {g // g ≠ j}) → Fin (n g) → I) :=
    ∏ g : {g // g ≠ j}, anchorWeight d η (q g) (A g) (v g)
  let e := Equiv.piSplitAt j (fun g => Fin (n g) → I)
  rw [Fintype.sum_equiv e _ (fun x =>
    W x.2 * (anchorWeight d η (x.1 i) (A j) x.1 * kernel d η P (x.2 ⟨l, hl⟩ h) (x.1 i)))]
  · rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ v, W v * (K * M) := by
        refine sum_le_sum fun v _ => ?_
        change (∑ w : Fin (n j) → I,
          W v * (anchorWeight d η (w i) (A j) w * kernel d η P (v ⟨l, hl⟩ h) (w i))) ≤ _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (incident_sum d η K M P hrow hM
          (A j) hD i (v ⟨l, hl⟩ h)) (prod_nonneg fun _ _ => by unfold anchorWeight; positivity)
      _ = _ := by
        rw [← sum_mul, mul_comm]
        exact congrArg _ (Fintype.prod_sum _).symm
  · intro v
    rw [prod_split j]
    have hw : (∏ g : {g // g ≠ j},
        anchorWeight d η (Function.update q j (v j i) g) (A g) (v g)) =
        ∏ g : {g // g ≠ j}, anchorWeight d η (q g) (A g) (v g) := by
      refine prod_congr rfl fun g _ => ?_
      rw [Function.update_of_ne g.property]
    simp only [Function.update_self, hw, e, Equiv.piSplitAt_apply, W]
    ring

private def pairingCount (n : Fin r → ℕ) : ℝ :=
  ∑ t : Mask n, (pairings t).card

private theorem finish_bound (P : Matrix I I ℝ) (hP : P.PosSemidef) (hr : r = 2 ∨ r = 3)
    (m : I → ℝ) (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (t : Mask n) π, π ∈ pairings t →
      (∑ v : Labels (I := I) n,
        |coefficient A m (fun j => (v j, t j)) * pairingWeight P (label v t) π|) ≤ C) :
    |centeredProduct P m A| ≤ (1 + pairingCount n) * C := by
  apply (absolute_expansion P hP hr m A).trans
  calc
    _ ≤ ∑ t : Mask n, ∑ _π ∈ pairings t, C :=
      sum_le_sum fun t _ => sum_le_sum fun π hπ => h t π hπ
    _ = pairingCount n * C := by simp only [pairingCount, sum_const, nsmul_eq_mul, sum_mul]
    _ ≤ _ := le_add_of_nonneg_left hC |>.trans_eq (by ring)


private theorem anchored_bound (hr : r = 2 ∨ r = 3) (d : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (η K : ℝ) (hη : 0 < η)
    (P : Matrix I I ℝ) (hP : P.PosSemidef) (hrow : ∀ x, ∑ y, kernel d η P x y ≤ K)
    (m : I → ℝ) (k : ℕ) (A₀ B : ℝ) (hA₀ : 1 ≤ A₀) (hB : 0 < B)
    (hBudget : ∀ S : ℝ, 0 ≤ S → (1 + 7 * S) ^ (k * degree n) ≤ B * Real.exp (η / 2 * S))
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) (q : Fin r → I) (a b : Fin r)
    (hm : ∀ i, |m i| ≤ A₀ * (1 + d (q a) i) ^ k) :
    |centeredProduct P m A| ≤
      ((1 + pairingCount n) * B * max 1 K ^ degree n) * A₀ ^ degree n *
        Real.exp (-(η / 12) * d (q a) (q b)) * ∏ g, spinWickAnchor d η (q g) (A g) := by
  let T := B * A₀ ^ degree n * Real.exp (-(η / 12) * d (q a) (q b))
  let G := max 1 K ^ degree n
  have hA : 0 ≤ A₀ := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hN : ∀ g, 0 ≤ spinWickAnchor d η (q g) (A g) := fun g =>
    sum_nonneg fun v _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  apply (finish_bound P hP hr m A
    (C := T * ((∏ g, spinWickAnchor d η (q g) (A g)) * G))
    (mul_nonneg hT (mul_nonneg (prod_nonneg fun g _ => hN g) hG)) ?_).trans_eq
  · ring
  · intro t π hπ
    calc
      _ ≤ ∑ v : Labels (I := I) n, T * ((∏ j, anchorWeight d η (q j) (A j) (v j)) * G) :=
        sum_le_sum fun v _ => term_bound hr d hn hs hd ht η hη P m k A₀ B hA₀ hB hBudget
          A v q a b hm t π hπ G hG (weighted_product_bound d η K P hrow v t π Subset.rfl)
      _ = _ := by rw [← mul_sum, ← sum_mul, anchor_sum]

omit [DecidableEq I] in
private theorem attachment_bound (d : I → I → ℝ) (hs : ∀ i j, d i j = d j i)
    (η K : ℝ) (P : Matrix I I ℝ) (hP : P.PosSemidef)
    (hrow : ∀ x, ∑ y, kernel d η P x y ≤ K)
    (v : Labels (I := I) n) (t : Mask n)
    (π : Finpartition (univ : Finset (Fin (Fintype.card (Active t)))))
    {b : Finset (Fin (Fintype.card (Active t)))} (hb : b ∈ π.parts) (i l) (he : b = {l, i}) :
    pairingWeight (kernel d η P) (label v t) π ≤
      max 1 K ^ degree n * kernel d η P (label v t l) (label v t i) := by
  have hS : (kernel d η P).IsSymm := by
    ext x y
    change kernel d η P y x = kernel d η P x y
    rw [kernel, kernel, hs y x, hP.isHermitian.isSymm.apply]
  change (∏ b ∈ π.parts, WickPairings.blockWeight (kernel d η P) (label v t) b) ≤ _
  rw [← prod_erase_mul _ _ hb, he, WickPairings.blockWeight_pair _ hS]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold kernel; positivity)
  rw [← he]
  exact weighted_product_bound d η K P hrow v t π (erase_subset _ _)

private theorem inserted_bound (hr : r = 2 ∨ r = 3) (d : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (η K : ℝ) (hη : 0 < η) (hK : 0 < K)
    (P : Matrix I I ℝ) (hP : P.PosSemidef) (hrow : ∀ x, ∑ y, kernel d η P x y ≤ K)
    (m : I → ℝ) (k : ℕ) (A₀ B M : ℝ) (hA₀ : 1 ≤ A₀) (hB : 0 < B) (hM : 0 ≤ M)
    (hBudget : ∀ S : ℝ, 0 ≤ S → (1 + 7 * S) ^ (k * degree n) ≤ B * Real.exp (η / 2 * S))
    (A : (j : Fin r) → ((Fin (n j) → I) → ℝ)) (q : Fin r → I) (a b j : Fin r)
    (ha : a ≠ j) (hb : b ≠ j) (hm : ∀ i, |m i| ≤ A₀ * (1 + d (q a) i) ^ k)
    (hD : ∀ x, spinWickIncident d η x (A j) ≤ M) :
    |centeredProduct P m A| ≤
      ((1 + pairingCount n) * B * max 1 K ^ degree n * K) * A₀ ^ degree n *
        Real.exp (-(η / 12) * d (q a) (q b)) *
          ((∏ g : {g // g ≠ j}, spinWickAnchor d η (q g) (A g)) * M) := by
  let T := B * A₀ ^ degree n * Real.exp (-(η / 12) * d (q a) (q b))
  let G := max 1 K ^ degree n
  have hA : 0 ≤ A₀ := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hN : ∀ g, 0 ≤ spinWickAnchor d η (q g) (A g) := fun g =>
    sum_nonneg fun v _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  apply (finish_bound P hP hr m A
    (C := T * G * (K * M * ∏ g : {g // g ≠ j}, spinWickAnchor d η (q g) (A g)))
    (mul_nonneg (mul_nonneg hT hG)
      (mul_nonneg (mul_nonneg hK.le hM) (prod_nonneg fun g _ => hN g))) ?_).trans_eq
  · ring
  · intro t π hπ
    obtain ⟨hp, hc⟩ := (mem_filter.mp hπ).2
    obtain ⟨s, hs', i, hi, l, hl, hij, hlj⟩ := crosses (group t) hc (by omega) j
    have he : s = {l, i} := pair_of_two_mem (hp s hs') hl hi (by
      intro he
      exact hlj (he.symm ▸ hij))
    subst j
    let i' := (leg t i).2.1
    let l' := (leg t l).2.1
    let Q (v : Labels (I := I) n) := Function.update q (group t i) (v (group t i) i')
    let U (v : Labels (I := I) n) := ∏ g, anchorWeight d η (Q v g) (A g) (v g)
    let V (v : Labels (I := I) n) := kernel d η P (label v t l) (label v t i)
    have hQ (v) : Q v a = q a ∧ Q v b = q b :=
      ⟨Function.update_of_ne ha _ _, Function.update_of_ne hb _ _⟩
    have hTerm (v : Labels (I := I) n) :
        |coefficient A m (fun j => (v j, t j)) * pairingWeight P (label v t) π| ≤
          (T * G) * (U v * V v) := by
      have hv : 0 ≤ V v := by dsimp [V, kernel]; positivity
      have hh := term_bound hr d hn hs hd ht η hη P m k A₀ B hA₀ hB hBudget A v (Q v) a b
        (by simpa only [(hQ v).1] using hm) t π hπ (G * V v) (mul_nonneg hG hv)
        (attachment_bound d hs η K P hP hrow v t π hs' i l he)
      rw [(hQ v).1, (hQ v).2] at hh
      exact hh.trans_eq (by change T * (U v * (G * V v)) = _; ring)
    calc
      _ ≤ ∑ v : Labels (I := I) n, (T * G) * (U v * V v) := sum_le_sum fun v _ => hTerm v
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (insertion_sum d η K M P hrow hM q A _ _ hlj i' l' hD) (mul_nonneg hT hG)


private def degrees₂ (a b : ℕ) : Fin 2 → ℕ := ![a, b]
private def degrees₃ (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

private def tests₂ {a b : ℕ} (A : (Fin a → I) → ℝ) (B : (Fin b → I) → ℝ) :
    (j : Fin 2) → (Fin (degrees₂ a b j) → I) → ℝ :=
  Fin.cons A (Fin.cons B (fun i => i.elim0))

private def tests₃ {a b c : ℕ} (A : (Fin a → I) → ℝ) (B : (Fin b → I) → ℝ)
    (D : (Fin c → I) → ℝ) : (j : Fin 3) → (Fin (degrees₃ a b c j) → I) → ℝ :=
  Fin.cons A (Fin.cons B (Fin.cons D (fun i => i.elim0)))

private theorem product₂ {a b : ℕ} (P : Matrix I I ℝ) (m : I → ℝ)
    (A : (Fin a → I) → ℝ) (B : (Fin b → I) → ℝ) :
    centeredProduct P m (tests₂ A B) =
      spinWickMoment (gaussianCoords m P) (spinWickEval A) (spinWickEval B) none := by
  unfold centeredProduct spinWickMoment
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private theorem product₃ {a b c : ℕ} (P : Matrix I I ℝ) (m : I → ℝ)
    (A : (Fin a → I) → ℝ) (B : (Fin b → I) → ℝ) (D : (Fin c → I) → ℝ) :
    centeredProduct P m (tests₃ A B D) =
      spinWickMoment (gaussianCoords m P) (spinWickEval A) (spinWickEval B)
        (some (spinWickEval D)) := by
  unfold centeredProduct spinWickMoment
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
  rfl

omit [DecidableEq I] in
private theorem test_anchors₃ {a b c : ℕ} (d : I → I → ℝ) (η : ℝ) (o o' : I)
    (A : (Fin a → I) → ℝ) (B : (Fin b → I) → ℝ) (D : (Fin c → I) → ℝ) :
    (∏ g : {g : Fin 3 // g ≠ 2},
      spinWickAnchor d η ((![o, o', o] : Fin 3 → I) g) (tests₃ A B D g)) =
      spinWickAnchor d η o A * spinWickAnchor d η o' B := by
  rw [← Finset.prod_subtype ({0, 1} : Finset (Fin 3)) (fun g => by fin_cases g <;> decide)
    (fun g => spinWickAnchor d η ((![o, o', o] : Fin 3 → I) g) (tests₃ A B D g))]
  rw [prod_insert (by decide), prod_singleton]
  rfl

omit [DecidableEq I] in
private theorem test_anchor₂ {a c : ℕ} (d : I → I → ℝ) (η : ℝ) (o : I)
    (A : (Fin a → I) → ℝ) (D : (Fin c → I) → ℝ) :
    (∏ g : {g : Fin 2 // g ≠ 1},
      spinWickAnchor d η o (tests₂ A D g)) = spinWickAnchor d η o A := by
  rw [← Finset.prod_subtype ({0} : Finset (Fin 2)) (fun g => by fin_cases g <;> decide)
    (fun g => spinWickAnchor d η o (tests₂ A D g)), prod_singleton]
  rfl

private theorem pairingCount_nonneg (n : Fin r → ℕ) : 0 ≤ pairingCount n :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

end SpinPairings

open SpinPairings in
theorem SpinConnectedPairings.proof : SpinConnectedPairings.Stmt := by
  intro m₁ m₂ m₃ k η K hη hK
  let n₂ := degrees₂ m₁ m₂
  let n₃ := degrees₃ m₁ m₂ m₃
  let nD := degrees₂ m₁ m₃
  obtain ⟨B₂, hB₂, hb₂⟩ := exponential_budget η hη (k * degree n₂)
  obtain ⟨B₃, hB₃, hb₃⟩ := exponential_budget η hη (k * degree n₃)
  obtain ⟨BD, hBD, hbD⟩ := exponential_budget η hη (k * degree nD)
  let C₂ := (1 + pairingCount n₂) * B₂ * max 1 K ^ degree n₂
  let C₃ := (1 + pairingCount n₃) * B₃ * max 1 K ^ degree n₃ * K
  let CD := (1 + pairingCount nD) * BD * max 1 K ^ degree nD * K
  let C := C₂ + C₃ + CD
  have hcount₂ := pairingCount_nonneg n₂
  have hcount₃ := pairingCount_nonneg n₃
  have hcountD := pairingCount_nonneg nD
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  have hCD : 0 < CD := by dsimp [CD]; positivity
  refine ⟨η / 12, C, by positivity, by dsimp [C]; positivity, ?_⟩
  intro I _ _ d hd hdiag htri o o' P m A₀ hP hA₀ hrow hm A B D M hM hD
  dsimp only
  have hn i j := (hd i j).1
  have hs i j := (hd i j).2
  let N₁ := spinWickAnchor d η o A
  let N₂ := spinWickAnchor d η o' B
  let decay := Real.exp (-(η / 12) * d o o')
  have hA₀' : 0 ≤ A₀ := by linarith
  have hN₁ : 0 ≤ N₁ := sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hN₂ : 0 ≤ N₂ := sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hdecay : 0 ≤ decay := (Real.exp_pos _).le
  have he₂ : degree n₂ = m₁ + m₂ := by
    simp only [degree, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have he₃ : degree n₃ = m₁ + m₂ + m₃ := by
    simp only [degree, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
    rfl
  have heD : degree nD = m₁ + m₃ := by
    simp only [degree, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have h₂ := anchored_bound (Or.inl rfl) d hn hs hdiag htri η K hη P hP hrow
    m k A₀ B₂ hA₀ hB₂ hb₂ (tests₂ A B) ![o, o'] 0 1 hm
  change _ ≤ C₂ * A₀ ^ degree n₂ * _ * _ at h₂
  rw [product₂, he₂] at h₂
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at h₂
  change _ ≤ C₂ * A₀ ^ (m₁ + m₂) * decay * (N₁ * N₂) at h₂
  have h₃ := inserted_bound (Or.inr rfl) d hn hs hdiag htri η K hη hK P hP hrow
    m k A₀ B₃ M hA₀ hB₃ hM hb₃ (tests₃ A B D) ![o, o', o] 0 1 2
    (by decide) (by decide) hm hD
  change _ ≤ C₃ * A₀ ^ degree n₃ * _ * _ at h₃
  rw [product₃, he₃, test_anchors₃] at h₃
  change _ ≤ C₃ * A₀ ^ (m₁ + m₂ + m₃) * decay * (N₁ * N₂ * M) at h₃
  have h₄ := inserted_bound (Or.inl rfl) d hn hs hdiag htri η K hη hK P hP hrow
    m k A₀ BD M hA₀ hBD hM hbD (tests₂ A D) (fun _ => o) 0 0 1
    (by decide) (by decide) hm hD
  change _ ≤ CD * A₀ ^ degree nD * _ * _ at h₄
  rw [product₂, heD, test_anchor₂] at h₄
  simp only [hdiag, mul_zero, Real.exp_zero, mul_one] at h₄
  have hc₂ : C₂ ≤ C := by dsimp [C]; linarith
  have hc₃ : C₃ ≤ C := by dsimp [C]; linarith
  have hcD : CD ≤ C := by dsimp [C]; linarith
  refine ⟨h₂.trans ?_, h₃.trans ?_, h₄.trans ?_⟩
  · change C₂ * A₀ ^ (m₁ + m₂) * decay * (N₁ * N₂) ≤
      C * N₁ * N₂ * A₀ ^ (m₁ + m₂) * decay
    calc
      _ ≤ C * A₀ ^ (m₁ + m₂) * decay * (N₁ * N₂) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₂ (pow_nonneg hA₀' _)) hdecay) (mul_nonneg hN₁ hN₂)
      _ = _ := by ring
  · change C₃ * A₀ ^ (m₁ + m₂ + m₃) * decay * (N₁ * N₂ * M) ≤
      C * N₁ * N₂ * M * A₀ ^ (m₁ + m₂ + m₃) * decay
    calc
      _ ≤ C * A₀ ^ (m₁ + m₂ + m₃) * decay * (N₁ * N₂ * M) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₃ (pow_nonneg hA₀' _)) hdecay)
          (mul_nonneg (mul_nonneg hN₁ hN₂) hM)
      _ = _ := by ring
  · change CD * A₀ ^ (m₁ + m₃) * (N₁ * M) ≤ C * N₁ * M * A₀ ^ (m₁ + m₃)
    calc
      _ ≤ C * A₀ ^ (m₁ + m₃) * (N₁ * M) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcD (pow_nonneg hA₀' _)) (mul_nonneg hN₁ hM)
      _ = _ := by ring


end

end SigmaModel
