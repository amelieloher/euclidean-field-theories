module

public import Phi44Eps.Proofs.S10.Compare.Linear
public import Phi44Eps.Proofs.S10.Compare.Trees
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The degree calculus of two laws

Paper `paper/phi44eps.tex`, lines 3680–3690. All quantities of two laws are families over an index `j` (the parameters, the two laws, the length). `e j` is the size of `ε`, and `N j` is the size of the difference. A pair of numbers
`u`, `u'` has the size `i` and the degree `k` if `|u|, |u'| ≤ C e^i` and `|u - u'| ≤ C e^k N` with a constant that does not depend on `j` (`CloseNum`). The same for measures on configurations with the norm `‖·‖` (`CloseConfig`), and for
laws of displacements with `‖·‖₁` for the size and `‖·‖` for the difference (`CloseLaw`). Products, contacts, joins and trees add sizes, and the degree is the least one of the sums in the product rule.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps

variable {ι : Type*} {e N : ι → ℝ≥0∞} {i k i' k' n r m : ℕ}

/-- Two families of numbers of size `i`, with a difference of degree `k`. -/
@[expose] def CloseNum (e N : ι → ℝ≥0∞) (i k : ℕ) (u u' : ι → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, ‖u j‖ₑ ≤ C * e j ^ i ∧ ‖u' j‖ₑ ≤ C * e j ^ i ∧ ‖u j - u' j‖ₑ ≤ C * (e j ^ k * N j)

/-- Two families of measures on configurations of size `i`, with a difference of degree `k`. -/
@[expose] def CloseConfig (e N : ι → ℝ≥0∞) (i k : ℕ) (μ μ' : ι → SignedMeasure (Fin m → Space)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, configNorm (μ j) ≤ C * e j ^ i ∧ configNorm (μ' j) ≤ C * e j ^ i ∧ configNorm (μ j - μ' j) ≤ C * (e j ^ k * N j)

/-- Two families of laws of displacements of size `i` in `‖·‖₁`, with a difference of degree `k` in `‖·‖`. -/
@[expose] def CloseLaw (e N : ι → ℝ≥0∞) (i k : ℕ) (η η' : ι → SignedMeasure Space) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, dOne (η j) ≤ C * e j ^ i ∧ dOne (η' j) ≤ C * e j ^ i ∧ displacementNorm (η j - η' j) ≤ C * (e j ^ k * N j)

/-! ### Lower degrees -/

private theorem pow_mono (he : ∀ j, e j ≤ 1) (h : n ≤ i) (C : ℝ≥0∞) (j : ι) : C * e j ^ i ≤ C * e j ^ n := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' (he j) h)

private theorem pow_mono' (he : ∀ j, e j ≤ 1) (h : r ≤ k) (C : ℝ≥0∞) (j : ι) : C * (e j ^ k * N j) ≤ C * (e j ^ r * N j) :=
  mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_right_of_le_one' (he j) h) le_rfl)

theorem CloseConfig.mono (he : ∀ j, e j ≤ 1) {μ μ' : ι → SignedMeasure (Fin m → Space)} (h : CloseConfig e N i k μ μ') (hn : n ≤ i) (hr : r ≤ k) : CloseConfig e N n r μ μ' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun j => ⟨(h j).1.trans (pow_mono he hn C j), (h j).2.1.trans (pow_mono he hn C j), (h j).2.2.trans (pow_mono' he hr C j)⟩⟩

/-! ### Numbers -/

theorem CloseNum.add {u u' v v' : ι → ℝ} (h : CloseNum e N i k u u') (h' : CloseNum e N i k v v') : CloseNum e N i k (fun j => u j + v j) fun j => u' j + v' j := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun j => ?_⟩
  simp only [add_mul, add_sub_add_comm]
  exact ⟨(enorm_add_le _ _).trans (add_le_add (h j).1 (h' j).1), (enorm_add_le _ _).trans (add_le_add (h j).2.1 (h' j).2.1), (enorm_add_le _ _).trans (add_le_add (h j).2.2 (h' j).2.2)⟩

theorem CloseNum.const (N : ι → ℝ≥0∞) {c : ι → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ j, ‖c j‖ₑ ≤ C) (k : ℕ) : CloseNum e N 0 k c c :=
  ⟨C, hC, fun j => by simpa using h j⟩

theorem CloseNum.mul (he : ∀ j, e j ≤ 1) {u u' v v' : ι → ℝ} (h : CloseNum e N i k u u') (h' : CloseNum e N i' k' v v') (hn : n ≤ i + i') (h1 : r ≤ i + k') (h2 : r ≤ k + i') :
    CloseNum e N n r (fun j => u j * v j) fun j => u' j * v' j := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  have hb (j : ι) {x y : ℝ} (hx : ‖x‖ₑ ≤ C * e j ^ i) (hy : ‖y‖ₑ ≤ C' * e j ^ i') : ‖x * y‖ₑ ≤ 2 * (C * C') * e j ^ n := by
    rw [enorm_mul]
    calc _ ≤ C * e j ^ i * (C' * e j ^ i') := mul_le_mul' hx hy
      _ = 1 * (C * C') * e j ^ (i + i') := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' one_le_two le_rfl) (pow_le_pow_right_of_le_one' (he j) hn)
  refine ⟨2 * (C * C'), by finiteness, fun j => ⟨hb j (h j).1 (h' j).1, hb j (h j).2.1 (h' j).2.1, ?_⟩⟩
  have e1 : u j * v j - u' j * v' j = u j * (v j - v' j) + (u j - u' j) * v' j := by ring
  rw [e1]
  refine (enorm_add_le _ _).trans ?_
  rw [enorm_mul, enorm_mul]
  calc _ ≤ C * e j ^ i * (C' * (e j ^ k' * N j)) + C * (e j ^ k * N j) * (C' * e j ^ i') := add_le_add (mul_le_mul' (h j).1 (h' j).2.2) (mul_le_mul' (h j).2.2 (h' j).2.1)
    _ = C * C' * (e j ^ (i + k') * N j) + C * C' * (e j ^ (k + i') * N j) := by rw [pow_add, pow_add]; ring
    _ ≤ C * C' * (e j ^ r * N j) + C * C' * (e j ^ r * N j) := add_le_add (pow_mono' he h1 _ j) (pow_mono' he h2 _ j)
    _ = _ := by ring

/-- Numbers that are near to two close families are close. -/
theorem CloseNum.near {u u' v v' : ι → ℝ} (h : CloseNum e N i' k v v') {C : ℝ≥0∞} (hC : C ≠ ⊤) (hu : ∀ j, ‖u j‖ₑ ≤ C * e j ^ i) (hu' : ∀ j, ‖u' j‖ₑ ≤ C * e j ^ i)
    (h1 : ∀ j, ‖u j - v j‖ₑ ≤ C * (e j ^ k * N j)) (h2 : ∀ j, ‖u' j - v' j‖ₑ ≤ C * (e j ^ k * N j)) : CloseNum e N i k u u' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨C + D + C, by finiteness, fun j => ⟨(hu j).trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl), (hu' j).trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl), ?_⟩⟩
  have e1 : u j - u' j = (u j - v j) + (v j - v' j) - (u' j - v' j) := by ring
  rw [e1, add_mul, add_mul]
  exact (enorm_sub_le).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (h1 j) (h j).2.2)) (h2 j))

/-! ### Measures on configurations -/

theorem CloseConfig.add (hm : 1 ≤ m) {μ μ' ν ν' : ι → SignedMeasure (Fin m → Space)} (h : CloseConfig e N i k μ μ') (h' : CloseConfig e N i k ν ν') :
    CloseConfig e N i k (fun j => μ j + ν j) fun j => μ' j + ν' j := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun j => ?_⟩
  simp only [add_mul]
  exact ⟨(configNorm_add_le hm _ _).trans (add_le_add (h j).1 (h' j).1), (configNorm_add_le hm _ _).trans (add_le_add (h j).2.1 (h' j).2.1),
    (configNorm_add_sub_le hm _ _ _ _).trans (add_le_add (h j).2.2 (h' j).2.2)⟩

theorem CloseConfig.sub (hm : 1 ≤ m) {μ μ' ν ν' : ι → SignedMeasure (Fin m → Space)} (h : CloseConfig e N i k μ μ') (h' : CloseConfig e N i k ν ν') :
    CloseConfig e N i k (fun j => μ j - ν j) fun j => μ' j - ν' j := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun j => ?_⟩
  simp only [add_mul]
  exact ⟨(configNorm_sub_le hm _ _).trans (add_le_add (h j).1 (h' j).1), (configNorm_sub_le hm _ _).trans (add_le_add (h j).2.1 (h' j).2.1),
    (configNorm_sub_sub_le hm _ _ _ _).trans (add_le_add (h j).2.2 (h' j).2.2)⟩

theorem CloseConfig.zero : CloseConfig e N i k (fun _ => (0 : SignedMeasure (Fin m → Space))) fun _ => 0 := ⟨0, ENNReal.zero_ne_top, fun j => by simp [configNorm_zero]⟩

theorem CloseConfig.sum (hm : 1 ≤ m) {κ : Type*} (s : Finset κ) {μ μ' : κ → ι → SignedMeasure (Fin m → Space)} (h : ∀ x ∈ s, CloseConfig e N i k (μ x) (μ' x)) :
    CloseConfig e N i k (fun j => ∑ x ∈ s, μ x j) fun j => ∑ x ∈ s, μ' x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using CloseConfig.zero
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self x s)).add hm (ih fun y hy => h y (mem_insert_of_mem hy))

/-- The product rule for a bilinear operation with the bounds of a product. -/
private theorem product_rule (he : ∀ j, e j ≤ 1) {C C' D x x' p p' d d' q q' t : ℝ≥0∞} {j : ι} (hx : p ≤ C * e j ^ i) (hx' : p' ≤ C * e j ^ i) (hd : d ≤ C * (e j ^ k * N j))
    (hy : q ≤ C' * e j ^ i') (hy' : q' ≤ C' * e j ^ i') (hd' : d' ≤ C' * (e j ^ k' * N j)) (hn : n ≤ i + i') (h1 : r ≤ i + k') (h2 : r ≤ k + i')
    (hX : x ≤ D * (p * q)) (hX' : x' ≤ D * (p' * q')) (ht : t ≤ D * (d * q + p' * d')) :
    x ≤ 2 * D * (C * C') * e j ^ n ∧ x' ≤ 2 * D * (C * C') * e j ^ n ∧ t ≤ 2 * D * (C * C') * (e j ^ r * N j) := by
  have hb {p q : ℝ≥0∞} (hx : p ≤ C * e j ^ i) (hy : q ≤ C' * e j ^ i') : D * (p * q) ≤ 2 * D * (C * C') * e j ^ n := by
    calc _ ≤ D * (C * e j ^ i * (C' * e j ^ i')) := mul_le_mul' le_rfl (mul_le_mul' hx hy)
      _ = 1 * D * (C * C') * e j ^ (i + i') := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' one_le_two le_rfl) le_rfl) (pow_le_pow_right_of_le_one' (he j) hn)
  refine ⟨hX.trans (hb hx hy), hX'.trans (hb hx' hy'), ht.trans ?_⟩
  calc _ ≤ D * (C * (e j ^ k * N j) * (C' * e j ^ i') + C * e j ^ i * (C' * (e j ^ k' * N j))) := mul_le_mul' le_rfl (add_le_add (mul_le_mul' hd hy) (mul_le_mul' hx' hd'))
    _ = D * (C * C') * (e j ^ (k + i') * N j) + D * (C * C') * (e j ^ (i + k') * N j) := by rw [pow_add, pow_add]; ring
    _ ≤ D * (C * C') * (e j ^ r * N j) + D * (C * C') * (e j ^ r * N j) := add_le_add (pow_mono' he h2 _ j) (pow_mono' he h1 _ j)
    _ = _ := by ring

theorem CloseConfig.smul (he : ∀ j, e j ≤ 1) (hm : 1 ≤ m) {u u' : ι → ℝ} {μ μ' : ι → SignedMeasure (Fin m → Space)} (h : CloseNum e N i k u u') (h' : CloseConfig e N i' k' μ μ')
    (hn : n ≤ i + i') (h1 : r ≤ i + k') (h2 : r ≤ k + i') : CloseConfig e N n r (fun j => u j • μ j) fun j => u' j • μ' j := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨2 * 1 * (C * C'), by finiteness, fun j => ?_⟩
  refine product_rule he (h j).1 (h j).2.1 (h j).2.2 (h' j).1 (h' j).2.1 (h' j).2.2 hn h1 h2 ?_ ?_ ?_
  · rw [one_mul]; exact configNorm_smul_le _ _
  · rw [one_mul]; exact configNorm_smul_le _ _
  · rw [one_mul, configNorm_sub_comm, add_comm, configNorm_sub_comm (μ j)]
    have h3 := configNorm_smul_sub_le hm (u' j) (u j) (μ' j) (μ j)
    rwa [← enorm_neg (u' j - u j), neg_sub] at h3

theorem CloseConfig.contact (hm : 1 ≤ m) {μ μ' : ι → SignedMeasure (Fin (m + 2) → Space)} (h : CloseConfig e N i k μ μ') :
    CloseConfig e N i k (fun j => Compare.contact (μ j)) fun j => Compare.contact (μ' j) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, hc⟩ := exists_contact_le m hm
  refine ⟨D * C, by finiteness, fun j => ?_⟩
  rw [contact_sub]
  simp only [mul_assoc]
  exact ⟨(hc _).trans (mul_le_mul' le_rfl (h j).1), (hc _).trans (mul_le_mul' le_rfl (h j).2.1), (hc _).trans (mul_le_mul' le_rfl (h j).2.2)⟩

theorem CloseConfig.join (he : ∀ j, e j ≤ 1) {p q : ℕ} {B : Finset (Fin m)} (hB : B.Nonempty) (hB' : Bᶜ.Nonempty) (hp : #B + 1 = p) (hq : #Bᶜ + 1 = q)
    {μ μ' : ι → SignedMeasure (Fin p → Space)} {ν ν' : ι → SignedMeasure (Fin q → Space)} (h : CloseConfig e N i k μ μ') (h' : CloseConfig e N i' k' ν ν')
    (hn : n ≤ i + i') (h1 : r ≤ i + k') (h2 : r ≤ k + i') : CloseConfig e N n r (fun j => Compare.join B (μ j) (ν j)) fun j => Compare.join B (μ' j) (ν' j) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  obtain ⟨D, hD, hj⟩ := exists_join_sub m
  refine ⟨2 * D * (C * C'), by finiteness, fun j => ?_⟩
  exact product_rule he (h j).1 (h j).2.1 (h j).2.2 (h' j).1 (h' j).2.1 (h' j).2.2 hn h1 h2 (hj B hB hB' p q hp hq _ (μ j) _ (ν j)).1 (hj B hB hB' p q hp hq _ (μ j) _ (ν j)).1
    (hj B hB hB' p q hp hq (μ j) (μ' j) (ν j) (ν' j)).2

/-- The total masses. -/
theorem CloseConfig.mass (hm : 1 ≤ m) {μ μ' : ι → SignedMeasure (Fin m → Space)} (h : CloseConfig e N i k μ μ') : CloseNum e N i k (fun j => μ j Set.univ) fun j => μ' j Set.univ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD⟩ := kernelCalculusNorms m hm
  have hD' (μ : SignedMeasure (Fin m → Space)) : ‖μ Set.univ‖ₑ ≤ ENNReal.ofReal D * configNorm μ := by
    rw [Real.enorm_eq_ofReal_abs]
    exact (hD μ).1
  refine ⟨ENNReal.ofReal D * C, by finiteness, fun j => ?_⟩
  simp only [mul_assoc, ← _root_.sub_apply]
  exact ⟨(hD' _).trans (mul_le_mul' le_rfl (h j).1), (hD' _).trans (mul_le_mul' le_rfl (h j).2.1), (hD' _).trans (mul_le_mul' le_rfl (h j).2.2)⟩

/-- Measures that are near to two close families are close. -/
theorem CloseConfig.near (hm : 1 ≤ m) {μ μ' ν ν' : ι → SignedMeasure (Fin m → Space)} (h : CloseConfig e N i' k ν ν') {C : ℝ≥0∞} (hC : C ≠ ⊤) (hu : ∀ j, configNorm (μ j) ≤ C * e j ^ i)
    (hu' : ∀ j, configNorm (μ' j) ≤ C * e j ^ i) (h1 : ∀ j, configNorm (μ j - ν j) ≤ C * (e j ^ k * N j)) (h2 : ∀ j, configNorm (μ' j - ν' j) ≤ C * (e j ^ k * N j)) :
    CloseConfig e N i k μ μ' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨C + D + C, by finiteness, fun j => ⟨(hu j).trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl), (hu' j).trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl), ?_⟩⟩
  have e1 : μ j - μ' j = (μ j - ν j) + (ν j - ν' j) - (μ' j - ν' j) := by abel
  rw [e1, add_mul, add_mul]
  exact (configNorm_sub_le hm _ _).trans (add_le_add ((configNorm_add_le hm _ _).trans (add_le_add (h1 j) (h j).2.2)) (h2 j))

/-! ### Trees -/

/-- A tree with edges of the sizes `a` and the degrees `d`. -/
theorem CloseConfig.tree (he : ∀ j, e j ≤ 1) (hm : 1 ≤ m) {p : ℕ} (I : Fin p → Finset (Fin m)) (hI : ∀ x, (I x).Nonempty) {η η' : Fin p → ι → SignedMeasure Space} {a d : Fin p → ℕ}
    (h : ∀ x, CloseLaw e N (a x) (d x) (η x) (η' x)) (hn : n ≤ ∑ x, a x) (hr : ∀ x, r ≤ d x + ∑ y, if y = x then 0 else a y) :
    CloseConfig e N n r (fun j => treeMeasure I fun x => η x j) fun j => treeMeasure I fun x => η' x j := by
  choose C hC h using h
  obtain ⟨D, hD, htree⟩ := exists_tree_sub m hm
  obtain ⟨D', hD'⟩ := kernelCalculusNorms m hm
  have hone (ξ : Fin p → ι → SignedMeasure Space) (hξ : ∀ x j, dOne (ξ x j) ≤ C x * e j ^ a x) (j : ι) : configNorm (treeMeasure I fun x => ξ x j) ≤ ENNReal.ofReal D' * (∏ x, C x) * e j ^ n := by
    refine (hD' _).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((cOne_tree_le I _).trans ((Finset.prod_le_prod fun x _ => hξ x j).trans ?_))
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact pow_mono he hn _ j
  let Z : ℝ≥0∞ := ∑ x, C x * others C x
  have hZ : Z ≠ ⊤ := ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top (hC x) (ENNReal.prod_ne_top fun y _ => by split_ifs; exacts [ENNReal.one_ne_top, hC y])
  refine ⟨ENNReal.ofReal D' * (∏ x, C x) + D * Z, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun x _ => hC x), ENNReal.mul_ne_top hD hZ⟩, fun j => ⟨?_, ?_, ?_⟩⟩
  · exact (hone η (fun x j => (h x j).1) j).trans (mul_le_mul' le_self_add le_rfl)
  · exact (hone η' (fun x j => (h x j).2.1) j).trans (mul_le_mul' le_self_add le_rfl)
  · have h1 := htree p I hI (fun x => η x j) (fun x => η' x j) (fun x => C x * e j ^ a x) (fun x => (h x j).1) (fun x => (h x j).2.1) (VectorMeasure.dirac 0 1)
    rw [signedConv_dirac, signedConv_dirac, cOne_dirac, mul_one] at h1
    refine h1.trans (le_trans ?_ (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl))
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 : others (fun x => C x * e j ^ a x) x = others C x * e j ^ ∑ y, (if y = x then 0 else a y) := by
      rw [others, others, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [h2]
    calc _ ≤ C x * (e j ^ d x * N j) * (others C x * e j ^ ∑ y, (if y = x then 0 else a y)) := mul_le_mul' (h x j).2.2 le_rfl
      _ = C x * others C x * (e j ^ (d x + ∑ y, (if y = x then 0 else a y)) * N j) := by rw [pow_add]; ring
      _ ≤ _ := pow_mono' he (hr x) _ j

end Phi44Eps.Proofs.Compare
