module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S8.Response.Jumps
public import Phi44Eps.Proofs.S8.Response.Law
import Phi44Eps.Proofs.S7.Flow.PinnedSums
import Phi44Eps.Proofs.S7.Flow.Signs

/-!
# The sums of the products in the flow equation, with the weights `1` and `|x₁ - x₂|²`

Paper `paper/phi44eps.tex`, lines 2331–2336 and 2349–2355. If `B` or its complement has one element, the product `V(B ∪ {a}) V((I∖B) ∪ {b})` is a displacement of one point of the other factor. For `n = 1, 2`
all products are of this kind, and `Jumps.lean` gives their sums with the weight `|x₁ - x₂|²`. For `n = 3` only the sum without a weight is used (`FlowRunning.tsum_pairs`). All sums are in `[0,∞]`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.InsertionResponse

open FlowRunning FlowEquations

/-- `∑ W(x) V_n(x)` over the families `x` of `2n` points with first point `0`. -/
@[expose] noncomputable def wSum (μ : Measure Field) (n : ℕ) (W : (Fin (2 * n) → Site) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : PinnedFamily Site (2 * n), W x.1 * ENNReal.ofReal (signedCumulant μ x.1)

/-- `∑ W(x) q(a-b) ∑_B V(B ∪ {a}) V(Bᶜ ∪ {b})` over the families `x` of `2n` points with first point `0`, and `a`, `b`. -/
@[expose] noncomputable def wPairs (μ : Measure Field) (n : ℕ) (q : Site → ℝ) (W : (Fin (2 * n) → Site) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PinnedFamily Site (2 * n) × Site × Site, W t.1.1 * ENNReal.ofReal (q (t.2.1 - t.2.2) * insertionPairs μ t.1.1 t.2.1 t.2.2)

/-- The total mass and the second moment of a kernel. -/
@[expose] noncomputable def mass (q : Site → ℝ) : ℝ≥0∞ := ∑' z, ENNReal.ofReal (q z)

@[expose] noncomputable def moment (q : Site → ℝ) : ℝ≥0∞ := ∑' z, ENNReal.ofReal (q z) * sq z

/-- `|x₁ - x₂|²`, for two points and for four points. -/
@[expose] noncomputable def distOne (x : Fin (2 * 1) → Site) : ℝ≥0∞ := sq (x (0 : Fin 2) - x (1 : Fin 2))

@[expose] noncomputable def distTwo (x : Fin (2 * 2) → Site) : ℝ≥0∞ := sq (x (0 : Fin 4) - x (1 : Fin 4))

variable {μ : Measure Field}

private noncomputable def G (μ : Measure Field) (z : Site) : ℝ≥0∞ := ENNReal.ofReal (signedCumulant μ (![0, z] : Fin 2 → Site))

private theorem two_points (hμ : IsGood μ) {κ : Type} [Fintype κ] [DecidableEq κ] (e : Fin 2 ≃ κ) (x : κ → Site) :
    signedCumulant μ x = signedCumulant μ (![0, x (e 0) - x (e 1)] : Fin 2 → Site) := by
  have h1 : signedCumulant μ (x ∘ e) = signedCumulant μ (![x (e 1), x (e 0)] : Fin 2 → Site) := by
    rw [hμ.pair, hμ.pair, pairMoment_comm]
    rfl
  rw [← signedCumulant_comp_equiv μ e x, h1, ← hμ.invariant (Fin 2) (![0, x (e 0) - x (e 1)] : Fin 2 → Site) (x (e 1))]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem G_neg (hμ : IsGood μ) (z : Site) : G μ (-z) = G μ z := by
  rw [G, G, two_points hμ (Equiv.refl _) (![0, z] : Fin 2 → Site)]
  simp

section Terms

variable {m : ℕ}

/-- The factor with one point of the family. -/
private theorem single_term (hμ : IsGood μ) (x : Fin m → Site) (i : Fin m) {C : Finset (Fin m)} (h : C = {i}) (a : Site) :
    signedCumulant μ (attachSite (fun j : C => x j) a) = signedCumulant μ (![0, x i - a] : Fin 2 → Site) := by
  subst h
  let f : Fin 2 → Option ({i} : Finset (Fin m)) := ![some ⟨i, mem_singleton_self i⟩, none]
  have hf : Function.Bijective f := by
    constructor
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> simp_all [f]
    · rintro (_ | ⟨j, hj⟩)
      · exact ⟨1, rfl⟩
      · obtain rfl := mem_singleton.1 hj
        exact ⟨0, rfl⟩
  exact two_points hμ (Equiv.ofBijective f hf) _

/-- The factor with all other points: the point `x_i` is replaced. -/
private theorem rest_term (x : Fin m → Site) (i : Fin m) {C : Finset (Fin m)} (h : C = {i}ᶜ) (b : Site) :
    signedCumulant μ (attachSite (fun j : C => x j) b) = signedCumulant μ (Function.update x i b) := by
  subst h
  let f : Option (({i} : Finset (Fin m))ᶜ : Finset (Fin m)) → Fin m := fun o => o.elim i fun j => j.1
  have hne (j : (({i} : Finset (Fin m))ᶜ : Finset (Fin m))) : j.1 ≠ i := fun h => mem_compl.1 j.2 (mem_singleton.2 h)
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | j) (_ | k) hjk
      · rfl
      · exact absurd hjk.symm (hne k)
      · exact absurd hjk (hne j)
      · exact congrArg some (Subtype.ext hjk)
    · intro j
      by_cases hj : j = i
      · exact ⟨none, hj.symm⟩
      · exact ⟨some ⟨j, by simpa using hj⟩, rfl⟩
  rw [← signedCumulant_comp_equiv μ (Equiv.ofBijective f hf)]
  congr 1
  funext o
  rcases o with _ | j
  · simp [f, attachSite]
  · simp [f, attachSite, Function.update_of_ne (hne j)]

/-- The sum over `a`, `b` for one displaced point. -/
private theorem tsum_ab {q : Site → ℝ} (F : Site → ℝ≥0∞) (z : Site) :
    ∑' p : Site × Site, ENNReal.ofReal (q (p.1 - p.2)) * (G μ (z - p.1) * F p.2) = ∑' b, conv (G μ) (fun z => ENNReal.ofReal (q z)) (z - b) * F b := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [conv, ← ENNReal.tsum_mul_right, ← (Equiv.subLeft z).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [show z - a - b = z - b - a by abel]
  ring

/-- The sum with the displaced point `i`. -/
private noncomputable def jump (μ : Measure Field) (n : ℕ) (q : Site → ℝ) (W : (Fin (2 * n) → Site) → ℝ≥0∞) (i : Fin (2 * n)) : ℝ≥0∞ :=
  ∑' x : PinnedFamily Site (2 * n), W x.1 * ∑' b, conv (G μ) (fun z => ENNReal.ofReal (q z)) (x.1 i - b) * ENNReal.ofReal (signedCumulant μ (Function.update x.1 i b))

private theorem isShift_cumulant (hμ : IsGood μ) (n : ℕ) : IsShift fun x : Fin (2 * n) → Site => ENNReal.ofReal (signedCumulant μ x) :=
  fun x a => congrArg ENNReal.ofReal (hμ.invariant _ x a)

end Terms

private theorem odd_one : ({B : Finset (Fin (2 * 1)) | Odd #B} : Finset (Finset (Fin (2 * 1)))) = univ.image fun i => {i} := by decide

private theorem odd_two : ({B : Finset (Fin (2 * 2)) | Odd #B} : Finset (Finset (Fin (2 * 2)))) = (univ.image fun i => {i}) ∪ univ.image fun i => {i}ᶜ := by decide

private theorem pairs_one (hμ : IsGood μ) (x : Fin (2 * 1) → Site) (a b : Site) : insertionPairs μ x a b =
    ∑ i, signedCumulant μ (![0, x i - a] : Fin 2 → Site) * signedCumulant μ (Function.update x i b) := by
  rw [insertionPairs, odd_one, sum_image fun i _ j _ h => singleton_injective h]
  exact sum_congr rfl fun i _ => by rw [single_term hμ x i rfl, rest_term x i rfl]

private theorem pairs_two (hμ : IsGood μ) (x : Fin (2 * 2) → Site) (a b : Site) : insertionPairs μ x a b =
    ∑ i, (signedCumulant μ (![0, x i - a] : Fin 2 → Site) * signedCumulant μ (Function.update x i b) +
      signedCumulant μ (![0, x i - b] : Fin 2 → Site) * signedCumulant μ (Function.update x i a)) := by
  rw [insertionPairs, odd_two, sum_union (by decide), sum_image fun i _ j _ h => singleton_injective h,
    sum_image fun i _ j _ h => singleton_injective (compl_injective h), sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [single_term hμ x i rfl, rest_term x i rfl]
  · rw [rest_term x i rfl, single_term hμ x i (compl_compl _), mul_comm]

private theorem G_nonneg (hμ : IsGood μ) (z : Site) : 0 ≤ signedCumulant μ (![0, z] : Fin 2 → Site) := hμ.nonneg _ (by simp) (by simp) _

private theorem V_nonneg (hμ : IsGood μ) {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → Site) : 0 ≤ signedCumulant μ x := hμ.nonneg _ (by simp) (by simp; omega) _

private theorem wPairs_one_eq (hμ : IsGood μ) {q : Site → ℝ} (hq0 : ∀ z, 0 ≤ q z) (W : (Fin (2 * 1) → Site) → ℝ≥0∞) :
    wPairs μ 1 q W = ∑ i, jump μ 1 q W i := by
  simp only [jump]
  rw [wPairs, ENNReal.tsum_prod', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun x => ?_
  refine (ENNReal.tsum_mul_left (a := W x.1) (f := fun p : Site × Site => ENNReal.ofReal (q (p.1 - p.2) * insertionPairs μ x.1 p.1 p.2))).trans ?_
  rw [← mul_sum]
  refine congrArg (W x.1 * ·) ?_
  simp only [← tsum_ab]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun p => ?_
  rw [pairs_one hμ, ENNReal.ofReal_mul (hq0 _), ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (G_nonneg hμ _) (V_nonneg hμ le_rfl _), mul_sum]
  exact sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (G_nonneg hμ _)]; rfl

private theorem wPairs_two_eq (hμ : IsGood μ) {q : Site → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq : ∀ z, q (-z) = q z) (W : (Fin (2 * 2) → Site) → ℝ≥0∞) :
    wPairs μ 2 q W = 2 * ∑ i, jump μ 2 q W i := by
  simp only [jump]
  rw [wPairs, ENNReal.tsum_prod', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  refine (ENNReal.tsum_mul_left (a := W x.1) (f := fun p : Site × Site => ENNReal.ofReal (q (p.1 - p.2) * insertionPairs μ x.1 p.1 p.2))).trans ?_
  rw [← mul_sum, mul_left_comm]
  refine congrArg (W x.1 * ·) ?_
  simp only [← tsum_ab]
  refine Eq.trans ?_ (two_mul _).symm
  have e (p : Site × Site) : ENNReal.ofReal (q (p.1 - p.2) * insertionPairs μ x.1 p.1 p.2) =
      ∑ i, ENNReal.ofReal (q (p.1 - p.2)) * (G μ (x.1 i - p.1) * ENNReal.ofReal (signedCumulant μ (Function.update x.1 i p.2))) +
        ∑ i, ENNReal.ofReal (q (p.swap.1 - p.swap.2)) * (G μ (x.1 i - p.swap.1) * ENNReal.ofReal (signedCumulant μ (Function.update x.1 i p.swap.2))) := by
    have h (a b : Site) (i : Fin (2 * 2)) := mul_nonneg (G_nonneg hμ (x.1 i - a)) (V_nonneg hμ one_le_two (Function.update x.1 i b))
    rw [pairs_two hμ, ENNReal.ofReal_mul (hq0 _), ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (h _ _ i) (h _ _ i), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_add (h _ _ i) (h _ _ i), ENNReal.ofReal_mul (G_nonneg hμ _), ENNReal.ofReal_mul (G_nonneg hμ _), mul_add, Prod.fst_swap, Prod.snd_swap,
      ← hq (p.2 - p.1), neg_sub]
    rfl
  simp only [e]
  rw [ENNReal.tsum_add, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact congrArg (_ + ·) ((Equiv.prodComm Site Site).tsum_eq fun p : Site × Site =>
    ∑ i, ENNReal.ofReal (q (p.1 - p.2)) * (G μ (x.1 i - p.1) * ENNReal.ofReal (signedCumulant μ (Function.update x.1 i p.2))))

/-! ### The kernel `G` and the families of two points -/

private theorem wSum_pin {n : ℕ} (hn : 0 < 2 * n) (W : (Fin (2 * n) → Site) → ℝ≥0∞) :
    wSum μ n W = ∑' x : Fin (2 * n) → Site, if x ⟨0, hn⟩ = 0 then W x * ENNReal.ofReal (signedCumulant μ x) else 0 :=
  tsum_pinnedFamily hn fun x => W x * ENNReal.ofReal (signedCumulant μ x)

/-- The families `(0,z)`. -/
@[expose] def pinnedEquiv : Site ≃ PinnedFamily Site (2 * 1) where
  toFun z := ⟨(![0, z] : Fin 2 → Site), fun i hi => by rw [show i = (0 : Fin 2) from Fin.ext hi]; rfl⟩
  invFun x := x.1 (1 : Fin 2)
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun i => by
    have h : x.1 (0 : Fin 2) = 0 := x.2 _ rfl
    change (![0, x.1 (1 : Fin 2)] : Fin 2 → Site) i = x.1 i
    revert i
    exact Fin.forall_fin_two.2 ⟨h.symm, rfl⟩)

private theorem tsum_G : ∑' z, G μ z = wSum μ 1 fun _ => 1 := by
  rw [wSum, ← pinnedEquiv.tsum_eq]
  exact tsum_congr fun z => (one_mul _).symm

private theorem tsum_G_sq : ∑' z, G μ z * sq z = wSum μ 1 distOne := by
  rw [wSum, ← pinnedEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  have h : distOne (pinnedEquiv z).1 = sq z := by
    change sq (0 - z) = sq z
    rw [zero_sub, sq_neg]
  rw [h, mul_comm]
  rfl

/-! ### The sums -/

variable {q : Site → ℝ}

private theorem jump_one (hμ : IsGood μ) {n : ℕ} [Nontrivial (Fin (2 * n))] (i : Fin (2 * n)) :
    jump μ n q (fun _ => 1) i = wSum μ 1 (fun _ => 1) * mass q * wSum μ n fun _ => 1 := by
  have hn : 0 < 2 * n := i.pos
  rw [jump, wSum_pin hn, tsum_pinnedFamily hn fun x : Fin (2 * n) → Site => 1 * ∑' b, conv (G μ) (fun z => ENNReal.ofReal (q z)) (x i - b) *
    ENNReal.ofReal (signedCumulant μ (Function.update x i b))]
  simp only [one_mul]
  rw [tsum_jump_one (isShift_cumulant hμ n), tsum_conv, tsum_G, mass]

private theorem jump_sq (hμ : IsGood μ) (hq : ∀ z, q (-z) = q z) {n : ℕ} [Nontrivial (Fin (2 * n))] (i : Fin (2 * n)) {u v : Fin (2 * n)} (huv : u ≠ v) :
    jump μ n q (fun x => sq (x u - x v)) i = wSum μ 1 (fun _ => 1) * mass q * wSum μ n (fun x => sq (x u - x v)) +
      if i = u ∨ i = v then (wSum μ 1 distOne * mass q + wSum μ 1 (fun _ => 1) * moment q) * wSum μ n fun _ => 1 else 0 := by
  have hn : 0 < 2 * n := i.pos
  have hq' (z : Site) : ENNReal.ofReal (q (-z)) = ENNReal.ofReal (q z) := by rw [hq]
  rw [jump, wSum_pin hn (fun x => sq (x u - x v)), wSum_pin hn (n := n) (fun _ => 1), tsum_pinnedFamily hn fun x : Fin (2 * n) → Site =>
    sq (x u - x v) * ∑' b, conv (G μ) (fun z => ENNReal.ofReal (q z)) (x i - b) * ENNReal.ofReal (signedCumulant μ (Function.update x i b))]
  simp only [one_mul]
  rw [tsum_jump_sq (isShift_cumulant hμ n) (conv_neg (G_neg hμ) hq') i ⟨0, hn⟩ huv, tsum_conv, tsum_conv_sq hq', tsum_G, tsum_G_sq, mass, moment]

/-- `n = 1` without a weight. -/
theorem wPairs_one (hμ : IsGood μ) (hq0 : ∀ z, 0 ≤ q z) :
    wPairs μ 1 q (fun _ => 1) = 2 * (mass q * wSum μ 1 (fun _ => 1) ^ 2) := by
  have : Nontrivial (Fin (2 * 1)) := inferInstanceAs (Nontrivial (Fin 2))
  rw [wPairs_one_eq hμ hq0]
  simp only [jump_one hμ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `n = 1` with the weight `|x₁ - x₂|²`. -/
theorem wPairs_one_dist (hμ : IsGood μ) (hq0 : ∀ z, 0 ≤ q z) (hq : ∀ z, q (-z) = q z) :
    wPairs μ 1 q distOne = 4 * (mass q * wSum μ 1 (fun _ => 1) * wSum μ 1 distOne) + 2 * (moment q * wSum μ 1 (fun _ => 1) ^ 2) := by
  have : Nontrivial (Fin (2 * 1)) := inferInstanceAs (Nontrivial (Fin 2))
  have h (i : Fin (2 * 1)) := jump_sq (q := q) hμ hq i (show (0 : Fin 2) ≠ 1 by decide)
  have h1 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rw [wPairs_one_eq hμ hq0]
  have h2 (i : Fin (2 * 1)) : jump μ 1 q distOne i = wSum μ 1 (fun _ => 1) * mass q * wSum μ 1 distOne +
      (wSum μ 1 distOne * mass q + wSum μ 1 (fun _ => 1) * moment q) * wSum μ 1 fun _ => 1 := (h i).trans (by rw [ite_eq_left (h1 i)]; rfl)
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `n = 2` without a weight. -/
theorem wPairs_two (hμ : IsGood μ) (hq0 : ∀ z, 0 ≤ q z) (hq : ∀ z, q (-z) = q z) :
    wPairs μ 2 q (fun _ => 1) = 8 * (mass q * wSum μ 1 (fun _ => 1) * wSum μ 2 fun _ => 1) := by
  have : Nontrivial (Fin (2 * 2)) := inferInstanceAs (Nontrivial (Fin 4))
  rw [wPairs_two_eq hμ hq0 hq]
  simp only [jump_one hμ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `n = 2` with the weight `|x₁ - x₂|²`. -/
theorem wPairs_two_dist (hμ : IsGood μ) (hq0 : ∀ z, 0 ≤ q z) (hq : ∀ z, q (-z) = q z) :
    wPairs μ 2 q distTwo = 8 * (mass q * wSum μ 1 (fun _ => 1) * wSum μ 2 distTwo) +
      4 * ((mass q * wSum μ 1 distOne + moment q * wSum μ 1 fun _ => 1) * wSum μ 2 fun _ => 1) := by
  have : Nontrivial (Fin (2 * 2)) := inferInstanceAs (Nontrivial (Fin 4))
  have h (i : Fin (2 * 2)) := jump_sq (q := q) hμ hq i (show (0 : Fin 4) ≠ 1 by decide)
  rw [wPairs_two_eq hμ hq0 hq]
  have h2 (i : Fin 4) : jump μ 2 q distTwo i = wSum μ 1 (fun _ => 1) * mass q * wSum μ 2 distTwo +
      if i = 0 ∨ i = 1 then (wSum μ 1 distOne * mass q + wSum μ 1 (fun _ => 1) * moment q) * wSum μ 2 fun _ => 1 else 0 := h i
  have h3 : ∑ i : Fin (2 * 2), jump μ 2 q distTwo i = ∑ i : Fin 4, jump μ 2 q distTwo i := rfl
  rw [h3]
  simp only [h2, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_four]
  simp only [true_or, or_true, ite_true, show ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide, show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) by decide, ite_false, add_zero]
  push_cast
  ring

/-- `n = 3` without a weight. -/
theorem wPairs_three (hμ : IsGood μ) (hq0 : ∀ z, 0 ≤ q z) (hq : ∀ z, q (-z) = q z) :
    wPairs μ 3 q (fun _ => 1) = 12 * (mass q * wSum μ 1 (fun _ => 1) * wSum μ 3 fun _ => 1) + 20 * (mass q * (wSum μ 2 fun _ => 1) ^ 2) := by
  have hN (n m : ℕ) (hn : 0 < 2 * n) (hm : 2 * n = m + 1) : wSum μ n (fun _ => 1) = cumulantNorm μ m := by
    rw [wSum_pin hn]
    simp only [one_mul]
    exact tsum_fixed hμ.invariant _ (by simp [hm]) 0
  have h := tsum_pairs hμ.invariant hμ.nonneg hq0 hq (n := 3) (by norm_num)
  rw [wPairs, hN 1 1 (by norm_num) rfl, hN 2 3 (by norm_num) rfl, hN 3 5 (by norm_num) rfl]
  simp only [one_mul]
  rw [h]
  have h1 : ∀ B : Finset (Fin (2 * 3)), Odd #B → #B = 1 ∧ #Bᶜ = 5 ∨ #B = 5 ∧ #Bᶜ = 1 ∨ #B = 3 ∧ #Bᶜ = 3 := by decide
  have h2 : ∀ B ∈ ({B : Finset (Fin (2 * 3)) | Odd #B} : Finset (Finset (Fin (2 * 3)))), (∑' z, ENNReal.ofReal (q z)) * (cumulantNorm μ #B * cumulantNorm μ #Bᶜ) =
      if #B = 3 then mass q * cumulantNorm μ 3 ^ 2 else mass q * (cumulantNorm μ 1 * cumulantNorm μ 5) := fun B hB => by
    rcases h1 B (mem_filter.1 hB).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]; simp [mass]
    · rw [h3, h4]; simp [mass, mul_comm (cumulantNorm μ 5)]
    · rw [h3, h4]; simp [mass, pow_two]
  have h5 : #({B ∈ ({B : Finset (Fin (2 * 3)) | Odd #B} : Finset (Finset (Fin (2 * 3)))) | #B = 3}) = 20 := by decide
  have h6 : #({B ∈ ({B : Finset (Fin (2 * 3)) | Odd #B} : Finset (Finset (Fin (2 * 3)))) | ¬#B = 3}) = 12 := by decide
  rw [sum_congr rfl h2, sum_ite, sum_const, sum_const, h5, h6, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end Phi44Eps.Proofs.InsertionResponse
