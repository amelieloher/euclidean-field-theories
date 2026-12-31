module

public import Phi44Eps.Proofs.S7.Start.BondFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The leading terms: trees with one and with two vertices

Paper `paper/phi44eps.tex`, lines 1967–1986: the functions `T₂` and `T₃` and their equations.

For a matrix `G` let `prodG G v x = ∏_i G(x_i,v_i)`. Then `T₂ = 6g ∑_w prodG G (w,…,w)`, and `T₃` is `18 g²` times the sum over all twenty sets `B` with three elements of `∑_{a,b} G(a,b) prodG G v`, where `v_i = a` for `i ∈ B` and
`v_i = b` for `i ∉ B`. (The paper sums over the ten splits; `B` and its complement give the same term.) If `G' = ℓG - r` with `ℓ = GJ`, the derivative of these functions is the operator `edgeOp ℓ` applied to them, plus the join
of two stars for `T₃`, up to terms with one factor `r`.
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.FixedLength

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- `∏_i G(x_i,v_i)`. -/
def prodG (G : X → X → ℝ) (v x : ι → X) : ℝ := ∏ i, G (x i) (v i)

/-- `∑_i r(x_i,v_i) ∏_{j ≠ i} G(x_j,v_j)`. -/
def prodD (G r : X → X → ℝ) (v x : ι → X) : ℝ := ∑ i, ∏ j, (if j = i then r else G) (x j) (v j)

/-- The star: `∑_w ∏_i G(x_i,w)`. -/
def star (G : X → X → ℝ) (x : ι → X) : ℝ := ∑ w, prodG G (fun _ => w) x

/-- The points `v_i = a` for `i ∈ B` and `v_i = b` for `i ∉ B`. -/
def twoPoints (B : Finset ι) (a b : X) (i : ι) : X := if i ∈ B then a else b

/-- The tree with two vertices: `∑_{a,b} G(a,b) ∏_{i ∈ B} G(x_i,a) ∏_{i ∉ B} G(x_i,b)`. -/
def pairTree (G : X → X → ℝ) (B : Finset ι) (x : ι → X) : ℝ := ∑ a, ∑ b, G a b * prodG G (twoPoints B a b) x

/-- The terms of the derivative of `pairTree` with one factor `r`. -/
def pairDefect (G r : X → X → ℝ) (B : Finset ι) (x : ι → X) : ℝ :=
  ∑ a, ∑ b, (r a b * prodG G (twoPoints B a b) x + G a b * prodD G r (twoPoints B a b) x)

section Algebra

omit [DecidableEq X] in
theorem edgeOp_sub (M : X → X → ℝ) (F F' : (ι → X) → ℝ) (x : ι → X) : edgeOp M (fun y => F y - F' y) x = edgeOp M F x - edgeOp M F' x := by
  simp only [edgeOp, mul_sub, sum_sub_distrib]

omit [DecidableEq X] in
theorem edgeOp_sum {κ : Type*} (s : Finset κ) (M : X → X → ℝ) (F : κ → (ι → X) → ℝ) (x : ι → X) :
    edgeOp M (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, edgeOp M (F k) x := by
  simp only [edgeOp, mul_sum]
  refine (sum_congr rfl fun i _ => sum_comm).trans ?_
  exact sum_comm

omit [DecidableEq X] in
theorem edgeOp_mul (M : X → X → ℝ) (c : ℝ) (F : (ι → X) → ℝ) (x : ι → X) : edgeOp M (fun y => c * F y) x = c * edgeOp M F x := by
  simp only [edgeOp, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq X] [Fintype X] in
theorem prodG_update (G : X → X → ℝ) (v x : ι → X) (i : ι) (b : X) :
    prodG G v (Function.update x i b) = G b (v i) * ∏ j ∈ univ.erase i, G (x j) (v j) := by
  rw [prodG, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]

omit [DecidableEq X] [Fintype X] in
theorem prodD_eq (G r : X → X → ℝ) (v x : ι → X) : prodD G r v x = ∑ i, r (x i) (v i) * ∏ j ∈ univ.erase i, G (x j) (v j) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [ite_true]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.1 hj).1]

end Algebra

section Derivatives

variable {G : ℝ → X → X → ℝ} {ℓ r : X → X → ℝ} {t : ℝ}

omit [DecidableEq X] in
/-- The derivative of a product. -/
theorem hasDerivAt_prodG (hG : ∀ x y, HasDerivAt (fun s => G s x y) (∑ b, ℓ x b * G t b y - r x y) t) (v x : ι → X) :
    HasDerivAt (fun s => prodG (G s) v x) (edgeOp ℓ (prodG (G t) v) x - prodD (G t) r v x) t := by
  have h := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => G s (x i) (v i)) (x := t) fun i _ => hG (x i) (v i)
  refine h.congr_deriv ?_
  rw [prodD_eq, edgeOp, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [prodG_update, smul_eq_mul, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun b _ => by ring
  · ring

omit [DecidableEq X] in
theorem hasDerivAt_star (hG : ∀ x y, HasDerivAt (fun s => G s x y) (∑ b, ℓ x b * G t b y - r x y) t) (x : ι → X) :
    HasDerivAt (fun s => star (G s) x) (edgeOp ℓ (star (G t)) x - ∑ w, prodD (G t) r (fun _ => w) x) t := by
  have h := HasDerivAt.fun_sum (u := univ) (A := fun w s => prodG (G s) (fun _ => w) x) fun w _ => hasDerivAt_prodG hG (fun _ => w) x
  refine h.congr_deriv ?_
  rw [sum_sub_distrib]
  congr 1
  exact (edgeOp_sum univ ℓ (fun w => prodG (G t) (fun _ => w)) x).symm

omit [DecidableEq X] in
theorem hasDerivAt_pairTree (hG : ∀ x y, HasDerivAt (fun s => G s x y) (∑ b, ℓ x b * G t b y - r x y) t) (B : Finset ι) (x : ι → X) :
    HasDerivAt (fun s => pairTree (G s) B x)
      (edgeOp ℓ (pairTree (G t) B) x + ∑ a, ∑ b, (∑ z, ℓ a z * G t z b) * prodG (G t) (twoPoints B a b) x - pairDefect (G t) r B x) t := by
  have h := HasDerivAt.fun_sum (u := univ) (A := fun a s => ∑ b, G s a b * prodG (G s) (twoPoints B a b) x) fun a _ =>
    HasDerivAt.fun_sum (u := univ) (A := fun b s => G s a b * prodG (G s) (twoPoints B a b) x) fun b _ => (hG a b).mul (hasDerivAt_prodG hG (twoPoints B a b) x)
  refine h.congr_deriv ?_
  have h1 : edgeOp ℓ (pairTree (G t) B) x = ∑ a, ∑ b, G t a b * edgeOp ℓ (prodG (G t) (twoPoints B a b)) x := by
    have h2 := edgeOp_sum univ ℓ (fun a (y : ι → X) => ∑ b, G t a b * prodG (G t) (twoPoints B a b) y) x
    refine h2.trans (sum_congr rfl fun a _ => ?_)
    have h3 := edgeOp_sum univ ℓ (fun b (y : ι → X) => G t a b * prodG (G t) (twoPoints B a b) y) x
    exact h3.trans (sum_congr rfl fun b _ => edgeOp_mul _ _ _ _)
  rw [h1, pairDefect, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by ring

omit [Fintype X] [DecidableEq X] in
/-- The product over all points is that over `B` times that over the complement. -/
theorem prod_twoPoints (q : ι → X → X → ℝ) (B : Finset ι) (a b : X) (x : ι → X) :
    ∏ i, q i (x i) (twoPoints B a b i) = (∏ i : B, q i (x i) a) * ∏ i : (Bᶜ : Finset ι), q i (x i) b := by
  rw [← prod_mul_prod_compl B, prod_coe_sort B fun i => q i (x i) a, prod_coe_sort Bᶜ fun i => q i (x i) b]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [twoPoints, hi]
  · exact prod_congr rfl fun i hi => by simp [twoPoints, mem_compl.1 hi]

omit [DecidableEq X] in
/-- The derivative of the edge between the two vertices joins two stars. -/
theorem sum_join_star (G₀ J : X → X → ℝ) (hs : ∀ x y, G₀ x y = G₀ y x) (B : Finset ι) (x : ι → X) :
    ∑ a, ∑ b, (∑ z, (∑ y, G₀ a y * J y z) * G₀ z b) * prodG G₀ (twoPoints B a b) x = joinSum J B Bᶜ (star G₀) (star G₀) x := by
  have hstar (C : Finset ι) (y : X) : star G₀ (attachSite (fun i : C => x i) y) = ∑ a, G₀ y a * ∏ i : C, G₀ (x i) a := by
    refine sum_congr rfl fun a _ => ?_
    rw [prodG, Fintype.prod_option]
    rfl
  have h1 (a b : X) : (∑ z, (∑ y, G₀ a y * J y z) * G₀ z b) * prodG G₀ (twoPoints B a b) x =
      ∑ y, ∑ z, J y z * ((G₀ y a * ∏ i : B, G₀ (x i) a) * (G₀ z b * ∏ i : (Bᶜ : Finset ι), G₀ (x i) b)) := by
    rw [prodG, prod_twoPoints (fun _ => G₀), sum_mul]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [hs a y]
    ring
  simp only [h1, joinSum]
  calc _ = ∑ a, ∑ y, ∑ b, ∑ z, J y z * ((G₀ y a * ∏ i : B, G₀ (x i) a) * (G₀ z b * ∏ i : (Bᶜ : Finset ι), G₀ (x i) b)) :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ y, ∑ a, ∑ b, ∑ z, J y z * ((G₀ y a * ∏ i : B, G₀ (x i) a) * (G₀ z b * ∏ i : (Bᶜ : Finset ι), G₀ (x i) b)) := sum_comm
    _ = ∑ y, ∑ a, ∑ z, ∑ b, J y z * ((G₀ y a * ∏ i : B, G₀ (x i) a) * (G₀ z b * ∏ i : (Bᶜ : Finset ι), G₀ (x i) b)) :=
        sum_congr rfl fun y _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ y, ∑ z, ∑ a, ∑ b, J y z * ((G₀ y a * ∏ i : B, G₀ (x i) a) * (G₀ z b * ∏ i : (Bᶜ : Finset ι), G₀ (x i) b)) := sum_congr rfl fun y _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
        rw [hstar, hstar, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm

end Derivatives

/-! ### Bounds -/

section Bounds

variable {d : X → X → ℝ} {c : ℝ}

/-- A star with a different matrix at every edge. -/
theorem pinBound_star (hd : IsDist d) (hc : 0 ≤ c) {q : ι → X → X → ℝ} {K : ι → ℝ} (hq : ∀ i, KerBound d c (q i) (K i)) (hK : ∀ i, 0 ≤ K i) :
    PinBound d c (fun x : ι → X => ∑ w, ∏ i, q i (x i) w) (∏ i, K i) := pinBound_starSum hd hc (q := fun i w y => q i y w) (fun i => (hq i).symm hd) hK

/-- A tree with two vertices and a different matrix at every edge. -/
theorem pinBound_pairTree (hd : IsDist d) (hc : 0 ≤ c) {q₀ : X → X → ℝ} {q : ι → X → X → ℝ} {K₀ : ℝ} {K : ι → ℝ} (h₀ : KerBound d c q₀ K₀) (hK₀ : 0 ≤ K₀)
    (hq : ∀ i, KerBound d c (q i) (K i)) (hK : ∀ i, 0 ≤ K i) (B : Finset ι) :
    PinBound d c (fun x : ι → X => ∑ a, ∑ b, q₀ a b * ∏ i, q i (x i) (twoPoints B a b i)) (K₀ * ∏ i, K i) := by
  let broom (C : Finset ι) (y : Option C → X) : ℝ := ∏ i : C, q i (y (some i)) (y none)
  have hb (C : Finset ι) : PinBound d c (broom C) (∏ i : C, K i) := by
    have h1 := pinBound_star hd hc (ι := Option C) (q := fun o => o.elim (fun x y => if x = y then 1 else 0) fun i => q i) (K := fun o => o.elim 1 fun i => K i)
      (by rintro (_ | i); exacts [kerBound_one hd, hq i]) (by rintro (_ | i); exacts [zero_le_one, hK i])
    rw [Fintype.prod_option] at h1
    refine h1.mono (fun y => le_of_eq (congrArg _ ?_)) (by simp)
    simp only [Fintype.prod_option, Option.elim]
    rw [sum_eq_single (y none)]
    · simp [broom]
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  have h := (hb B).joinSum hd hc h₀ (fun i => by simp [em]) (hb Bᶜ) hK₀ (prod_nonneg fun i _ => hK i) (prod_nonneg fun i _ => hK i)
  refine h.mono (fun x => le_of_eq (congrArg _ ?_)) (le_of_eq ?_)
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [prod_twoPoints]
    rfl
  · rw [mul_assoc, prod_coe_sort B K, prod_coe_sort Bᶜ K, prod_mul_prod_compl]

variable {G r : X → X → ℝ} {C R : ℝ}

omit [DecidableEq X] [Fintype ι] in
private theorem ker_ite (hG : KerBound d c G C) (hr : KerBound d c r R) (i j : ι) : KerBound d c (if j = i then r else G) (if j = i then R else C) := by
  split_ifs
  · exact hr
  · exact hG

omit [DecidableEq X] [Fintype X] in
private theorem prod_ite_const (i : ι) : (∏ j : ι, if j = i then R else C) = R * C ^ (Fintype.card ι - 1) := by
  rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl, prod_congr rfl (g := fun _ => C) fun j hj => ite_eq_right (mem_erase.1 hj).1, prod_const,
    card_erase_of_mem (mem_univ i), card_univ]

theorem star_bound (hd : IsDist d) (hc : 0 ≤ c) (hG : KerBound d c G C) (hC : 0 ≤ C) : PinBound d c (star G : (ι → X) → ℝ) (C ^ Fintype.card ι) := by
  have h := pinBound_star hd hc (ι := ι) (fun _ => hG) fun _ => hC
  rwa [prod_const, card_univ] at h

theorem starDefect_bound (hd : IsDist d) (hc : 0 ≤ c) (hG : KerBound d c G C) (hC : 0 ≤ C) (hr : KerBound d c r R) (hR : 0 ≤ R) :
    PinBound d c (fun x : ι → X => ∑ w, prodD G r (fun _ => w) x) (Fintype.card ι * (R * C ^ (Fintype.card ι - 1))) := by
  have h := PinBound.sum (univ : Finset ι) fun i _ => pinBound_star hd hc (ι := ι) (fun j => ker_ite hG hr i j) fun j => by split_ifs <;> assumption
  simp only [prod_ite_const, sum_const, card_univ, nsmul_eq_mul] at h
  refine h.mono (fun x => le_of_eq (congrArg _ ?_)) le_rfl
  simp only [prodD]
  exact sum_comm

theorem pairTree_bound (hd : IsDist d) (hc : 0 ≤ c) (hG : KerBound d c G C) (hC : 0 ≤ C) (B : Finset ι) :
    PinBound d c (pairTree G B) (C * C ^ Fintype.card ι) := by
  have h := pinBound_pairTree hd hc hG hC (fun _ => hG) (fun _ => hC) B
  rwa [prod_const, card_univ] at h

theorem pairDefect_bound (hd : IsDist d) (hc : 0 ≤ c) (hG : KerBound d c G C) (hC : 0 ≤ C) (hr : KerBound d c r R) (hR : 0 ≤ R) (B : Finset ι) :
    PinBound d c (pairDefect G r B) (R * C ^ Fintype.card ι + Fintype.card ι * (C * (R * C ^ (Fintype.card ι - 1)))) := by
  have h1 := pinBound_pairTree hd hc hr hR (fun _ => hG) (fun _ => hC) B
  have h2 := PinBound.sum (univ : Finset ι) fun i _ => pinBound_pairTree hd hc (ι := ι) hG hC (fun j => ker_ite hG hr i j) (fun j => by split_ifs <;> assumption) B
  simp only [prod_ite_const, sum_const, card_univ, nsmul_eq_mul] at h2
  rw [prod_const, card_univ] at h1
  refine (h1.add h2).mono (fun x => le_of_eq (congrArg _ ?_)) le_rfl
  simp only [pairDefect, sum_add_distrib]
  congr 1
  simp only [prodD, mul_sum]
  calc _ = ∑ a, ∑ i, ∑ b, G a b * ∏ j, (if j = i then r else G) (x j) (twoPoints B a b j) := sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

end Bounds

end Phi44Eps.Proofs.FixedLength
