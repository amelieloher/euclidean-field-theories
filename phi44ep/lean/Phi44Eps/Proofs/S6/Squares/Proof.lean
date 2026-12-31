module

public import Phi44Eps.Statements.S6.ColourStatements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Four-colour inequality of squares

Finite character sums for Steps 2 and 3 of Lemma 6.5 (paper, lines 1276–1322).
-/

namespace Phi44Eps.Proofs
open Finset

private abbrev Bit := ZMod 2
private abbrev K := Bit × Bit
private abbrev Spin := K → Bit

private def sign (a : Bit) : ℤ := if a = 0 then 1 else -1

private theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem bit_add_self (a : Bit) : a + a = 0 := by
  revert a
  decide

private theorem sign_add (a b : Bit) : sign (a + b) = sign a * sign b := by
  revert a b
  decide

private theorem sign_prod {I : Type*} (S : Finset I) (f : I → Bit) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | insert i S hi ih => rw [sum_insert hi, prod_insert hi, sign_add, ih]

private def dot (x y : K) : Bit := x.1 * y.1 + x.2 * y.2
private def quad (x : K) : Bit := x.1 * x.2
private def swap (x : K) : K := (x.2, x.1)
private def scale (t : Bit) (x : K) : K := (t * x.1, t * x.2)

private theorem dot_add (x y z : K) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

private theorem sum_dot {I : Type*} (S : Finset I) (x : K) (f : I → K) :
    (∑ i ∈ S, dot x (f i)) = dot x (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dot]
  | insert i S hi ih => rw [sum_insert hi, sum_insert hi, dot_add, ih]

private theorem sum_sign_dot (x : K) :
    (∑ y : K, sign (dot y x)) = if x = 0 then 4 else 0 := by
  revert x
  decide

private theorem sum_sign_quad (x : K) :
    (∑ y : K, sign (quad y + dot x y)) = 2 * sign (quad x) := by
  revert x
  decide

private theorem dot_comm (x y : K) : dot x y = dot y x := by
  simp only [dot]
  ring

/-- Twice the entry in the paper at line 1283. Integer sums suffice for the entire argument. -/
private def entry (a b : Spin) (r s : K) : ℤ :=
  ∑ j : K, sign (quad s + dot s j + a j + b (j + r))

private def polynomial (p : Bit × Bit × K) (j : K) : Bit :=
  p.1 + p.2.1 * quad j + dot p.2.2 j

private def recover (a : Spin) : Bit × Bit × K :=
  (a 0, a 0 + a (1, 0) + a (0, 1) + a (1, 1), (a (1, 0) + a 0, a (0, 1) + a 0))

private theorem recover_polynomial : ∀ p : Bit × Bit × K, recover (polynomial p) = p := by
  decide

private noncomputable def spinEquiv : (Bit × Bit × K) ≃ Spin :=
  Equiv.ofBijective polynomial ((Fintype.bijective_iff_injective_and_card _).2
    ⟨Function.LeftInverse.injective recover_polynomial, by decide⟩)

private def waves (t : Bit) : (K × K) ≃ (K × K) where
  toFun p := (p.2 + scale (t + 1) p.1, p.2 + scale t p.1)
  invFun p := (p.1 + p.2, p.2 + scale t (p.1 + p.2))
  left_inv := by
    revert t
    decide
  right_inv := by
    revert t
    decide

private theorem polynomial_kernel (d t : Bit) (w z r s j : K) :
    quad s + dot s j + polynomial (0, d + t, (waves t (w, z)).1) j +
        polynomial (0, t, (waves t (w, z)).2) (j + r) =
      (quad s + t * quad r + dot (z + scale t w) r) +
        (d * quad j + dot (s + w + scale t (swap r)) j) := by
  have hw : (waves t) (w, z) = (z + scale (t + 1) w, z + scale t w) := rfl
  simp only [hw, polynomial, dot, quad, scale, swap, Prod.fst_add, Prod.snd_add, zero_add]
  have h (x y : Bit) : x * y + x * y = 0 := bit_add_self _
  linear_combination h (t * w.1) j.1 + h (t * w.2) j.2 + h (t * j.1) j.2 +
    h z.1 j.1 + h z.2 j.2

private theorem diagonal_phase :
    ∀ (t : Bit) (w z r : K),
      quad (w + scale t (swap r)) + t * quad r + dot (z + scale t w) r =
        quad w + dot z r := by
  decide

private theorem full_phase :
    ∀ (t : Bit) (w r s : K),
      quad s + t * quad r + dot (scale t w) r +
          quad (s + w + scale t (swap r)) =
        quad w + dot (swap w) s + t * dot r s := by
  decide

private theorem entry_polynomial (a b d t : Bit) (w z r s : K) :
    entry (polynomial (a, d + t, (waves t (w, z)).1))
        (polynomial (b, t, (waves t (w, z)).2)) r s =
      sign (a + b + quad w) * sign (dot z r) *
        (if d = 0 then (if s = w + scale t (swap r) then 4 else 0)
          else 2 * sign (dot (swap w) s + t * dot r s)) := by
  have hexp (j : K) :
      quad s + dot s j + polynomial (a, d + t, (waves t (w, z)).1) j +
          polynomial (b, t, (waves t (w, z)).2) (j + r) =
        (a + b) + ((quad s + t * quad r + dot (z + scale t w) r) +
          (d * quad j + dot (s + w + scale t (swap r)) j)) := by
    rw [← polynomial_kernel]
    simp only [polynomial, zero_add]
    ac_rfl
  simp_rw [entry, hexp, sign_add (a + b), sign_add (quad s + t * quad r + _),
    ← mul_sum]
  rcases bit_cases d with hd | hd
  · subst d
    simp only [zero_mul, zero_add, ite_true]
    simp_rw [dot_comm (s + w + scale t (swap r)), sum_sign_dot]
    have hz : s + w + scale t (swap r) = 0 ↔ s = w + scale t (swap r) := by
      have hh : ∀ x : K, x + x = 0 := fun x =>
        Prod.ext (bit_add_self x.1) (bit_add_self x.2)
      rw [add_assoc]
      constructor
      · intro h
        simpa [add_assoc, hh] using congrArg (· + (w + scale t (swap r))) h
      · rintro rfl
        exact hh _
    simp only [hz]
    split_ifs with hs
    · rw [hs, diagonal_phase, sign_add (quad w)]
      ring
    · simp
  · subst d
    simp only [one_mul, one_ne_zero, ite_false, sum_sign_quad]
    have hphase : quad s + t * quad r + dot (z + scale t w) r +
          quad (s + w + scale t (swap r)) =
        (quad w + dot z r) + (dot (swap w) s + t * dot r s) := by
      rw [dot_comm (z + scale t w), dot_add, dot_comm r z, dot_comm r (scale t w)]
      rw [show ∀ x y u v W : Bit, x + y + (u + v) + W =
        u + (x + y + v + W) from fun _ _ _ _ _ => by ac_rfl, full_phase]
      ac_rfl
    calc
      _ = sign (a + b) * (2 * sign (quad s + t * quad r +
          dot (z + scale t w) r + quad (s + w + scale t (swap r)))) := by
            rw [sign_add (quad s + t * quad r + dot (z + scale t w) r)]
            ring
      _ = _ := by
        rw [hphase, sign_add (quad w + dot z r), sign_add (quad w) (dot z r)]
        ring

private theorem bit_add_add (a b : Bit) : a + b + b = a := by
  rw [add_assoc, bit_add_self, add_zero]

private abbrev Parameters := Bit × Bit × K × K × Bit × Bit

/-- Coordinates `d, t, w, z, c, b`, where `c` includes the common phase in line 1320. -/
private def phaseParameters : Parameters ≃ ((Bit × Bit × K) × (Bit × Bit × K)) where
  toFun p :=
    let (d, t, w, z, c, b) := p
    ((c + b + quad w, d + t, (waves t (w, z)).1), (b, t, (waves t (w, z)).2))
  invFun p :=
    let ((a, ρ, l), (b, t, l')) := p
    let wz := (waves t).symm (l, l')
    (ρ + t, t, wz.1, wz.2, a + b + quad wz.1, b)
  left_inv := by
    rintro ⟨d, t, w, z, c, b⟩
    change (d + t + t, t, ((waves t).symm ((waves t) (w, z))).1,
      ((waves t).symm ((waves t) (w, z))).2,
      c + b + quad w + b + quad ((waves t).symm ((waves t) (w, z))).1, b) = _
    rw [Equiv.symm_apply_apply, bit_add_add,
      show (c + b + quad w) + b + quad w = (c + b + b) + quad w + quad w by ac_rfl,
      bit_add_add, bit_add_add]
  right_inv := by
    rintro ⟨⟨a, ρ, l⟩, b, t, l'⟩
    let wz := (waves t).symm (l, l')
    change ((a + b + quad wz.1 + b + quad wz.1, ρ + t + t, ((waves t) wz).1),
      b, t, ((waves t) wz).2) = _
    rw [show (waves t) wz = (l, l') from Equiv.apply_symm_apply _ _,
      show (a + b + quad wz.1) + b + quad wz.1 =
        (a + b + b) + quad wz.1 + quad wz.1 by ac_rfl, bit_add_add, bit_add_add, bit_add_add]

private def reducedEntry (d t : Bit) (w r s : K) : ℤ :=
  if d = 0 then (if s = w + scale t (swap r) then 4 else 0)
  else 2 * sign (dot (swap w) s + t * dot r s)

private theorem param_entry (p : Parameters) (r s : K) :
    entry ((phaseParameters.trans (Equiv.prodCongr spinEquiv spinEquiv)) p).1
      ((phaseParameters.trans (Equiv.prodCongr spinEquiv spinEquiv)) p).2 r s =
    sign p.2.2.2.2.1 * sign (dot p.2.2.2.1 r) *
      reducedEntry p.1 p.2.1 p.2.2.1 r s := by
  rcases p with ⟨d, t, w, z, c, b⟩
  change entry (polynomial (c + b + quad w, d + t, (waves t (w, z)).1))
    (polynomial (b, t, (waves t (w, z)).2)) r s = _
  rw [entry_polynomial]
  rw [show c + b + quad w + b + quad w = (c + b + b) + quad w + quad w by ac_rfl,
    bit_add_add, bit_add_add]
  rfl

private theorem sum_sign_bit (m : Bit) : (∑ c : Bit, sign (c * m)) =
    if m = 0 then 2 else 0 := by
  revert m
  decide

private theorem sum_sign_swap (x : K) :
    (∑ y : K, sign (dot (swap y) x)) = if x = 0 then 4 else 0 := by
  revert x
  decide

private theorem sum_bit_mul {I : Type*} (S : Finset I) (t : Bit) (f : I → Bit) :
    (∑ i ∈ S, t * f i) = t * ∑ i ∈ S, f i := by
  rw [mul_sum]

private theorem reduced_moment_nonneg {I : Type*} (S : Finset I) (r s : I → K) (d : Bit) :
    0 ≤ ∑ t : Bit, ∑ w : K, ∏ i ∈ S, reducedEntry d t w (r i) (s i) := by
  rcases bit_cases d with hd | hd
  · subst d
    refine sum_nonneg fun t _ => sum_nonneg fun w _ => prod_nonneg fun i _ => ?_
    simp only [reducedEntry, ite_true]
    split <;> decide
  · subst d
    have h (t : Bit) (w : K) :
        (∏ i ∈ S, reducedEntry 1 t w (r i) (s i)) =
          (2 : ℤ) ^ S.card * (sign (dot (swap w) (∑ i ∈ S, s i)) *
            sign (t * ∑ i ∈ S, dot (r i) (s i))) := by
      simp only [reducedEntry, one_ne_zero, ite_false, prod_mul_distrib, prod_const,
        sign_add, ← sign_prod, sum_dot, sum_bit_mul]
    have hw (t : Bit) : (∑ w : K, ∏ i ∈ S, reducedEntry 1 t w (r i) (s i)) =
        (2 : ℤ) ^ S.card * ((if (∑ i ∈ S, s i) = 0 then 4 else 0) *
          sign (t * ∑ i ∈ S, dot (r i) (s i))) := by
      simp_rw [h, ← mul_sum, ← sum_mul, sum_sign_swap]
    simp_rw [hw, ← mul_sum, sum_sign_bit]
    exact mul_nonneg (pow_nonneg (by decide) _) (mul_nonneg (by split <;> decide)
      (by split <;> decide))

/-- The nonnegative one-site moments of line 1291, with arbitrary finite multiplicities. -/
private theorem entry_moment_nonneg {I : Type*} (S : Finset I) (r s : I → K) :
    0 ≤ ∑ ab : Spin × Spin, ∏ i ∈ S, entry ab.1 ab.2 (r i) (s i) := by
  let e := phaseParameters.trans (Equiv.prodCongr spinEquiv spinEquiv)
  rw [← e.sum_comp]
  simp_rw [show ∀ p : Parameters, ∀ i, entry (e p).1 (e p).2 (r i) (s i) =
    sign p.2.2.2.2.1 * sign (dot p.2.2.2.1 (r i)) *
      reducedEntry p.1 p.2.1 p.2.2.1 (r i) (s i) from fun p i => param_entry p (r i) (s i)]
  simp only [Fintype.sum_prod_type (α₂ := Bit × K × K × Bit × Bit),
    Fintype.sum_prod_type (α₂ := K × K × Bit × Bit),
    Fintype.sum_prod_type (α₂ := K × Bit × Bit),
    Fintype.sum_prod_type (α₂ := Bit × Bit), prod_mul_distrib, ← sign_prod, sum_dot]
  have hc (c : Bit) : (∑ _i ∈ S, c) = c * (S.card : Bit) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hc]
  have hcb (z P : ℤ) :
      (∑ cb : Bit × Bit, sign (cb.1 * (S.card : Bit)) * z * P) =
        (if (S.card : Bit) = 0 then 2 else 0) * (z * (2 * P)) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, nsmul_eq_mul]
    change (∑ c : Bit, 2 * (sign (c * (S.card : Bit)) * z * P)) = _
    simp_rw [show ∀ x : ℤ, 2 * (x * z * P) = x * (z * (2 * P)) from fun x => by ring,
      ← sum_mul, sum_sign_bit]
  simp_rw [hcb]
  have hz (d t : Bit) (w : K) :
      (∑ z : K, (if (S.card : Bit) = 0 then 2 else 0) *
          (sign (dot z (∑ i ∈ S, r i)) * (2 * ∏ i ∈ S, reducedEntry d t w (r i) (s i)))) =
        ((if (S.card : Bit) = 0 then 2 else 0) *
          ((if (∑ i ∈ S, r i) = 0 then 4 else 0) * 2)) *
            ∏ i ∈ S, reducedEntry d t w (r i) (s i) := by
    rw [← mul_sum, ← sum_mul, sum_sign_dot]
    ring
  simp_rw [hz, ← mul_sum]
  exact mul_nonneg (mul_nonneg (by split <;> decide)
    (mul_nonneg (by split <;> decide) (by decide)))
    (sum_nonneg fun d _ => reduced_moment_nonneg S r s d)


private theorem orthogonal (j l : K) :
    (∑ s : K, sign (dot s (j + l))) = if j = l then 4 else 0 := by
  revert j l
  decide

private theorem entry_inner_row (a b a' b' : Spin) (r : K) :
    (∑ s : K, entry a b r s * entry a' b' r s) =
      4 * ∑ j : K, sign (a j + a' j) * sign (b (j + r) + b' (j + r)) := by
  classical
  calc
    _ = ∑ s : K, ∑ j : K, ∑ l : K, sign (dot s (j + l)) *
        sign (a j + b (j + r) + (a' l + b' (l + r))) := by
      apply sum_congr rfl
      intro s _
      rw [entry, entry, sum_mul_sum]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro l _
      rw [dot_add, ← sign_add (dot s j + dot s l)]
      rw [← sign_add (quad s + dot s j + a j + b (j + r))]
      apply congrArg sign
      calc
        _ = (quad s + quad s) + (dot s j + dot s l + (a j + b (j + r) + (a' l + b' (l + r)))) := by
          ac_rfl
        _ = _ := by rw [bit_add_self, zero_add]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [← sum_mul, orthogonal, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      rw [← sign_add]
      apply congrArg (fun x : Bit => 4 * sign x)
      ac_rfl

/-- The finite orthogonality identity (1288) for the entries doubled. -/
private theorem entry_inner (a b a' b' : Spin) :
    (∑ p : K × K, entry a b p.1 p.2 * entry a' b' p.1 p.2) =
      4 * (∑ j : K, sign (a j + a' j)) * ∑ j : K, sign (b j + b' j) := by
  rw [Fintype.sum_prod_type]
  simp_rw [entry_inner_row, ← mul_sum]
  rw [mul_assoc]
  apply congrArg (4 * ·)
  rw [sum_comm]
  have h (j : K) : (∑ r : K, sign (a j + a' j) * sign (b (j + r) + b' (j + r))) =
      sign (a j + a' j) * ∑ r : K, sign (b r + b' r) := by
    rw [← mul_sum]
    rw [show (∑ r : K, sign (b (j + r) + b' (j + r))) =
      ∑ r : K, sign (b r + b' r) from
        Equiv.sum_comp (Equiv.addLeft j) (fun r => sign (b r + b' r))]
  simp_rw [h, ← sum_mul]

private theorem entry_zero (a b : Spin) (s : K) :
    entry a b 0 s = ∑ r : K, sign (quad s + dot s r) * (sign (a r) * sign (b r)) := by
  simp only [entry, add_zero, sign_add, mul_assoc]


section FiniteGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private abbrev Occurrence (E : Type*) := Fin 4 ⊕ (E × Bool)

private def site (x y : E → V) (v : Fin 4 → V) : Occurrence E → V :=
  Sum.elim v fun e => if e.2 then x e.1 else y e.1

private def tag {C : Type*} (p : Fin 4 → C) (c : E → C) : Occurrence E → C :=
  Sum.elim p fun e => c e.1

private def labels {C : Type*} (x y : E → V) (v : Fin 4 → V) (p : Fin 4 → C) (c : E → C)
    (i : Occurrence E) : V × C := (site x y v i, tag p c i)

/-- The incidences, including the four marked occurrences, are even at each site and colour. -/
private def balanced {C : Type*} [DecidableEq C] (x y : E → V) (v : Fin 4 → V)
    (p : Fin 4 → C) (c : E → C) : Prop :=
  ∀ w : V × C, (#{i | labels x y v p c i = w} : Bit) = 0

private noncomputable def count {C : Type*} [Fintype C] [DecidableEq C]
    (x y : E → V) (v : Fin 4 → V) (p : Fin 4 → C) : ℕ := by
  classical
  exact #{c : E → C | balanced x y v p c}

omit [Fintype V] [DecidableEq E] in
private theorem balanced_relabel {C D : Type*} [DecidableEq C] [DecidableEq D]
    (e : C ≃ D) (x y : E → V) (v : Fin 4 → V) (p : Fin 4 → C) (c : E → C) :
    balanced x y v p c ↔ balanced x y v (e ∘ p) (e ∘ c) := by
  unfold balanced
  let f := Equiv.prodCongr (Equiv.refl V) e
  have h (i : Occurrence E) : labels x y v (e ∘ p) (e ∘ c) i = f (labels x y v p c i) := by
    cases i <;> rfl
  constructor
  · intro hb w
    obtain ⟨u, rfl⟩ := f.surjective w
    simpa only [h, f.injective.eq_iff] using hb u
  · intro hb w
    simpa only [h, f.injective.eq_iff] using hb (f w)

omit [Fintype V] in
/-- Relabelling the colours preserves the count, as used at line 1260. -/
private theorem count_relabel {C D : Type*} [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] (e : C ≃ D)
    (x y : E → V) (v : Fin 4 → V) (p : Fin 4 → C) :
    count x y v (e ∘ p) = count x y v p := by
  classical
  let f := (Equiv.refl E).arrowCongr e
  unfold count
  rw [← Fintype.subtype_card _ (fun c => mem_filter_univ _),
    ← Fintype.subtype_card _ (fun c => mem_filter_univ _)]
  exact (Fintype.card_congr (f.subtypeEquiv (balanced_relabel e x y v p))).symm

private theorem sum_linear_sign {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I]
    (f : I → W) :
    (∑ a : W → Bit, ∏ i, sign (a (f i))) =
      if ∀ w, (#{i | f i = w} : Bit) = 0 then (∏ _w : W, (2 : ℤ)) else 0 := by
  classical
  have h (a : W → Bit) :
      (∏ i, sign (a (f i))) = ∏ w, sign (a w * (#{i | f i = w} : Bit)) := by
    rw [← Finset.prod_fiberwise' univ f (fun w => sign (a w))]
    apply prod_congr rfl
    intro w _
    rw [← sign_prod, sum_const, nsmul_eq_mul, mul_comm (a w)]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun w (z : Bit) => sign (z * (#{i | f i = w} : Bit)))]
  simp_rw [sum_sign_bit]
  split_ifs with h
  · exact prod_congr rfl fun w _ => ite_eq_left (h w)
  · push Not at h
    obtain ⟨w, hw⟩ := h
    exact prod_eq_zero (mem_univ w) (ite_eq_right hw)

private def spinWeight (x y : E → V) (v : Fin 4 → V) (p : Fin 4 → K) (a : V × K → Bit) : ℤ :=
  (∏ i, sign (a (v i, p i))) * ∏ e, ∑ j : K, sign (a (x e, j) + a (y e, j))

private theorem sum_spinWeight (x y : E → V) (v : Fin 4 → V) (p : Fin 4 → K) :
    (∑ a, spinWeight x y v p a) = (∏ _w : V × K, (2 : ℤ)) * (count x y v p : ℤ) := by
  classical
  simp_rw [spinWeight, Fintype.prod_sum, mul_sum]
  have h (a : V × K → Bit) (c : E → K) :
      (∏ i, sign (a (v i, p i))) * (∏ e, sign (a (x e, c e) + a (y e, c e))) =
        ∏ i, sign (a (labels x y v p c i)) := by
    simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
      labels, site, tag, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false,
      sign_add]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [sum_linear_sign]
  rw [count, Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases hb : balanced x y v p c <;> simp [balanced] at *

private def jointSpins : (V → Spin × Spin) ≃ ((V × K → Bit) × (V × K → Bit)) where
  toFun f := (fun w => (f w.1).1 w.2, fun w => (f w.1).2 w.2)
  invFun p := fun u => (fun j => p.1 (u, j), fun j => p.2 (u, j))
  left_inv f := by rfl
  right_inv p := by rfl

private theorem global_moment_nonneg {I : Type*} [Fintype I] (v : I → V) (q : I → K × K) :
    0 ≤ ∑ a : V → Spin × Spin, ∏ i, entry (a (v i)).1 (a (v i)).2 (q i).1 (q i).2 := by
  classical
  have h (a : V → Spin × Spin) :
      (∏ i, entry (a (v i)).1 (a (v i)).2 (q i).1 (q i).2) =
        ∏ u : V, ∏ i ∈ univ.filter (fun i => v i = u),
          entry (a u).1 (a u).2 (q i).1 (q i).2 := by
    symm
    rw [← Finset.prod_fiberwise univ v]
    exact prod_congr rfl fun u _ => prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (u : V) (ab : Spin × Spin) =>
    ∏ i ∈ univ.filter (fun i => v i = u), entry ab.1 ab.2 (q i).1 (q i).2)]
  exact prod_nonneg fun u _ => entry_moment_nonneg _ (Prod.fst ∘ q) (Prod.snd ∘ q)


private def coord : Fin 4 ≃ K := (finProdFinEquiv (m := 2) (n := 2)).symm

private def coefficient (p : Fin 4 → K) : ℤ :=
  ∏ i, sign (quad (coord i) + dot (coord i) (p i))

private def witness (x y : E → V) (v : Fin 4 → V) (a : V → Spin × Spin) : ℤ :=
  (∏ i, entry (a (v i)).1 (a (v i)).2 0 (coord i)) *
    ∏ e, ∑ q : K × K, entry (a (x e)).1 (a (x e)).2 q.1 q.2 *
      entry (a (y e)).1 (a (y e)).2 q.1 q.2

private theorem sum_witness_nonneg (x y : E → V) (v : Fin 4 → V) :
    0 ≤ ∑ a, witness x y v a := by
  classical
  unfold witness
  simp_rw [Fintype.prod_sum (fun e (q : K × K) =>
    entry (_ : Spin) (_ : Spin) q.1 q.2 * entry (_ : Spin) (_ : Spin) q.1 q.2), mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun c _ => ?_
  let q : Occurrence E → K × K := Sum.elim (fun i => (0, coord i)) (fun e => c e.1)
  have h (a : V → Spin × Spin) :
      (∏ i, entry (a (site x y v i)).1 (a (site x y v i)).2 (q i).1 (q i).2) =
        (∏ i, entry (a (v i)).1 (a (v i)).2 0 (coord i)) *
          ∏ e, entry (a (x e)).1 (a (x e)).2 (c e).1 (c e).2 *
            entry (a (y e)).1 (a (y e)).2 (c e).1 (c e).2 := by
    simp [Fintype.prod_prod_type, site, q]
  simpa only [h] using global_moment_nonneg (site x y v) q

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem witness_expansion (x y : E → V) (v : Fin 4 → V) (a : V → Spin × Spin) :
    witness x y v a =
      (4 : ℤ) ^ Fintype.card E *
        ∑ p, coefficient p *
          (spinWeight x y v p (jointSpins a).1 * spinWeight x y v p (jointSpins a).2) := by
  classical
  unfold witness
  simp_rw [entry_zero, entry_inner, Fintype.prod_sum (fun i (j : K) =>
      sign (quad (coord i) + dot (coord i) j) * (_ * _)),
    prod_mul_distrib, prod_const]
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [coefficient, spinWeight, jointSpins, Equiv.coe_fn_mk, Fintype.card]
  ring

private theorem weighted_squares_nonneg (x y : E → V) (v : Fin 4 → V) :
    0 ≤ ∑ p, coefficient p * (count x y v p : ℤ) ^ 2 := by
  classical
  have h := sum_witness_nonneg x y v
  simp_rw [witness_expansion, ← mul_sum] at h
  rw [sum_comm] at h
  have hsq (p : Fin 4 → K) :
      (∑ a : V → Spin × Spin, coefficient p *
          (spinWeight x y v p (jointSpins a).1 * spinWeight x y v p (jointSpins a).2)) =
        coefficient p * ((∏ _w : V × K, (2 : ℤ)) ^ 2 * (count x y v p : ℤ) ^ 2) := by
    rw [← mul_sum, Equiv.sum_comp jointSpins (fun ab =>
      spinWeight x y v p ab.1 * spinWeight x y v p ab.2), Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul, sum_spinWeight]
    ring
  simp_rw [hsq, mul_left_comm (coefficient _) (_ ^ 2) (_ ^ 2), ← mul_sum] at h
  have hE : 0 < (4 : ℤ) ^ Fintype.card E := pow_pos (by decide) _
  have hV : 0 < (∏ _w : V × K, (2 : ℤ)) ^ 2 :=
    pow_pos (prod_pos fun _ _ => by decide) _
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hE) hV


omit [DecidableEq E] in
private theorem balanced_even {C : Type*} [DecidableEq C] (x y : E → V) (v : Fin 4 → V)
    (p : Fin 4 → C) (c : E → C) (h : balanced x y v p c) (j : C) :
    (#{i | p i = j} : Bit) = 0 := by
  classical
  have H (u : V) : (∑ i : Occurrence E, if labels x y v p c i = (u, j) then (1 : Bit) else 0) = 0 := by
    simpa only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, Nat.cast_ite, Nat.cast_zero] using h (u, j)
  have htag (i : Occurrence E) :
      (∑ u : V, if labels x y v p c i = (u, j) then (1 : Bit) else 0) =
        if tag p c i = j then 1 else 0 := by
    by_cases hj : tag p c i = j <;> simp [labels, hj]
  have hs : (∑ u, ∑ i : Occurrence E, if labels x y v p c i = (u, j) then (1 : Bit) else 0) = 0 := by
    simp only [H, sum_const_zero]
  rw [sum_comm] at hs
  simp only [htag, Fintype.sum_sum_type, Fintype.sum_prod_type, tag, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_bool] at hs
  have hz : (∑ e : E, ((if c e = j then (1 : Bit) else 0) + (if c e = j then 1 else 0))) = 0 :=
    sum_eq_zero fun _ _ => bit_add_self _
  change (∑ i : Fin 4, if p i = j then (1 : Bit) else 0) +
    (∑ e : E, ((if c e = j then (1 : Bit) else 0) + (if c e = j then 1 else 0))) = 0 at hs
  rw [hz, add_zero] at hs
  simpa only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter,
    Nat.cast_ite, Nat.cast_zero] using hs

private def pattern {C : Type*} (m : Fin 4) (r s : C) : Fin 4 → C :=
  ![![r, r, r, r], ![r, r, s, s], ![r, s, r, s], ![r, s, s, r]] m

private def category (p : Fin 4 → K) : Option (Fin 4) :=
  if p 0 = p 1 ∧ p 0 = p 2 ∧ p 0 = p 3 then some 0
  else if p 0 = p 1 ∧ p 2 = p 3 then some 1
  else if p 0 = p 2 ∧ p 1 = p 3 then some 2
  else if p 0 = p 3 ∧ p 1 = p 2 then some 3
  else none

private def secondColour (p : Fin 4 → K) (m : Fin 4) : K :=
  if m = 1 then p 2 else p 1

private theorem category_shape {p : Fin 4 → K} {m : Fin 4} (h : category p = some m) :
    p = pattern m (p 0) (secondColour p m) ∧ (m = 0 ↔ p 0 = secondColour p m) := by
  unfold category at h
  split at h
  · obtain ⟨h1, h2, h3⟩ := ‹p 0 = p 1 ∧ p 0 = p 2 ∧ p 0 = p 3›
    cases h
    refine ⟨?_, by simp [secondColour, h1]⟩
    funext i
    fin_cases i <;> first | rfl | exact h1.symm | exact h2.symm | exact h3.symm
  · rename_i h0
    split at h
    · obtain ⟨h1, h2⟩ := ‹p 0 = p 1 ∧ p 2 = p 3›
      cases h
      have hn : p 0 ≠ p 2 := fun he => h0 ⟨h1, he, he.trans h2⟩
      refine ⟨?_, by simp [secondColour, hn]⟩
      funext i
      fin_cases i <;> simp [pattern, secondColour, h1, h2]
    · split at h
      · obtain ⟨h1, h2⟩ := ‹p 0 = p 2 ∧ p 1 = p 3›
        cases h
        have hn : p 0 ≠ p 1 := fun he => h0 ⟨he, h1, he.trans h2⟩
        refine ⟨?_, by simp [secondColour, hn]⟩
        funext i
        fin_cases i <;> simp [pattern, secondColour, h1, h2]
      · split at h
        · obtain ⟨h1, h2⟩ := ‹p 0 = p 3 ∧ p 1 = p 2›
          cases h
          have hn : p 0 ≠ p 1 := fun he => h0 ⟨he, he.trans h2, h1⟩
          refine ⟨?_, by simp [secondColour, hn]⟩
          funext i
          fin_cases i <;> simp [pattern, secondColour, h1, h2]
        · cases h

private theorem category_not_none (p : Fin 4 → K) (hp : ∀ j : K, (#{i | p i = j} : Bit) = 0) :
    category p ≠ none := by
  have H (j : K) :
      (if p 0 = j then (1 : Bit) else 0) + (if p 1 = j then 1 else 0) +
        ((if p 2 = j then 1 else 0) + (if p 3 = j then 1 else 0)) = 0 := by
    simpa only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, Nat.cast_ite,
      Nat.cast_zero, Fin.sum_univ_four, Nat.cast_add, add_assoc] using hp j
  have paired : p 0 = p 1 ∨ p 0 = p 2 ∨ p 0 = p 3 := by
    by_contra! h
    simpa [h.1.symm, h.2.1.symm, h.2.2.symm] using H (p 0)
  have no_single (a b c d : K)
      (h : (if a = c then (1 : Bit) else 0) + (if b = c then 1 else 0) +
          ((if c = c then 1 else 0) + (if d = c then 1 else 0)) = 0)
      (hab : a = b) : c = d := by
    by_contra hn
    rw [← hab, bit_add_self] at h
    simp [show d ≠ c from fun hd => hn hd.symm] at h
  rcases paired with h | h | h
  · have h' := no_single _ _ _ _ (H (p 2)) h
    simp [category, h, h']
    split_ifs <;> decide
  · have hh :
        (if p 0 = p 1 then (1 : Bit) else 0) + (if p 2 = p 1 then 1 else 0) +
          ((if p 1 = p 1 then 1 else 0) + (if p 3 = p 1 then 1 else 0)) = 0 := by
      convert H (p 1) using 1
      ac_rfl
    have h' := no_single _ _ _ _ hh h
    simp [category, h, h']
    split_ifs <;> decide
  · have hh :
        (if p 0 = p 1 then (1 : Bit) else 0) + (if p 3 = p 1 then 1 else 0) +
          ((if p 1 = p 1 then 1 else 0) + (if p 2 = p 1 then 1 else 0)) = 0 := by
      convert H (p 1) using 1
      ac_rfl
    have h' := no_single _ _ _ _ hh h
    simp [category, h, h']
    split_ifs <;> decide

private theorem category_pattern (m : Fin 4) (r s : K) (h : m = 0 ↔ r = s) :
    category (pattern m r s) = some m := by
  fin_cases m <;> simp_all [category, pattern, eq_comm]

private theorem category_coefficient (m : Fin 4) :
    (∑ p : Fin 4 → K, if category p = some m then coefficient p else 0) =
      if m = 0 then -4 else 4 := by
  classical
  rw [← sum_filter]
  calc
    _ = ∑ q ∈ univ.filter (fun q : K × K => m = 0 ↔ q.1 = q.2),
        coefficient (pattern m q.1 q.2) := by
      apply sum_nbij' (fun p => (p 0, secondColour p m)) (fun q => pattern m q.1 q.2)
      · intro p hp
        exact (mem_filter_univ _).2 (category_shape ((mem_filter_univ p).1 hp)).2
      · intro q hq
        exact (mem_filter_univ _).2 (category_pattern m q.1 q.2 ((mem_filter_univ q).1 hq))
      · intro p hp
        exact (category_shape ((mem_filter_univ p).1 hp)).1.symm
      · intro q hq
        have h := (mem_filter_univ q).1 hq
        fin_cases m <;> simp_all [pattern, secondColour]
        exact Prod.ext (Eq.symm ‹q.1 = q.2›) rfl
      · intro p hp
        exact congrArg coefficient (category_shape ((mem_filter_univ p).1 hp)).1
    _ = _ := by fin_cases m <;> decide

private theorem pair_permutation {C : Type*} [DecidableEq C] {a b r s : C}
    (hab : a ≠ b) (hrs : r ≠ s) : ∃ e : C ≃ C, e a = r ∧ e b = s := by
  let f := Equiv.swap a r
  have ha : f a = r := Equiv.swap_apply_left _ _
  have hb : f b ≠ r := fun h => hab (f.injective (ha.trans h.symm))
  refine ⟨f.trans (Equiv.swap (f b) s), ?_, ?_⟩
  · rw [Equiv.trans_apply, ha, Equiv.swap_apply_of_ne_of_ne hb.symm hrs]
  · exact Equiv.swap_apply_left _ _

private theorem comp_pattern {C D : Type*} (f : C → D) (m : Fin 4) (r s : C) :
    f ∘ pattern m r s = pattern m (f r) (f s) := by
  funext i
  fin_cases m <;> fin_cases i <;> rfl

private theorem count_category (x y : E → V) (v : Fin 4 → V) {r s : K} (hrs : r ≠ s)
    (p : Fin 4 → K) :
    (count x y v p : ℤ) ^ 2 =
      ∑ m : Fin 4, if category p = some m then (count x y v (pattern m r s) : ℤ) ^ 2 else 0 := by
  classical
  cases hcat : category p with
  | none =>
    have hzero : count x y v p = 0 := by
      unfold count
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact category_not_none p (balanced_even x y v p c (mem_filter.1 hc).2) hcat
    simp [hzero]
  | some m =>
    have hcount : count x y v p = count x y v (pattern m r s) := by
      obtain ⟨he, hsame⟩ := category_shape hcat
      by_cases hm : m = 0
      · subst m
        have h (e : K ≃ K) : e ∘ p = pattern 0 (e (p 0)) (e (secondColour p 0)) := by
          exact (congrArg (fun q => e ∘ q) he).trans (comp_pattern e 0 _ _)
        let e := Equiv.swap (p 0) r
        have hl : e (p 0) = r := Equiv.swap_apply_left _ _
        have hr : e ∘ p = pattern 0 r s := by
          rw [h e, hl]
          rfl
        rw [← hr, count_relabel]
      · obtain ⟨e, he0, he1⟩ := pair_permutation (fun h => hm (hsame.mpr h)) hrs
        have hs' : e ∘ p = pattern m r s :=
          (congrArg (fun q => e ∘ q) he).trans (by rw [comp_pattern, he0, he1])
        rw [← hs', count_relabel]
    simp [hcount]

private theorem count_squares (x y : E → V) (v : Fin 4 → V) {r s : K} (hrs : r ≠ s) :
    count x y v (pattern 0 r s) ^ 2 ≤ count x y v (pattern 1 r s) ^ 2 +
      count x y v (pattern 2 r s) ^ 2 + count x y v (pattern 3 r s) ^ 2 := by
  have h := weighted_squares_nonneg x y v
  have hexp (p : Fin 4 → K) :
      coefficient p * (count x y v p : ℤ) ^ 2 =
        ∑ m : Fin 4, if category p = some m then coefficient p *
          (count x y v (pattern m r s) : ℤ) ^ 2 else 0 := by
    rw [count_category x y v hrs, mul_sum]
    simp only [mul_ite, mul_zero]
  simp_rw [hexp] at h
  rw [sum_comm] at h
  have hsum (m : Fin 4) :
      (∑ p, if category p = some m then coefficient p * (count x y v (pattern m r s) : ℤ) ^ 2 else 0) =
        (if m = 0 then -4 else 4) * (count x y v (pattern m r s) : ℤ) ^ 2 := by
    calc
      _ = (∑ p, if category p = some m then coefficient p else 0) *
          (count x y v (pattern m r s) : ℤ) ^ 2 := by rw [sum_mul]; simp only [ite_mul, zero_mul]
      _ = _ := by rw [category_coefficient]
  simp_rw [hsum] at h
  rw [Fin.sum_univ_four] at h
  norm_num at h
  exact_mod_cast (show (count x y v (pattern 0 r s) : ℤ) ^ 2 ≤
      (count x y v (pattern 1 r s) : ℤ) ^ 2 + (count x y v (pattern 2 r s) : ℤ) ^ 2 +
        (count x y v (pattern 3 r s) : ℤ) ^ 2 from by linarith only [h])

end FiniteGraph

section Currents

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Edge (k : Current V) := Σ e : Bond V, Fin (k e)

omit [Fintype V] in
private theorem source_card {C : Type*} [DecidableEq C] (v : Fin 4 → V)
    (p : Fin 4 → C) (u : V) (j : C) :
    #{i : {i // p i = j} | v i = u} = #{i : Fin 4 | v i = u ∧ p i = j} := by
  refine card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    exact (mem_filter_univ _).2 ⟨(mem_filter.1 hi).2, i.2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro i hi
    obtain ⟨hv, hp⟩ := (mem_filter_univ _).1 hi
    exact ⟨⟨i, hp⟩, (mem_filter_univ _).2 hv, rfl⟩

private theorem incidence_card (k : Current V) (x y : Bond V → V)
    (hxy : ∀ e : Bond V, s(x e, y e) = e.1) (v : Fin 4 → V)
    (p : Fin 4 → Fin 4) (c : Colouring k (Fin 4)) (u : V) (j : Fin 4) :
    #{i : Occurrence (Edge k) | labels (x ∘ Sigma.fst) (y ∘ Sigma.fst) v p
        (fun e => c e.1 e.2) i = (u, j)} =
      #{i : {i // p i = j} | v i = u} + (c.current j).degree u := by
  classical
  rw [source_card]
  simp only [Finset.card_eq_sum_ones, sum_filter, Current.degree, Colouring.current]
  rw [Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [labels, site, tag, Sum.elim_inl, Prod.mk.injEq]
  · rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    apply sum_congr rfl
    intro e _
    simp only [← hxy e, Sym2.mem_iff]
    have hn : x e ≠ y e := by
      intro he
      apply e.2
      rw [← hxy e, he]
      rfl
    by_cases hu : u = x e ∨ u = y e
    · rw [ite_eq_left hu]
      apply sum_congr rfl
      intro i _
      simp only [Fintype.sum_bool, labels, site, tag, Sum.elim_inr, Function.comp_apply,
        ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq]
      rcases hu with rfl | rfl
      · simp [hn, eq_comm]
      · simp [hn, eq_comm]
    · rw [ite_eq_right hu]
      push Not at hu
      simp only [Fintype.sum_bool, labels, site, tag, Sum.elim_inr, Function.comp_apply,
        ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq, Ne.symm hu.1, Ne.symm hu.2,
        false_and, add_zero, sum_const_zero]

private theorem bit_zero_add : ∀ a b : Bit, a + b = 0 ↔ (a ≠ 0 ↔ b ≠ 0) := by
  decide

private theorem current_count (k : Current V) (x y : Bond V → V)
    (hxy : ∀ e : Bond V, s(x e, y e) = e.1) (v : Fin 4 → V) (p : Fin 4 → Fin 4) :
    count (x ∘ Sigma.fst : Edge k → V) (y ∘ Sigma.fst) v p = colourCount k v p := by
  classical
  let e : Colouring k (Fin 4) ≃ (Edge k → Fin 4) :=
    ⟨fun c d => c d.1 d.2, fun c b i => c ⟨b, i⟩, by intro c; rfl, by intro c; rfl⟩
  have he (c : Colouring k (Fin 4)) :
      c.HasSources v p ↔ balanced (x ∘ Sigma.fst) (y ∘ Sigma.fst) v p (e c) := by
    have H (u : V) (j : Fin 4) :
        (#{i : Occurrence (Edge k) | labels (x ∘ Sigma.fst) (y ∘ Sigma.fst) v p (e c) i =
            (u, j)} : Bit) = 0 ↔ (u ∈ (c.current j).sources ↔
              u ∈ oddSites (fun i : {i // p i = j} => v i)) := by
      simp only [e, Equiv.coe_fn_mk, incidence_card k x y hxy v p c, Nat.cast_add, bit_zero_add]
      simp only [Current.sources, oddSites, mem_filter_univ, ZMod.natCast_ne_zero_iff_odd]
      exact Iff.comm
    simp only [Colouring.HasSources, balanced, Finset.ext_iff, Prod.forall, H]
    exact ⟨fun h u j => h j u, fun h j u => h u j⟩
  unfold count colourCount
  rw [← Fintype.subtype_card _ (fun c => mem_filter_univ _),
    ← Fintype.subtype_card _ (fun c => mem_filter_univ _)]
  exact (Fintype.card_congr (e.subtypeEquiv he)).symm

end Currents

/-- Lemma 6.5, Steps 2 and 3 (paper, lines 1276–1322). -/
public theorem fourColourSquares : FourColourSquares.Stmt := by
  intro V _ _ k v r s hrs
  classical
  have h (e : Bond V) : ∃ x y : V, s(x, y) = e.1 := by
    obtain ⟨⟨x, y⟩, h⟩ := Sym2.mk_surjective e.1
    exact ⟨x, y, h⟩
  choose x y hxy using h
  have bridge (m : Fin 4) :
      count (x ∘ Sigma.fst : Edge k → V) (y ∘ Sigma.fst) v (pattern m (coord r) (coord s)) =
        colourCount k v (pattern m r s) := by
    rw [← comp_pattern, count_relabel, current_count k x y hxy]
  have hs := count_squares (x ∘ Sigma.fst : Edge k → V) (y ∘ Sigma.fst) v
    (coord.injective.ne hrs)
  simp only [bridge] at hs
  simpa [pattern] using hs

end Phi44Eps.Proofs
