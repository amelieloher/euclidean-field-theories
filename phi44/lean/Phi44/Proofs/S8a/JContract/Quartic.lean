module

public import Phi44.Proofs.S8a.JContract.Cancellation
import Phi44.Proofs.S8a.JContract.Transfer
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S7.Capacity.Weighted

/-!
# Quartic pointwise and norm estimates

Paper lines 1975–1981. The distance from the subtraction point is paid for
using part of the input exponential weight.
-/

open Matrix Finset

namespace Phi44.Proofs.JContract

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem absorb {a S : ℝ} (ha : 0 < a) :
    S ≤ a⁻¹ * Real.exp (a * S) := by
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ ha).mpr (by linarith only [Real.add_one_le_exp (a * S)])

private theorem fourthPower {b C : ℝ} (hb : b ≠ 0) :
    (C / b)^4 * b^4 = C^4 := by rw [← mul_pow, div_mul_cancel₀ _ hb]

/-- The extra inverse block factor in the pointwise quartic bound. -/
public theorem quarticPointwise
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {c C r q L : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 < r)
    (hq : q ≤ c / 2) (hrb : 8 * (c / (b : ℝ)) ≤ r / 4)
    (hL : 0 ≤ L)
    (hmass : ∀ x : TorusSite (b * N), ∑ u, decay (r / 2) x u ≤ L)
    (hJ : ∀ x y, |J x y| ≤ (C / b) * decay (c / b) x (scaleSite b y))
    (hgrad : ∀ x y k, |J (x + unitSite k) y - J x y| ≤
      ((C / b) / b) * decay (c / b) x (scaleSite b y))
    (F : (Fin 4 → TorusSite (b * N)) → ℝ)
    (hF : TensorTranslationInvariant F) (hzero : tensorTotal F = 0)
    (ε : ℝ) (hbound : ∀ xs, |F xs| ≤ ε * env r 1 xs) (ys : Fin 4 → TorusSite N) :
    |contract (fun _ => J) F ys| ≤
      (12 * C ^ 4 * (r / 4)⁻¹ * L ^ 4 * Real.exp (2 * c) ^ 4) * (b : ℝ)⁻¹ * ε * env q 1 ys := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he : c / (b : ℝ) * b = c := div_mul_cancel₀ _ hb.ne'
  let s := c / (b : ℝ)
  let M := C / (b : ℝ)
  have hs : 0 ≤ s := div_nonneg hc.le hb.le
  have hM : 0 ≤ M := div_nonneg hC hb.le
  have hε : 0 ≤ ε := by
    have hh := hbound (fun _ => 0)
    have hpos : 0 < env r (1 : TorusField (b * N)) (fun _ : Fin 4 => 0) := by
      unfold env
      exact sum_pos (fun _ _ => by simp only [Pi.one_apply, one_mul]; exact Real.exp_pos _) univ_nonempty
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh) hpos
  let Q := 12 * M ^ 4 / (b : ℝ) * (r / 4)⁻¹
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hpt (xs : Fin 4 → TorusSite (b * N)) (z : TorusSite (b * N)) :
      Real.exp (-r * ∑ i, torusDist z (xs i)) * |quarticDifference J xs ys| ≤
        Q * ((∏ i, decay (r / 2) z (xs i)) * ∏ i, decay s z (scaleSite b (ys i))) := by
    let S := ∑ i, torusDist z (xs i)
    have hS : 0 ≤ S := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hh := quarticKernel J hs hM hJ hgrad xs ys z
    have hex : Real.exp (-r * S) * (S * Real.exp (8 * s * S)) ≤
        (r / 4)⁻¹ * Real.exp (-(r / 2) * S) := calc
      _ ≤ Real.exp (-r * S) * (((r / 4)⁻¹ * Real.exp ((r / 4) * S)) * Real.exp (8 * s * S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (absorb (by positivity)) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = (r / 4)⁻¹ * Real.exp (-r * S + (r / 4) * S + 8 * s * S) := by
        simp only [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_right hrb hS
        change 8 * s * S ≤ r / 4 * S at h
        linarith only [h])) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex
      (show 0 ≤ 12 * M ^ 4 / (b : ℝ) by positivity))
      (prod_nonneg (s := (univ : Finset (Fin 4))) fun i _ => (decay_pos s z (scaleSite b (ys i))).le)
    refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
    convert hmul using 1
    · ring
    · simp only [Q, decay, ← Real.exp_sum, ← mul_sum, S]
      ring
  have hsum : (∑ xs : Fin 4 → TorusSite (b * N), ∑ z,
      Q * ((∏ i, decay (r / 2) z (xs i)) * ∏ i, decay s z (scaleSite b (ys i)))) ≤
        (Q * L ^ 4) * ∑ z : TorusSite (b * N), ∏ i, decay s z (scaleSite b (ys i)) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro z _
    rw [← mul_sum, ← sum_mul, ← Fintype.prod_sum]
    have hp : (∏ _ : Fin 4, ∑ u, decay (r / 2) z u) ≤ L ^ 4 := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (decay_pos ..).le) (hmass z) _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp ?_) hQ).trans_eq (by ring)
    exact prod_nonneg fun _ _ => (decay_pos ..).le
  have hblock := blockEnvelopePlain ys hs (by change q ≤ c / (b : ℝ) * b / 2; rwa [he])
    (fun z i => decay s z (scaleSite b (ys i))) (fun _ _ => (decay_pos ..).le)
    (fun _ _ => by rw [one_mul]) zero_le_one
  simp only [one_mul, show 2 * s * b = 2 * c by rw [mul_assoc, he]] at hblock
  rw [contractSubtract J F hF hzero]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ε * ∑ xs : Fin 4 → TorusSite (b * N), ∑ z,
        Real.exp (-r * ∑ i, torusDist z (xs i)) * |quarticDifference J xs ys| := by
      rw [mul_sum]
      apply sum_le_sum
      intro xs _
      rw [abs_mul]
      simpa only [env, Pi.one_apply, one_mul, sum_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right (hbound xs) (abs_nonneg (quarticDifference J xs ys))
    _ ≤ ε * (Q * L ^ 4 * ∑ z : TorusSite (b * N), ∏ i, decay s z (scaleSite b (ys i))) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum fun xs _ => sum_le_sum fun z _ => hpt xs z).trans hsum) hε
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hblock
        (mul_nonneg hQ (pow_nonneg hL 4))) hε
      refine hh.trans_eq ?_
      dsimp only [Q, M]
      have hpow := fourthPower (C := C) hb.ne'
      linear_combination (ε * (12 / (b : ℝ) * (r / 4)⁻¹ * L ^ 4 * Real.exp (2 * c)^4 * env q 1 ys)) * hpow

private theorem sumTail {X : Type*} [Fintype X] (f : (Fin 3 → X) → ℝ) :
    ∑ xs, f xs = ∑ x, ∑ y, ∑ z, f ![x, y, z] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => X)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← (Fin.consEquiv (fun _ : Fin 2 => X)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun u => by
    congr 1
    funext j
    fin_cases j <;> rfl)

private noncomputable def normRow {n : ℕ} [NeZero n] (ρ : ℝ)
    (F : (Fin 4 → TorusSite n) → ℝ) (x : TorusSite n) :=
  ∑ xs : Fin 3 → TorusSite n,
    Real.exp (ρ * (∑ i, torusDist x (xs i)) / 4) * |F (Fin.cons x xs)|

private theorem normRows {n : ℕ} [NeZero n] (ρ : ℝ)
    (F : (Fin 4 → TorusSite n) → ℝ) :
    norm4 ρ F = ⨆ x, normRow ρ F x := by
  unfold norm4 normRow
  congr 1
  funext x
  rw [sumTail]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rfl

public theorem norm4Nonneg {n : ℕ} [NeZero n] (ρ : ℝ)
    (F : (Fin 4 → TorusSite n) → ℝ) : 0 ≤ norm4 ρ F := by
  rw [normRows]
  exact (show 0 ≤ normRow ρ F 0 from sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (le_ciSup (Set.finite_range _).bddAbove 0)

/-- The extra inverse block factor in the quartic norm. -/
public theorem quarticNorm
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {c C ρ U V : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hρc : ρ ≤ c / 3) (hρb : 8 * (c / (b : ℝ)) ≤ ρ / 8)
    (hU : 0 ≤ U)
    (hcoarse : ∀ x : TorusSite (b * N), ∑ y : TorusSite N, decay (c / 2 / b) x (scaleSite b y) ≤ U)
    (hfine : ∀ y : TorusSite N, ∑ x : TorusSite (b * N), decay (c / 2 / b) x (scaleSite b y) ≤ V * (b : ℝ)^4)
    (hJ : ∀ x y, |J x y| ≤ (C / b) * decay (c / b) x (scaleSite b y))
    (hgrad : ∀ x y k, |J (x + unitSite k) y - J x y| ≤
      ((C / b) / b) * decay (c / b) x (scaleSite b y))
    (F : (Fin 4 → TorusSite (b * N)) → ℝ)
    (hF : TensorTranslationInvariant F) (hzero : tensorTotal F = 0) :
    norm4 ρ (contract (fun _ => J) F) ≤
      (12 * C ^ 4 * (ρ / 8)⁻¹ * U ^ 3 * V) * (b : ℝ)⁻¹ * norm4 ρ F := by
  classical
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  let s := c / (b : ℝ)
  let M := C / (b : ℝ)
  let Q := 12 * M ^ 4 / (b : ℝ) * (ρ / 8)⁻¹
  have hs : 0 ≤ s := div_nonneg hc.le hb.le
  have hM : 0 ≤ M := div_nonneg hC hb.le
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let P (x : TorusSite (b * N)) (y : TorusSite N) := decay (c / 2 / b) x (scaleSite b y)
  let w {n : ℕ} (x : TorusSite n) (xs : Fin 3 → TorusSite n) :=
    Real.exp (ρ * (∑ i, torusDist x (xs i)) / 4)
  have hw {n : ℕ} (x : TorusSite n) (xs : Fin 3 → TorusSite n) : 0 ≤ w x xs := (Real.exp_pos _).le
  have hP (x y) : 0 ≤ P x y := (decay_pos ..).le
  have hweight (x : TorusSite (b * N)) (y : TorusSite N) (ys : Fin 3 → TorusSite N) :
      w y ys * (∏ i : Fin 4, decay s x (scaleSite b (Fin.cons (α := fun _ => TorusSite N) y ys i))) ≤ P x y * ∏ i, P x (ys i) := by
    let d (u : TorusSite N) := torusDist x (scaleSite b u)
    have hcoef : ρ / 2 / (b : ℝ) ≤ s / 6 := by
      have hh := div_le_div_of_nonneg_right hρc hb.le
      change ρ / (b : ℝ) ≤ c / 3 / (b : ℝ) at hh
      have he : c / 3 / (b : ℝ) = s / 3 := by dsimp only [s]; ring
      rw [he] at hh
      linarith only [hh, show ρ / 2 / (b : ℝ) = (ρ / b) / 2 by ring]
    have hterm (u : TorusSite N) : ρ / 4 * torusDist y u ≤ s / 6 * (d y + d u) := by
      have h := capacity_dist_triangle (scaleSite b y) x (scaleSite b u)
      rw [torusDist_comm (scaleSite b y) x] at h
      have hdiv : torusDist y u ≤ (d y + d u) / (b : ℝ) * 2 := by
        have hh := (distScaleLower (b := b) y u).trans h
        have hh' : torusDist y u ≤ (d y + d u) / ((b : ℝ) / 2) :=
          (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hh)
        convert hh' using 1
        field_simp
      have hd : 0 ≤ d y + d u := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        _ ≤ ρ / 4 * ((d y + d u) / (b : ℝ) * 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (ρ / 2 / (b : ℝ)) * (d y + d u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hd
    have hsum : ρ / 4 * (∑ i, torusDist y (ys i)) ≤
        s / 2 * (d y + ∑ i, d (ys i)) := by
      rw [mul_sum]
      refine (sum_le_sum (fun i _ => hterm (ys i))).trans ?_
      simp only [mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      have hnon := mul_nonneg hs (sum_nonneg (s := (univ : Finset (Fin 3))) (f := fun i : Fin 3 => d (ys i)) fun _ _ => Real.sqrt_nonneg _)
      nlinarith only [hnon]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, P, decay, w, ← Real.exp_sum, ← mul_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change ρ * (∑ i, torusDist y (ys i)) / 4 + (-s * d y + -s * ∑ i, d (ys i)) ≤
      -(c / 2 / (b : ℝ)) * d y + -(c / 2 / (b : ℝ)) * ∑ i, d (ys i)
    rw [show c / 2 / (b : ℝ) = s / 2 by dsimp only [s]; ring]
    linarith only [hsum]
  have hpt (x : TorusSite (b * N)) (xs : Fin 3 → TorusSite (b * N))
      (y : TorusSite N) (ys : Fin 3 → TorusSite N) :
      w y ys * |quarticDifference J (Fin.cons x xs) (Fin.cons y ys)| ≤
        Q * w x xs * (P x y * ∏ i, P x (ys i)) := by
    let S := ∑ i, torusDist x (xs i)
    have hS : 0 ≤ S := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hex : S * Real.exp (8 * s * S) ≤ (ρ / 8)⁻¹ * w x xs := calc
      _ ≤ ((ρ / 8)⁻¹ * Real.exp ((ρ / 8) * S)) * Real.exp (8 * s * S) :=
        mul_le_mul_of_nonneg_right (absorb (by positivity)) (Real.exp_pos _).le
      _ = (ρ / 8)⁻¹ * Real.exp ((ρ / 8) * S + 8 * s * S) := by rw [Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_right hρb hS
        change 8 * s * S ≤ ρ / 8 * S at h
        change ρ / 8 * S + 8 * s * S ≤ ρ * S / 4
        linarith only [h])) (by positivity)
    have hh := quarticKernel J hs hM hJ hgrad (Fin.cons x xs) (Fin.cons y ys) x
    dsimp only at hh
    rw [Fin.sum_univ_succ] at hh
    simp only [Fin.cons_zero, Fin.cons_succ, distSelf, zero_add] at hh
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex
      (show 0 ≤ 12 * M ^ 4 / (b : ℝ) by positivity))
      (prod_nonneg (s := (univ : Finset (Fin 4))) fun i _ =>
        (decay_pos s x (scaleSite b (Fin.cons (α := fun _ => TorusSite N) y ys i))).le)
    refine (mul_le_mul_of_nonneg_left (hh.trans hmul) (hw y ys)).trans ?_
    have h := mul_le_mul_of_nonneg_left (hweight x y ys) (mul_nonneg hQ (hw x xs))
    convert h using 1
    dsimp only [Q]
    ring
  rw [normRows, normRows]
  apply ciSup_le
  intro y
  have hrow (x : TorusSite (b * N)) :
      normRow ρ F x ≤ ⨆ z, normRow ρ F z := le_ciSup (Set.finite_range _).bddAbove x
  have hnorm : 0 ≤ ⨆ z, normRow ρ F z :=
    (sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) :
      0 ≤ normRow ρ F 0).trans (hrow 0)
  have hp (x : TorusSite (b * N)) : (∑ ys : Fin 3 → TorusSite N, ∏ i, P x (ys i)) ≤ U ^ 3 := by
    rw [← Fintype.prod_sum]
    simp only [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hP _ _) (hcoarse x) _
  calc
    normRow ρ (contract (fun _ => J) F) y ≤ ∑ ys : Fin 3 → TorusSite N,
        ∑ p : TorusSite (b * N) × (Fin 3 → TorusSite (b * N)),
          (Q * P p.1 y * (w p.1 p.2 * |F (Fin.cons p.1 p.2)|)) * ∏ i, P p.1 (ys i) := by
      apply sum_le_sum
      intro ys _
      change w y ys * |contract (fun _ => J) F (Fin.cons y ys)| ≤ _
      rw [contractSubtract J F hF hzero]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (hw y ys)).trans ?_
      rw [← (Fin.consEquiv (fun _ : Fin 4 => TorusSite (b * N))).sum_comp, mul_sum]
      apply sum_le_sum
      intro p _
      change w y ys * |F (Fin.cons p.1 p.2) * quarticDifference J (Fin.cons p.1 p.2) (Fin.cons y ys)| ≤ _
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (hpt p.1 p.2 y ys) (abs_nonneg (F (Fin.cons p.1 p.2)))
      convert h using 1 <;> ring
    _ ≤ (Q * U ^ 3) * ∑ x : TorusSite (b * N), P x y * normRow ρ F x := by
      rw [sum_comm, Fintype.sum_prod_type, mul_sum]
      apply sum_le_sum
      intro x _
      simp only [← mul_sum]
      change _ ≤ (Q * U ^ 3) * (P x y * ∑ xs, w x xs * |F (Fin.cons x xs)|)
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro xs _
      have h := mul_le_mul_of_nonneg_left (hp x)
        (mul_nonneg (mul_nonneg hQ (hP x y)) (mul_nonneg (hw x xs) (abs_nonneg (F (Fin.cons x xs)))))
      exact h.trans_eq (by ring)
    _ ≤ (Q * U ^ 3) * ((V * (b : ℝ)^4) * ⨆ x, normRow ρ F x) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ (pow_nonneg hU _))
      calc
        _ ≤ ∑ x : TorusSite (b * N), P x y * ⨆ z, normRow ρ F z :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hP x y)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hfine y) hnorm
    _ = _ := by
      dsimp only [Q, M]
      have hpow := fourthPower (C := C) hb.ne'
      linear_combination
        (12 / (b : ℝ) * (ρ / 8)⁻¹ * U ^ 3 * V * (⨆ x, normRow ρ F x)) * hpow

end Phi44.Proofs.JContract
