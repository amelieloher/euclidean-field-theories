module

public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Weights.Transfer
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A trilinear form that decays in the distances

Paper `paper/phi44eps.tex`, lines 9247–9253, the algebra of the bound for third cumulants. `K` is a symmetric array of coefficients (the third cumulants of the spins), and `G ≥ 0` a matrix with bounded weighted row sums (the covariances). If
the form `tri K` satisfies the inequality of Lemma 5.6, then for functions concentrated at three sites it decays in the distances of these sites, because each of the three can have the role of `f₃` (`cluster_signed`).
With a nonnegative kernel `k` of sum one as partition of unity, in the place of the cubes of the paper, this gives a pointwise bound for `tri K (k(z-·)) v v'` (`smooth_tri_le`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerKernel MovingWeights

section Algebra

variable {X : Type} [Fintype X]

/-- `∑ u(x) v(y) w(z) K(x,y,z)`. -/
@[expose] def tri (K : X → X → X → ℝ) (u v w : X → ℝ) : ℝ := ∑ x, ∑ y, ∑ z, u x * v y * w z * K x y z

/-- The properties of the third cumulants `K` and of the covariances `G` of a finite ferromagnet (Lemma 5.6). -/
structure IsThird (K : X → X → X → ℝ) (G : X → X → ℝ) : Prop where
  swap₁₂ : ∀ x y z, K x y z = K y x z
  swap₂₃ : ∀ x y z, K x y z = K x z y
  nonneg : ∀ x y, 0 ≤ G x y
  bound : ∀ f₁ f₂ f₃ : X → ℝ, (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → (∀ x, 0 ≤ f₃ x) →
    |tri K f₁ f₂ f₃| ≤ 2 * Real.exp ((∑ x, ∑ y, (f₁ x + f₂ x) * G x y * (f₁ y + f₂ y)) / 2) * ∑ x, ∑ y, f₃ x * G x y * (f₁ y + f₂ y)

variable {K : X → X → X → ℝ} {G : X → X → ℝ}

theorem IsThird.tri_swap₁₂ (h : IsThird K G) (u v w : X → ℝ) : tri K u v w = tri K v u w := by
  unfold tri
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [h.swap₁₂]; ring

theorem IsThird.tri_swap₂₃ (h : IsThird K G) (u v w : X → ℝ) : tri K u v w = tri K u w v := by
  unfold tri
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [h.swap₂₃]; ring

theorem tri_smul (K : X → X → X → ℝ) (a b c : ℝ) (u v w : X → ℝ) : tri K (fun x => a * u x) (fun x => b * v x) (fun x => c * w x) = a * b * c * tri K u v w := by
  simp only [tri, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

theorem tri_sub₂ (K : X → X → X → ℝ) (u v v' w : X → ℝ) : tri K u (fun x => v x - v' x) w = tri K u v w - tri K u v' w := by
  simp only [tri, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

theorem tri_sub₃ (K : X → X → X → ℝ) (u v w w' : X → ℝ) : tri K u v (fun x => w x - w' x) = tri K u v w - tri K u v w' := by
  simp only [tri, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

theorem tri_sum (K : X → X → X → ℝ) (u : X → ℝ) (v w : X → X → ℝ) : tri K u (fun x => ∑ a, v a x) (fun x => ∑ a, w a x) = ∑ a, ∑ a', tri K u (v a) (w a') := by
  have h1 (v : X → X → ℝ) (w : X → ℝ) : tri K u (fun x => ∑ a, v a x) w = ∑ a, tri K u (v a) w := by
    symm
    simp only [tri]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [mul_sum, sum_mul, sum_mul]
  have h2 (v : X → ℝ) : tri K u v (fun x => ∑ a, w a x) = ∑ a, tri K u v (w a) := by
    symm
    simp only [tri]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [mul_sum, sum_mul]
  rw [h1]
  exact sum_congr rfl fun a _ => h2 (v a)

end Algebra

/-- Of three numbers `p, q, s ≥ 1` with `p ≤ q s` and `q ≤ p s`: the minimum of the three bounds decays in `p` and in `q`. -/
private theorem min_le {T L p q s : ℝ} (hL : 0 ≤ L) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (h1 : p ≤ q * s) (h2 : q ≤ p * s) (t1 : T ≤ L * ((p ^ 60)⁻¹ + (q ^ 60)⁻¹))
    (t2 : T ≤ L * ((p ^ 60)⁻¹ + (s ^ 60)⁻¹)) (t3 : T ≤ L * ((q ^ 60)⁻¹ + (s ^ 60)⁻¹)) : T ≤ 2 * L * ((p ^ 15)⁻¹ * (q ^ 15)⁻¹) := by
  have key {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h1 : p ≤ q * s) (hqp : q ≤ p) (t1 : T ≤ L * ((p ^ 60)⁻¹ + (q ^ 60)⁻¹)) (t2 : T ≤ L * ((p ^ 60)⁻¹ + (s ^ 60)⁻¹)) :
      T ≤ 2 * L * ((p ^ 15)⁻¹ * (q ^ 15)⁻¹) := by
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hs0 : 0 < s := by linarith
    have h3 : (p ^ 30)⁻¹ ≤ (p ^ 15)⁻¹ * (q ^ 15)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      calc p ^ 15 * q ^ 15 ≤ p ^ 15 * p ^ 15 := by gcongr
        _ = p ^ 30 := by ring
    have h4 : (p ^ 60)⁻¹ ≤ (p ^ 30)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by norm_num))
    rcases le_total p (q ^ 2) with h | h
    · have h5 : (q ^ 60)⁻¹ ≤ (p ^ 30)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        calc p ^ 30 ≤ (q ^ 2) ^ 30 := by gcongr
          _ = q ^ 60 := by ring
      calc T ≤ L * ((p ^ 30)⁻¹ + (p ^ 30)⁻¹) := t1.trans (by gcongr)
        _ = 2 * L * (p ^ 30)⁻¹ := by ring
        _ ≤ _ := by gcongr
    · have h5 : (s ^ 60)⁻¹ ≤ (p ^ 30)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have h6 : p ≤ s ^ 2 := by
          have h7 : p * p ≤ p * s ^ 2 := by
            calc p * p ≤ (q * s) * (q * s) := mul_le_mul h1 h1 hp0.le (by positivity)
              _ = q ^ 2 * s ^ 2 := by ring
              _ ≤ p * s ^ 2 := by gcongr
          exact le_of_mul_le_mul_left h7 hp0
        calc p ^ 30 ≤ (s ^ 2) ^ 30 := by gcongr
          _ = s ^ 60 := by ring
      calc T ≤ L * ((p ^ 30)⁻¹ + (p ^ 30)⁻¹) := t2.trans (by gcongr)
        _ = 2 * L * (p ^ 30)⁻¹ := by ring
        _ ≤ _ := by gcongr
  rcases le_total q p with h | h
  · exact key hp hq h1 h t1 t2
  · have := key hq hp h2 h (t1.trans_eq (by rw [add_comm (p ^ 60)⁻¹])) t3
    rwa [mul_comm (q ^ 15)⁻¹] at this

section Torus

variable {N : ℕ} [NeZero N] {K : TorusSite N → TorusSite N → TorusSite N → ℝ} {G : TorusSite N → TorusSite N → ℝ} {r η Γ Λ : ℝ}

/-- Two functions concentrated at `a` and at `b`. -/
private theorem pair_le (hr : 1 ≤ r) (hG : ∀ x y, 0 ≤ G x y) (hΓ : ∀ x, ∑ y, wt r (x - y) ^ 60 * G x y ≤ Γ) (hη : 0 ≤ η) {e e' : TorusSite N → ℝ} {a b : TorusSite N}
    (he : ∀ x, e x ≤ η * (wt r (x - a) ^ 66)⁻¹) (he0' : ∀ x, 0 ≤ e' x) (he' : ∀ x, e' x ≤ η * (wt r (x - b) ^ 66)⁻¹) :
    ∑ x, ∑ y, e x * G x y * e' y ≤ 64 * η ^ 2 * Γ * r ^ 3 * (wt r (a - b) ^ 60)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hw (x : TorusSite N) : 1 ≤ wt r x := one_le_wt hr0 x
  have hw0 (x : TorusSite N) : 0 < wt r x := wt_pos hr0 x
  have hΓ0 : 0 ≤ Γ := (sum_nonneg fun y _ => mul_nonneg (pow_pos (hw0 _) _).le (hG a y)).trans (hΓ a)
  have h1 (x y : TorusSite N) : e x * e' y ≤ η ^ 2 * (wt r (a - b) ^ 60)⁻¹ * ((wt r (x - a) ^ 6)⁻¹ * wt r (x - y) ^ 60) := by
    have h2 : wt r (a - b) ≤ wt r (x - a) * wt r (x - y) * wt r (y - b) := by
      have h3 := wt_add_le hr0 (a - x) (x - y)
      have h4 := wt_add_le hr0 (a - y) (y - b)
      rw [sub_add_sub_cancel] at h3 h4
      rw [wt_sub_comm r x a]
      exact h4.trans (mul_le_mul_of_nonneg_right h3 (hw0 _).le)
    have h3 : wt r (a - b) ^ 60 ≤ wt r (x - a) ^ 60 * wt r (x - y) ^ 60 * wt r (y - b) ^ 66 := by
      calc _ ≤ (wt r (x - a) * wt r (x - y) * wt r (y - b)) ^ 60 := pow_le_pow_left₀ (hw0 _).le h2 60
        _ = wt r (x - a) ^ 60 * wt r (x - y) ^ 60 * wt r (y - b) ^ 60 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw _) (by norm_num)) (by have := hw0 (x - a); have := hw0 (x - y); positivity)
    have e66 : wt r (x - a) ^ 66 = wt r (x - a) ^ 60 * wt r (x - a) ^ 6 := by rw [← pow_add]
    have q1 : 0 < wt r (x - a) ^ 60 := pow_pos (hw0 _) _
    have q2 : 0 < wt r (x - a) ^ 6 := pow_pos (hw0 _) _
    have q3 : 0 < wt r (x - y) ^ 60 := pow_pos (hw0 _) _
    have q4 : 0 < wt r (y - b) ^ 66 := pow_pos (hw0 _) _
    have q5 : 0 < wt r (a - b) ^ 60 := pow_pos (hw0 _) _
    have he1 := he x
    have he2 := he' y
    rw [e66] at he1
    generalize wt r (x - a) ^ 60 = P1 at *
    generalize wt r (x - a) ^ 6 = P2 at *
    generalize wt r (x - y) ^ 60 = P3 at *
    generalize wt r (y - b) ^ 66 = P4 at *
    generalize wt r (a - b) ^ 60 = P5 at *
    calc _ ≤ η * (P1 * P2)⁻¹ * (η * P4⁻¹) := mul_le_mul he1 he2 (he0' y) (by positivity)
      _ = η ^ 2 * P5⁻¹ * ((P1 * P2)⁻¹ * P4⁻¹ * P5) := by field_simp
      _ ≤ η ^ 2 * P5⁻¹ * ((P1 * P2)⁻¹ * P4⁻¹ * (P1 * P3 * P4)) := by gcongr
      _ = _ := by field_simp
  have hc : 0 ≤ η ^ 2 * (wt r (a - b) ^ 60)⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_pos (hw0 _) _).le)
  calc _ ≤ ∑ x, ∑ y, η ^ 2 * (wt r (a - b) ^ 60)⁻¹ * ((wt r (x - a) ^ 6)⁻¹ * (wt r (x - y) ^ 60 * G x y)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        calc _ = e x * e' y * G x y := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (h1 x y) (hG x y)
          _ = _ := by ring
    _ = η ^ 2 * (wt r (a - b) ^ 60)⁻¹ * ∑ x, (wt r (x - a) ^ 6)⁻¹ * ∑ y, wt r (x - y) ^ 60 * G x y := by simp only [mul_sum]
    _ ≤ η ^ 2 * (wt r (a - b) ^ 60)⁻¹ * ∑ x, (wt r (x - a) ^ 6)⁻¹ * Γ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hΓ x) (inv_nonneg.2 (pow_pos (hw0 _) _).le)) hc
    _ ≤ η ^ 2 * (wt r (a - b) ^ 60)⁻¹ * (64 * r ^ 3 * Γ) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hΓ0) hc
        exact ((Equiv.subRight a).sum_comp fun x => (wt r x ^ 6)⁻¹).trans_le (sum_inv_wt_le hr)
    _ = _ := by ring

/-- One of the three choices of `f₃`. -/
private theorem choice_le (hr : 1 ≤ r) (hK : IsThird K G) (hΓ : ∀ x, ∑ y, wt r (x - y) ^ 60 * G x y ≤ Γ) (hη : 0 ≤ η) (hΛ : 64 * η ^ 2 * Γ * r ^ 3 ≤ Λ) {f₁ f₂ f₃ : TorusSite N → ℝ}
    {a₁ a₂ a₃ : TorusSite N} (h1 : ∀ x, 0 ≤ f₁ x) (h1' : ∀ x, f₁ x ≤ η * (wt r (x - a₁) ^ 66)⁻¹) (h2 : ∀ x, 0 ≤ f₂ x) (h2' : ∀ x, f₂ x ≤ η * (wt r (x - a₂) ^ 66)⁻¹)
    (h3 : ∀ x, 0 ≤ f₃ x) (h3' : ∀ x, f₃ x ≤ η * (wt r (x - a₃) ^ 66)⁻¹) :
    |tri K f₁ f₂ f₃| ≤ 2 * Real.exp (2 * Λ) * Λ * ((wt r (a₁ - a₃) ^ 60)⁻¹ + (wt r (a₂ - a₃) ^ 60)⁻¹) := by
  have hr0 : 0 < r := by linarith
  have hp {e e' : TorusSite N → ℝ} {a b : TorusSite N} (he : ∀ x, e x ≤ η * (wt r (x - a) ^ 66)⁻¹) (he0' : ∀ x, 0 ≤ e' x) (he' : ∀ x, e' x ≤ η * (wt r (x - b) ^ 66)⁻¹) :
      ∑ x, ∑ y, e x * G x y * e' y ≤ Λ * (wt r (a - b) ^ 60)⁻¹ :=
    (pair_le hr hK.nonneg hΓ hη he he0' he').trans (mul_le_mul_of_nonneg_right hΛ (inv_nonneg.2 (pow_pos (wt_pos hr0 _) _).le))
  have hi (z : TorusSite N) : (wt r z ^ 60)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_wt hr0 z))
  have hΓ0 : 0 ≤ Γ := (sum_nonneg fun y _ => mul_nonneg (pow_pos (wt_pos hr0 _) _).le (hK.nonneg a₁ y)).trans (hΓ a₁)
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have hp1 {e e' : TorusSite N → ℝ} {a b : TorusSite N} (he : ∀ x, e x ≤ η * (wt r (x - a) ^ 66)⁻¹) (he0' : ∀ x, 0 ≤ e' x) (he' : ∀ x, e' x ≤ η * (wt r (x - b) ^ 66)⁻¹) :
      ∑ x, ∑ y, e x * G x y * e' y ≤ Λ := (hp he he0' he').trans (mul_le_of_le_one_right hΛ0 (hi _))
  have e1 : ∑ x, ∑ y, (f₁ x + f₂ x) * G x y * (f₁ y + f₂ y) = ∑ x, ∑ y, f₁ x * G x y * f₁ y + ∑ x, ∑ y, f₁ x * G x y * f₂ y + ∑ x, ∑ y, f₂ x * G x y * f₁ y + ∑ x, ∑ y, f₂ x * G x y * f₂ y := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, ∑ y, f₃ x * G x y * (f₁ y + f₂ y) = ∑ x, ∑ y, f₃ x * G x y * f₁ y + ∑ x, ∑ y, f₃ x * G x y * f₂ y := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have b1 : (∑ x, ∑ y, (f₁ x + f₂ x) * G x y * (f₁ y + f₂ y)) / 2 ≤ 2 * Λ := by
    rw [e1]
    linarith [hp1 h1' h1 h1', hp1 h1' h2 h2', hp1 h2' h1 h1', hp1 h2' h2 h2']
  have b2 : ∑ x, ∑ y, f₃ x * G x y * (f₁ y + f₂ y) ≤ Λ * ((wt r (a₁ - a₃) ^ 60)⁻¹ + (wt r (a₂ - a₃) ^ 60)⁻¹) := by
    rw [e2, mul_add, wt_sub_comm r a₁, wt_sub_comm r a₂]
    exact add_le_add (hp h3' h1 h1') (hp h3' h2 h2')
  calc _ ≤ _ := hK.bound f₁ f₂ f₃ h1 h2 h3
    _ ≤ 2 * Real.exp (2 * Λ) * (Λ * ((wt r (a₁ - a₃) ^ 60)⁻¹ + (wt r (a₂ - a₃) ^ 60)⁻¹)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 b1) zero_le_two) b2
          (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (h3 x) (hK.nonneg x y)) (add_nonneg (h1 y) (h2 y))) (by positivity)
    _ = _ := by ring

/-- Three nonnegative functions. -/
private theorem cluster_pos (hr : 1 ≤ r) (hK : IsThird K G) (hΓ : ∀ x, ∑ y, wt r (x - y) ^ 60 * G x y ≤ Γ) (hη : 0 ≤ η) (hΛ : 64 * η ^ 2 * Γ * r ^ 3 ≤ Λ) {f₁ f₂ f₃ : TorusSite N → ℝ}
    {a₁ a₂ a₃ : TorusSite N} (h1 : ∀ x, 0 ≤ f₁ x) (h1' : ∀ x, f₁ x ≤ η * (wt r (x - a₁) ^ 66)⁻¹) (h2 : ∀ x, 0 ≤ f₂ x) (h2' : ∀ x, f₂ x ≤ η * (wt r (x - a₂) ^ 66)⁻¹)
    (h3 : ∀ x, 0 ≤ f₃ x) (h3' : ∀ x, f₃ x ≤ η * (wt r (x - a₃) ^ 66)⁻¹) :
    |tri K f₁ f₂ f₃| ≤ 4 * Real.exp (2 * Λ) * Λ * ((wt r (a₁ - a₂) ^ 15)⁻¹ * (wt r (a₁ - a₃) ^ 15)⁻¹) := by
  have hr0 : 0 < r := by linarith
  have hΓ0 : 0 ≤ Γ := (sum_nonneg fun y _ => mul_nonneg (pow_pos (wt_pos hr0 _) _).le (hK.nonneg a₁ y)).trans (hΓ a₁)
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have c1 := choice_le hr hK hΓ hη hΛ h2 h2' h3 h3' h1 h1'
  have c2 := choice_le hr hK hΓ hη hΛ h1 h1' h3 h3' h2 h2'
  have c3 := choice_le hr hK hΓ hη hΛ h1 h1' h2 h2' h3 h3'
  rw [hK.tri_swap₂₃, hK.tri_swap₁₂, wt_sub_comm r a₂ a₁, wt_sub_comm r a₃ a₁] at c1
  rw [hK.tri_swap₂₃, wt_sub_comm r a₃ a₂] at c2
  have w1 : wt r (a₁ - a₂) ≤ wt r (a₁ - a₃) * wt r (a₂ - a₃) := by
    have h := wt_add_le hr0 (a₁ - a₃) (a₃ - a₂)
    rwa [sub_add_sub_cancel, wt_sub_comm r a₃ a₂] at h
  have w2 : wt r (a₁ - a₃) ≤ wt r (a₁ - a₂) * wt r (a₂ - a₃) := by
    have h := wt_add_le hr0 (a₁ - a₂) (a₂ - a₃)
    rwa [sub_add_sub_cancel] at h
  have h := min_le (by positivity) (one_le_wt hr0 _) (one_le_wt hr0 _) (one_le_wt hr0 _) w1 w2 c1 c2 c3
  exact h.trans_eq (by ring)

/-- **The form decays in the distances** (line 9252): `f₁ ≥ 0`, and the signs of the other two functions are arbitrary. -/
theorem cluster_signed (hr : 1 ≤ r) (hK : IsThird K G) (hΓ : ∀ x, ∑ y, wt r (x - y) ^ 60 * G x y ≤ Γ) (hη : 0 ≤ η) (hΛ : 64 * η ^ 2 * Γ * r ^ 3 ≤ Λ) {f₁ f₂ f₃ : TorusSite N → ℝ}
    {a₁ a₂ a₃ : TorusSite N} (h1 : ∀ x, 0 ≤ f₁ x) (h1' : ∀ x, f₁ x ≤ η * (wt r (x - a₁) ^ 66)⁻¹) (h2 : ∀ x, |f₂ x| ≤ η * (wt r (x - a₂) ^ 66)⁻¹) (h3 : ∀ x, |f₃ x| ≤ η * (wt r (x - a₃) ^ 66)⁻¹) :
    |tri K f₁ f₂ f₃| ≤ 16 * Real.exp (2 * Λ) * Λ * ((wt r (a₁ - a₂) ^ 15)⁻¹ * (wt r (a₁ - a₃) ^ 15)⁻¹) := by
  have p0 (f : TorusSite N → ℝ) (x : TorusSite N) : 0 ≤ (f x)⁺ := posPart_nonneg _
  have n0 (f : TorusSite N → ℝ) (x : TorusSite N) : 0 ≤ (f x)⁻ := negPart_nonneg _
  have p1 {f : TorusSite N → ℝ} {b : TorusSite N → ℝ} (h : ∀ x, |f x| ≤ b x) (x : TorusSite N) : (f x)⁺ ≤ b x := by
    refine le_trans ?_ (h x)
    rw [← posPart_add_negPart (f x)]
    exact le_add_of_nonneg_right (negPart_nonneg _)
  have n1 {f : TorusSite N → ℝ} {b : TorusSite N → ℝ} (h : ∀ x, |f x| ≤ b x) (x : TorusSite N) : (f x)⁻ ≤ b x := by
    refine le_trans ?_ (h x)
    rw [← posPart_add_negPart (f x)]
    exact le_add_of_nonneg_left (posPart_nonneg _)
  have e : tri K f₁ f₂ f₃ = tri K f₁ (fun x => (f₂ x)⁺ - (f₂ x)⁻) (fun x => (f₃ x)⁺ - (f₃ x)⁻) := by simp only [posPart_sub_negPart]
  rw [e, tri_sub₂, tri_sub₃, tri_sub₃]
  have b1 := cluster_pos hr hK hΓ hη hΛ h1 h1' (p0 f₂) (p1 h2) (p0 f₃) (p1 h3)
  have b2 := cluster_pos hr hK hΓ hη hΛ h1 h1' (p0 f₂) (p1 h2) (n0 f₃) (n1 h3)
  have b3 := cluster_pos hr hK hΓ hη hΛ h1 h1' (n0 f₂) (n1 h2) (p0 f₃) (p1 h3)
  have b4 := cluster_pos hr hK hΓ hη hΛ h1 h1' (n0 f₂) (n1 h2) (n0 f₃) (n1 h3)
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- **The smoothed form at one site** (line 9253). `k` is a nonnegative kernel of sum one, and `P`, `P'` are positive functions that change slowly at the length `r`. -/
theorem smooth_tri_le {D : ℝ} (hr : 1 ≤ r) (hK : IsThird K G) (hΓ : ∀ x, ∑ y, wt r (x - y) ^ 60 * G x y ≤ Γ) (hη : 0 < η) (hΛ : 64 * η ^ 2 * Γ * r ^ 3 ≤ Λ) (hD : 0 < D)
    {k : TorusSite N → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∑ x, k x = 1) (hkD : ∀ x, k x ≤ D * (wt r x ^ 71)⁻¹) {P P' v v' : TorusSite N → ℝ}
    (hP : ∀ x, 0 < P x) (hPw : ∀ x a, P x ≤ P a * wt r (x - a) ^ 5) (hP' : ∀ x, 0 < P' x) (hPw' : ∀ x a, P' x ≤ P' a * wt r (x - a) ^ 5) (hv : ∀ x, |v x| ≤ P x) (hv' : ∀ x, |v' x| ≤ P' x)
    (z : TorusSite N) : |tri K (fun x => k (z - x)) v v'| ≤ 16 * Real.exp (2 * Λ) * Λ * (D / η) ^ 3 * (64 * r ^ 3) ^ 2 * (P z * P' z) := by
  have hr0 : 0 < r := by linarith
  have hw (x : TorusSite N) : 1 ≤ wt r x := one_le_wt hr0 x
  have hw0 (x : TorusSite N) : 0 < wt r x := wt_pos hr0 x
  have hΓ0 : 0 ≤ Γ := (sum_nonneg fun y _ => mul_nonneg (pow_pos (hw0 _) _).le (hK.nonneg z y)).trans (hΓ z)
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  set L := 16 * Real.exp (2 * Λ) * Λ with hL
  have hL0 : 0 ≤ L := by positivity
  set l := D / η with hl
  have hl0 : 0 < l := div_pos hD hη
  have hlη : l * η = D := div_mul_cancel₀ _ hη.ne'
  have h71 (x : TorusSite N) : (wt r x ^ 71)⁻¹ = (wt r x ^ 5)⁻¹ * (wt r x ^ 66)⁻¹ := by rw [← mul_inv, ← pow_add]
  have h1 (x : TorusSite N) : l⁻¹ * k (z - x) ≤ η * (wt r (x - z) ^ 66)⁻¹ := by
    have h2 := hkD (z - x)
    rw [wt_sub_comm, h71, ← hlη] at h2
    have h3 : (wt r (x - z) ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hw _))
    have h4 : 0 ≤ (wt r (x - z) ^ 66)⁻¹ := inv_nonneg.2 (pow_pos (hw0 _) _).le
    rw [inv_mul_le_iff₀ hl0]
    calc _ ≤ _ := h2
      _ ≤ l * η * (1 * (wt r (x - z) ^ 66)⁻¹) := by gcongr
      _ = _ := by ring
  have h2 {P v : TorusSite N → ℝ} (hP : ∀ x, 0 < P x) (hPw : ∀ x a, P x ≤ P a * wt r (x - a) ^ 5) (hv : ∀ x, |v x| ≤ P x) (a x : TorusSite N) :
      |(l * P a)⁻¹ * (v x * k (x - a))| ≤ η * (wt r (x - a) ^ 66)⁻¹ := by
    have hq : 0 < l * P a := mul_pos hl0 (hP a)
    have h3 := hkD (x - a)
    rw [h71, ← hlη] at h3
    have h5 : 0 < wt r (x - a) ^ 5 := pow_pos (hw0 _) _
    rw [abs_mul, abs_of_pos (inv_pos.2 hq), inv_mul_le_iff₀ hq, abs_mul, abs_of_nonneg (hk0 _)]
    calc _ ≤ P a * wt r (x - a) ^ 5 * (l * η * ((wt r (x - a) ^ 5)⁻¹ * (wt r (x - a) ^ 66)⁻¹)) :=
          mul_le_mul ((hv x).trans (hPw x a)) h3 (hk0 _) (mul_pos (hP a) h5).le
      _ = P a * (l * η * (wt r (x - a) ^ 66)⁻¹) * (wt r (x - a) ^ 5 * (wt r (x - a) ^ 5)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h5.ne']; ring
  have hpart (v : TorusSite N → ℝ) : v = fun x => ∑ a, v x * k (x - a) := by
    funext x
    have h3 : ∑ a, k (x - a) = 1 := ((Equiv.subLeft x).sum_comp k).trans hk1
    rw [← mul_sum, h3, mul_one]
  have e : tri K (fun x => k (z - x)) v v' = ∑ a, ∑ a', l ^ 3 * (P a * P' a') *
      tri K (fun x => l⁻¹ * k (z - x)) (fun x => (l * P a)⁻¹ * (v x * k (x - a))) (fun x => (l * P' a')⁻¹ * (v' x * k (x - a'))) := by
    conv_lhs => rw [hpart v, hpart v']
    rw [tri_sum K _ (fun a x => v x * k (x - a)) (fun a x => v' x * k (x - a))]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    rw [tri_smul]
    have := (hP a).ne'
    have := (hP' a').ne'
    have := hl0.ne'
    field_simp
  have hsum {P : TorusSite N → ℝ} (hP : ∀ x, 0 < P x) (hPw : ∀ x a, P x ≤ P a * wt r (x - a) ^ 5) : ∑ a, P a * (wt r (z - a) ^ 15)⁻¹ ≤ P z * (64 * r ^ 3) := by
    calc _ ≤ ∑ a, P z * (wt r (z - a) ^ 6)⁻¹ := by
          refine sum_le_sum fun a _ => ?_
          have h3 := hPw a z
          rw [wt_sub_comm] at h3
          have h5 : 0 < wt r (z - a) ^ 5 := pow_pos (hw0 _) _
          have h6 : (wt r (z - a) ^ 15)⁻¹ ≤ (wt r (z - a) ^ 5)⁻¹ * (wt r (z - a) ^ 6)⁻¹ := by
            rw [← mul_inv, ← pow_add]
            exact inv_anti₀ (pow_pos (hw0 _) _) (pow_le_pow_right₀ (hw _) (by norm_num))
          calc _ ≤ P z * wt r (z - a) ^ 5 * ((wt r (z - a) ^ 5)⁻¹ * (wt r (z - a) ^ 6)⁻¹) :=
                mul_le_mul h3 h6 (inv_nonneg.2 (pow_pos (hw0 _) _).le) (mul_pos (hP z) h5).le
            _ = P z * (wt r (z - a) ^ 6)⁻¹ * (wt r (z - a) ^ 5 * (wt r (z - a) ^ 5)⁻¹) := by ring
            _ = _ := by rw [mul_inv_cancel₀ h5.ne', mul_one]
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (((Equiv.subLeft z).sum_comp fun x => (wt r x ^ 6)⁻¹).trans_le (sum_inv_wt_le hr)) (hP z).le
  have hq (a : TorusSite N) : 0 ≤ (wt r (z - a) ^ 15)⁻¹ := inv_nonneg.2 (pow_pos (hw0 _) _).le
  rw [e]
  calc _ ≤ ∑ a, ∑ a', l ^ 3 * (P a * P' a') * (L * ((wt r (z - a) ^ 15)⁻¹ * (wt r (z - a') ^ 15)⁻¹)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ => ?_))
        have hq : 0 ≤ l ^ 3 * (P a * P' a') := mul_nonneg (pow_pos hl0 3).le (mul_pos (hP a) (hP' a')).le
        rw [abs_mul, abs_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (cluster_signed hr hK hΓ hη.le hΛ (fun x => mul_nonneg (inv_pos.2 hl0).le (hk0 _)) h1 (h2 hP hPw hv a) (h2 hP' hPw' hv' a')) hq
    _ = L * l ^ 3 * ((∑ a, P a * (wt r (z - a) ^ 15)⁻¹) * ∑ a', P' a' * (wt r (z - a') ^ 15)⁻¹) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a' _ => by ring
    _ ≤ L * l ^ 3 * ((P z * (64 * r ^ 3)) * (P' z * (64 * r ^ 3))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hsum hP hPw) (hsum hP' hPw') ?_ ?_) (by positivity)
        · exact sum_nonneg fun a' _ => mul_nonneg (hP' a').le (hq a')
        · exact mul_nonneg (hP z).le (by positivity)
    _ = _ := by ring

end Torus

end Phi44Eps.Proofs.CoarseDeriv
