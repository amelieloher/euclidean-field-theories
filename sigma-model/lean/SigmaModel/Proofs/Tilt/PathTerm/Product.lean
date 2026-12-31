module

public import SigmaModel.Proofs.Tilt.PathTerm.Numbers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The product of the bounds of one family of translates (for `TiltPathTerm`, P2:L5726–5733)

The constants of the steps times the bounds of the four factors of Hölder's inequality: the main
term has the form of `TiltPathTerm`, and the three small errors are absorbed.
-/

public section

open scoped Finset

namespace SigmaModel.TiltPathTerm

variable {α : Type*}

/-- `S` is the set of steps, `N l` the number of labels, `b l` the strength, `q l` the weight of
an ordinary step, `x` the ratio of the strengths, `C₀ E₀` the endpoint bound. The errors are
`t^(1/p)` at the endpoint and `t^(1/e)` for the gains and the failures. -/
theorem product_bound (S : Finset α) (N : α → ℕ) (b q : α → ℝ) (m T P : ℕ)
    (C Cs Kg K p s e x θ xm C₀ E₀ c t U U₁ δ Bm : ℝ)
    (hC : 1 ≤ C) (hCs : 0 ≤ Cs) (hKg : 1 ≤ Kg) (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 < s)
    (hps : p ≤ s) (he : 0 < e) (he1 : e ≤ 1) (hθ : 0 < θ) (hx : θ ≤ x) (hxm : x ≤ xm)
    (hxm1 : 1 ≤ xm) (hC₀ : 0 ≤ C₀) (hE₀ : 0 ≤ E₀) (hE₁ : E₀ ≤ 1) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hK1 : 1 ≤ K) (hKstep : C * max Cs 1 * 2 * Kg ≤ K) (hKpre : Kg * θ^(5/4*p - 2) * C₀^p ≤ K)
    (hb : ∀ l ∈ S, 1 ≤ b l ∧ b l ≤ Bm) (hq : ∀ l ∈ S, N l = 0 → 0 ≤ q l ∧ q l ≤ 1)
    (hN : ∀ l ∈ S, N l ≤ m) (hT : #S ≤ T)
    (hU1 : 1 ≤ U) (hUX : C₀^p ≤ U) (hUY : Kg^(1+T) * xm^2 ≤ U)
    (hU₁ : (max 1 (K * Bm^(2*P)))^(m*T) ≤ U₁) (hδ : U₁ * (7 * U^2 * t) ≤ δ) :
    ((∏ l ∈ S.filter (fun l => N l = 0), q l) *
        ∏ l ∈ S.filter (fun l => ¬N l = 0), C^N l * b l^P)^p *
      (((C₀*E₀ + t^(1/p))^s *
            ∏ l ∈ S.filter (fun l => ¬N l = 0), Cs * (1+Real.log (b l))^P * N l)^(p/s) *
        (Kg^(1 + #(S.filter fun l => ¬N l = 0)) * x^(5/4*(p/e)) + t^(1/e))^(e/2) *
        (Kg^(1 + #(S.filter fun l => ¬N l = 0)) * x^(5/4*(p/e)))^(e/2) *
        (Real.exp (-c * ∑ l ∈ S.filter (fun l => ¬N l = 0), b l * N l) + t^(1/e))^e) ≤
      (∏ l ∈ S, if N l = 0 then (q l)^p else
          (K * b l^(2*P))^N l * Real.exp (-(c*e) * b l * N l)) *
        (K * x^2 * E₀^p) + δ := by
  set I := S.filter (fun l => N l = 0) with hI
  set J := S.filter (fun l => ¬N l = 0) with hJ
  have hIm : ∀ l ∈ I, l ∈ S ∧ N l = 0 := fun l hl => Finset.mem_filter.mp hl
  have hJm : ∀ l ∈ J, l ∈ S ∧ N l ≠ 0 := fun l hl => Finset.mem_filter.mp hl
  have hC0 : 0 < C := by linarith
  have hKg0 : 0 < Kg := by linarith
  have hx0 : 0 < x := hθ.trans_le hx
  have hb0 : ∀ l ∈ J, 0 < b l := fun l hl => by linarith [(hb l (hJm l hl).1).1]
  have hlog : ∀ l ∈ J, 0 ≤ Cs * (1+Real.log (b l))^P * N l := fun l hl => by
    have := Real.log_nonneg (hb l (hJm l hl).1).1
    positivity
  have hcb : ∀ l ∈ J, 0 ≤ C^N l * b l^P := fun l hl => by
    have := hb0 l hl
    positivity
  set Mr := ∏ l ∈ J, Cs * (1+Real.log (b l))^P * N l with hMr
  set B := Kg^(1 + #J) * x^(5/4*(p/e)) with hB
  set Z := Real.exp (-c * ∑ l ∈ J, b l * N l) with hZ
  set kq := ∏ l ∈ I, q l with hkq
  set kb := ∏ l ∈ J, C^N l * b l^P with hkb
  have hMr0 : 0 ≤ Mr := Finset.prod_nonneg hlog
  have hB0 : 0 ≤ B := by positivity
  have hZ0 : 0 < Z := Real.exp_pos _
  have hkq0 : 0 ≤ kq := Finset.prod_nonneg fun l hl => (hq l (hIm l hl).1 (hIm l hl).2).1
  have hkq1 : kq ≤ 1 := Finset.prod_le_one₀
    (fun l hl => (hq l (hIm l hl).1 (hIm l hl).2).1)
    (fun l hl => (hq l (hIm l hl).1 (hIm l hl).2).2)
  have hkb0 : 0 ≤ kb := Finset.prod_nonneg hcb
  have htp : (t^(1/p))^p = t := by rw [one_div, Real.rpow_inv_rpow ht hp.ne']
  have hte : (t^(1/e))^e = t := by rw [one_div, Real.rpow_inv_rpow ht he.ne']
  have htp0 : 0 ≤ t^(1/p) := Real.rpow_nonneg ht _
  have hte0 : 0 ≤ t^(1/e) := Real.rpow_nonneg ht _
  -- the four factors
  have f0 : ((C₀*E₀ + t^(1/p))^s * Mr)^(p/s) ≤ ((C₀*E₀)^p + t) * Mr^(p/s) := by
    have h0 : 0 ≤ C₀*E₀ + t^(1/p) := add_nonneg (mul_nonneg hC₀ hE₀) htp0
    rw [Real.mul_rpow (Real.rpow_nonneg h0 _) hMr0, ← Real.rpow_mul h0,
      mul_div_cancel₀ p hs.ne']
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hMr0 _)
    exact (Real.rpow_add_le_add_rpow (mul_nonneg hC₀ hE₀) htp0 hp.le hp1).trans_eq
      (by rw [htp])
  have f1 : (B + t^(1/e))^(e/2) * B^(e/2) ≤ B^e + t := by
    have h0 : 0 ≤ B + t^(1/e) := add_nonneg hB0 hte0
    calc (B + t^(1/e))^(e/2) * B^(e/2)
        ≤ (B + t^(1/e))^(e/2) * (B + t^(1/e))^(e/2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hB0 (le_add_of_nonneg_right hte0) (by positivity))
            (Real.rpow_nonneg h0 _)
      _ = (B + t^(1/e))^e := by
          rw [← Real.rpow_add' h0 (by rw [add_halves]; exact he.ne'), add_halves]
      _ ≤ B^e + t := (Real.rpow_add_le_add_rpow hB0 hte0 he.le he1).trans_eq (by rw [hte])
  have f2 : (Z + t^(1/e))^e ≤ Z^e + t :=
    (Real.rpow_add_le_add_rpow hZ0.le hte0 he.le he1).trans_eq (by rw [hte])
  -- the step factors
  have hstep : ∀ l ∈ J, (C^N l * b l^P)^p * (Cs * (1+Real.log (b l))^P * N l)^(p/s) * Kg^e ≤
      (K * b l^(2*P))^N l := fun l hl =>
    step_factor hC (hb l (hJm l hl).1).1 hKg hp.le hp1 hs hps he1
      (Nat.one_le_iff_ne_zero.mpr (hJm l hl).2) hKstep hCs
  set W := kb^p * Mr^(p/s) with hW
  have hWprod : W = ∏ l ∈ J, (C^N l * b l^P)^p * (Cs * (1+Real.log (b l))^P * N l)^(p/s) := by
    rw [Finset.prod_mul_distrib, Real.finsetProd_rpow J _ hcb, Real.finsetProd_rpow J _ hlog]
  have hW0 : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hkb0 _) (Real.rpow_nonneg hMr0 _)
  have hWU : W ≤ U₁ := by
    set w := max 1 (K * Bm^(2*P)) with hw
    have hw1 : 1 ≤ w := le_max_left _ _
    have hterm : ∀ l ∈ J,
        (C^N l * b l^P)^p * (Cs * (1+Real.log (b l))^P * N l)^(p/s) ≤ w^m := by
      intro l hl
      have hbl := hb l (hJm l hl).1
      have h0 : 0 ≤ (C^N l * b l^P)^p * (Cs * (1+Real.log (b l))^P * N l)^(p/s) :=
        mul_nonneg (Real.rpow_nonneg (hcb l hl) _) (Real.rpow_nonneg (hlog l hl) _)
      refine (le_mul_of_one_le_right h0 (Real.one_le_rpow hKg he.le)).trans
        ((hstep l hl).trans ?_)
      have hbl0 := hb0 l hl
      have h1 : K * b l^(2*P) ≤ w :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbl0.le hbl.2 _) (by linarith)).trans
          (le_max_right _ _)
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans
        (pow_le_pow_right₀ hw1 (hN l (hJm l hl).1))
    rw [hWprod]
    refine (Finset.prod_le_prod₀ (fun l hl => mul_nonneg (Real.rpow_nonneg (hcb l hl) _)
      (Real.rpow_nonneg (hlog l hl) _)) hterm).trans ?_
    rw [Finset.prod_const, ← pow_mul]
    exact (pow_le_pow_right₀ hw1
      (Nat.mul_le_mul_left m ((Finset.card_filter_le _ _).trans hT))).trans hU₁
  -- the errors
  have hBe : B^e = (Kg^e)^(1 + #J) * x^(5/4*p) := by
    have e1 : 5/4*(p/e)*e = 5/4*p := by field_simp
    rw [hB, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le, e1,
      Real.rpow_pow_comm hKg0.le]
  have hZe : Z^e = ∏ l ∈ J, Real.exp (-(c*e) * b l * N l) := by
    rw [hZ, ← Real.exp_mul, ← Real.exp_sum, Finset.mul_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have hX0 : 0 ≤ (C₀*E₀)^p := Real.rpow_nonneg (mul_nonneg hC₀ hE₀) _
  have hXU : (C₀*E₀)^p ≤ U :=
    (Real.rpow_le_rpow (mul_nonneg hC₀ hE₀) (mul_le_of_le_one_right hC₀ hE₁) hp.le).trans hUX
  have hYU : B^e ≤ U := by
    have h1 : (Kg^e)^(1 + #J) ≤ Kg^(1+T) :=
      (pow_le_pow_left₀ (Real.rpow_nonneg hKg0.le _)
        (Real.rpow_le_self_of_one_le hKg he1) _).trans
        (pow_le_pow_right₀ hKg
          (Nat.add_le_add_left ((Finset.card_filter_le _ _).trans hT) 1))
    have h2 : x^(5/4*p) ≤ xm^2 := by
      rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow hx0.le hxm (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hxm1 (by linarith))
    rw [hBe]
    exact (mul_le_mul h1 h2 (Real.rpow_nonneg hx0.le _) (by positivity)).trans hUY
  have hZ1 : Z^e ≤ 1 := by
    refine Real.rpow_le_one hZ0.le (Real.exp_le_one_iff.mpr ?_) he.le
    have : 0 ≤ ∑ l ∈ J, b l * N l :=
      Finset.sum_nonneg fun l hl => mul_nonneg (hb0 l hl).le (Nat.cast_nonneg _)
    nlinarith
  have herr := error_bound hX0 hXU (Real.rpow_nonneg hB0 e) hYU (Real.rpow_nonneg hZ0.le e)
    hZ1 ht le_rfl ht le_rfl ht le_rfl ht1 hU1
  -- the main term
  have hmain : kq^p * W * ((C₀*E₀)^p * B^e * Z^e) ≤
      (∏ l ∈ S, if N l = 0 then (q l)^p else
          (K * b l^(2*P))^N l * Real.exp (-(c*e) * b l * N l)) * (K * x^2 * E₀^p) := by
    have hsplit : (∏ l ∈ S, if N l = 0 then (q l)^p else
        (K * b l^(2*P))^N l * Real.exp (-(c*e) * b l * N l)) =
        (∏ l ∈ I, (q l)^p) *
          ∏ l ∈ J, (K * b l^(2*P))^N l * Real.exp (-(c*e) * b l * N l) := Finset.prod_ite _ _
    have hkqp : kq^p = ∏ l ∈ I, (q l)^p :=
      (Real.finsetProd_rpow I _ (fun l hl => (hq l (hIm l hl).1 (hIm l hl).2).1) p).symm
    have hre : kq^p * W * ((C₀*E₀)^p * B^e * Z^e) =
        kq^p * (∏ l ∈ J, (C^N l * b l^P)^p * (Cs * (1+Real.log (b l))^P * N l)^(p/s) * Kg^e *
            Real.exp (-(c*e) * b l * N l)) * (Kg^e * x^(5/4*p) * C₀^p * E₀^p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, ← hWprod, ← hZe,
        hBe, Real.mul_rpow hC₀ hE₀, pow_add, pow_one]
      ring
    have hfirst : ∏ l ∈ J, (C^N l * b l^P)^p * (Cs * (1+Real.log (b l))^P * N l)^(p/s) * Kg^e *
          Real.exp (-(c*e) * b l * N l) ≤
        ∏ l ∈ J, (K * b l^(2*P))^N l * Real.exp (-(c*e) * b l * N l) := by
      refine Finset.prod_le_prod₀ (fun l hl => ?_) fun l hl =>
        mul_le_mul_of_nonneg_right (hstep l hl) (Real.exp_pos _).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hcb l hl) _)
        (Real.rpow_nonneg (hlog l hl) _)) (Real.rpow_nonneg hKg0.le _)) (Real.exp_pos _).le
    have hpre : Kg^e * x^(5/4*p) * C₀^p * E₀^p ≤ K * x^2 * E₀^p := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE₀ _)
      have h1 : Kg^e ≤ Kg := Real.rpow_le_self_of_one_le hKg he1
      have h2 := rpow_le_mul_sq (a := 5/4*p) hθ hx (by linarith)
      calc Kg^e * x^(5/4*p) * C₀^p
          ≤ Kg * (θ^(5/4*p - 2) * x^2) * C₀^p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (Real.rpow_nonneg hx0.le _) hKg0.le)
              (Real.rpow_nonneg hC₀ _)
        _ = (Kg * θ^(5/4*p - 2) * C₀^p) * x^2 := by ring
        _ ≤ K * x^2 := mul_le_mul_of_nonneg_right hKpre (sq_nonneg x)
    rw [hre, hsplit, ← hkqp]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hfirst (Real.rpow_nonneg hkq0 _)) hpre
      (by positivity) (mul_nonneg (Real.rpow_nonneg hkq0 _)
        (Finset.prod_nonneg fun l hl => ?_))
    have := hb0 l hl
    positivity
  -- assembly
  have hkqp1 : kq^p ≤ 1 := Real.rpow_le_one hkq0 hkq1 hp.le
  have hkqp0 : 0 ≤ kq^p := Real.rpow_nonneg hkq0 _
  have hU₁0 : 0 ≤ U₁ := hW0.trans hWU
  have herr0 : 0 ≤ 7 * U^2 * t := by positivity
  calc (kq * kb)^p * (((C₀*E₀ + t^(1/p))^s * Mr)^(p/s) * (B + t^(1/e))^(e/2) * B^(e/2) *
        (Z + t^(1/e))^e)
      ≤ (kq * kb)^p * ((((C₀*E₀)^p + t) * Mr^(p/s)) * (B^e + t) * (Z^e + t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (mul_nonneg hkq0 hkb0) _)
        rw [mul_assoc (((C₀*E₀ + t^(1/p))^s * Mr)^(p/s))]
        have g0 : 0 ≤ ((C₀*E₀)^p + t) * Mr^(p/s) :=
          mul_nonneg (add_nonneg hX0 ht) (Real.rpow_nonneg hMr0 _)
        have g1 : 0 ≤ B^e + t := add_nonneg (Real.rpow_nonneg hB0 _) ht
        refine mul_le_mul (mul_le_mul f0 f1 ?_ g0) f2 (Real.rpow_nonneg
          (add_nonneg hZ0.le hte0) _) (mul_nonneg g0 g1)
        exact mul_nonneg (Real.rpow_nonneg (add_nonneg hB0 hte0) _) (Real.rpow_nonneg hB0 _)
    _ = kq^p * W * (((C₀*E₀)^p + t) * (B^e + t) * (Z^e + t)) := by
        rw [Real.mul_rpow hkq0 hkb0, hW]; ring
    _ ≤ kq^p * W * ((C₀*E₀)^p * B^e * Z^e + 7 * U^2 * t) :=
        mul_le_mul_of_nonneg_left herr (mul_nonneg hkqp0 hW0)
    _ = kq^p * W * ((C₀*E₀)^p * B^e * Z^e) + kq^p * W * (7 * U^2 * t) := by ring
    _ ≤ _ := by
        refine add_le_add hmain ((mul_le_mul_of_nonneg_right ?_ herr0).trans hδ)
        calc kq^p * W ≤ 1 * U₁ := mul_le_mul hkqp1 hWU hW0 zero_le_one
          _ = U₁ := one_mul _

end SigmaModel.TiltPathTerm
