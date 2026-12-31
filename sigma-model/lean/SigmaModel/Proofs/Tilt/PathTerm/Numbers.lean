module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The real estimates of one family of translates (for `TiltPathTerm`, P2:L5728–5733)

The factor of one exceptional step, the ratio of the strengths, and the absorption of the three
error terms.
-/

public section

namespace SigmaModel.TiltPathTerm

/-- The factors of one exceptional step with `N` labels are a power `N` of a polynomial in the
strength `b`. -/
theorem step_factor {C b Cs Kg K p s e : ℝ} {P N : ℕ} (hC : 1 ≤ C) (hb : 1 ≤ b)
    (hKg : 1 ≤ Kg) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s) (hps : p ≤ s)
    (he1 : e ≤ 1) (hN : 1 ≤ N) (hK : C * max Cs 1 * 2 * Kg ≤ K) (hCs : 0 ≤ Cs) :
    (C^N * b^P)^p * (Cs * (1+Real.log b)^P * N)^(p/s) * Kg^e ≤ (K * b^(2*P))^N := by
  have hb0 : 0 < b := by linarith
  have hC0 : 0 < C := by linarith
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have hlog1 : 1 + Real.log b ≤ b := by
    have := Real.log_le_sub_one_of_pos hb0
    linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hM : 1 ≤ max Cs 1 := le_max_right _ _
  have hps1 : p/s ≤ 1 := (div_le_one hs).mpr hps
  have hbP : 1 ≤ b^P := one_le_pow₀ hb
  have hx : (C^N * b^P)^p ≤ C^N * b^P :=
    Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hbP) hp1
  have hy : (Cs * (1+Real.log b)^P * N)^(p/s) ≤ max Cs 1 * b^P * N := by
    have h1 : Cs * (1+Real.log b)^P * N ≤ max Cs 1 * b^P * N := by
      gcongr
      exact le_max_left _ _
    have h2 : 1 ≤ max Cs 1 * b^P * N :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hbP) hN1
    exact (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans
      (Real.rpow_le_self_of_one_le h2 hps1)
  have hz : Kg^e ≤ Kg := Real.rpow_le_self_of_one_le hKg he1
  have hmax : max Cs 1 ≤ (max Cs 1)^N := le_self_pow₀ hM (by omega)
  have hKgN : Kg ≤ Kg^N := le_self_pow₀ hKg (by omega)
  have htwo : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hbb : b^P * b^P ≤ (b^(2*P))^N := by
    rw [← pow_add, ← two_mul]
    exact le_self_pow₀ (one_le_pow₀ hb) (by omega)
  calc (C^N * b^P)^p * (Cs * (1+Real.log b)^P * N)^(p/s) * Kg^e
      ≤ (C^N * b^P) * (max Cs 1 * b^P * N) * Kg := by
        refine mul_le_mul (mul_le_mul hx hy (by positivity) (by positivity)) hz
          (by positivity) (by positivity)
    _ = C^N * max Cs 1 * N * Kg * (b^P * b^P) := by ring
    _ ≤ C^N * (max Cs 1)^N * 2^N * Kg^N * (b^(2*P))^N := by
        gcongr
    _ = (C * max Cs 1 * 2 * Kg * b^(2*P))^N := by
        simp only [mul_pow]
    _ ≤ (K * b^(2*P))^N := by
        gcongr

/-- A ratio of strengths which is bounded below has its power `a ≤ 2` below its square. -/
theorem rpow_le_mul_sq {x θ a : ℝ} (hθ : 0 < θ) (hx : θ ≤ x) (ha : a ≤ 2) :
    x^a ≤ θ^(a-2) * x^2 := by
  have hx0 : 0 < x := hθ.trans_le hx
  have h : x^a = x^(a-2) * x^2 := by
    rw [← Real.rpow_two x, ← Real.rpow_add hx0, sub_add_cancel]
  rw [h]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hθ hx (by linarith)) (sq_nonneg x)

/-- Three small errors in a product of three bounded factors. -/
theorem error_bound {X Y Z a b c t U : ℝ} (hX : 0 ≤ X) (hXU : X ≤ U) (hY : 0 ≤ Y)
    (hYU : Y ≤ U) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1) (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    (hbt : b ≤ t) (hc : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ 1) (hU : 1 ≤ U) :
    (X+a) * (Y+b) * (Z+c) ≤ X*Y*Z + 7*U^2*t := by
  have ht0 : 0 ≤ t := ha.trans hat
  have h1U : ∀ u, u ≤ t → u ≤ U := fun u hu => hu.trans (ht.trans hU)
  have key : ∀ u v w : ℝ, 0 ≤ v → 0 ≤ w → u ≤ t → v ≤ U → w ≤ U → u*v*w ≤ U^2*t := by
    intro u v w hv hw hu hvU hwU
    have : u*v*w ≤ t*U*U := by
      apply mul_le_mul _ hwU hw (by positivity)
      exact mul_le_mul hu hvU hv ht0
    nlinarith
  have hZU : Z ≤ U := hZ1.trans hU
  have h1 := key c X Y hX hY hct hXU hYU
  have h2 := key b X Z hX hZ hbt hXU hZU
  have h3 := key b X c hX hc hbt hXU (h1U c hct)
  have h4 := key a Y Z hY hZ hat hYU hZU
  have h5 := key a Y c hY hc hat hYU (h1U c hct)
  have h6 := key a b Z hb hZ hat (h1U b hbt) hZU
  have h7 := key a b c hb hc hat (h1U b hbt) (h1U c hct)
  nlinarith

end SigmaModel.TiltPathTerm
