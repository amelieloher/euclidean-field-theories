module

public import SigmaModel.Proofs.Cost.Budget.CopiedScaleSum
public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! The geometric and reciprocal summation in L4960 and L4988. -/

public section

namespace SigmaModel.CostFixedRotation

private theorem reciprocal_step {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hc' : c ≤ 1) :
    x ^ (-6 : ℝ) ≤ (32/c) * (x ^ (-5 : ℝ) - (x+c) ^ (-5 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x+c := by linarith
  rw [show (-6 : ℝ) = -(6 : ℕ) by norm_num,
    show (-5 : ℝ) = -(5 : ℕ) by norm_num]
  simp only [Real.rpow_neg hx0.le, Real.rpow_neg hu.le, Real.rpow_natCast]
  have hsum : x^5 + c*x^4 ≤ (x+c)^5 := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ x^4) hc.le,
      mul_nonneg (by positivity : 0 ≤ x^3) (sq_nonneg c),
      mul_nonneg (sq_nonneg x) (by positivity : 0 ≤ c^3),
      mul_nonneg hx0.le (by positivity : 0 ≤ c^4), show 0 ≤ c^5 by positivity]
  have hx2 : (x+c)^5 ≤ (2*x)^5 := by gcongr; linarith
  have hle : c*(x+c)^5 ≤ 32*x*((x+c)^5-x^5) := by
    calc
      _ ≤ c*(2*x)^5 := mul_le_mul_of_nonneg_left hx2 hc.le
      _ = 32*x*(c*x^4) := by ring
      _ ≤ _ := by gcongr; linarith only [hsum]
  field_simp
  nlinarith only [hle]

theorem vertical_sum {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℕ → ℝ) (k : ℕ), 1 ≤ B k →
      (∀ l ≤ k, B k + c * (k-l : ℕ) ≤ B l) →
      B k * (∑ l ∈ Finset.range (k+1), Real.sqrt (B l / B k) *
        B l ^ (-7 : ℝ)) ≤ C * B k ^ (-5 : ℝ) := by
  let d := min c 1
  have hd : 0 < d := lt_min hc zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  refine ⟨32/d, by positivity, ?_⟩
  intro B k hk hB
  have hk0 : 0 < B k := by linarith
  let f (a : ℕ) := (B k + d * (a : ℝ)) ^ (-5 : ℝ)
  have hterm (l : ℕ) (hl : l ≤ k) :
      B k * (Real.sqrt (B l / B k) * B l ^ (-7 : ℝ)) ≤
        (32/d) * (f (k-l) - f (k-l+1)) := by
    have hle := hB l hl
    have hc' : B k + d * (k-l : ℕ) ≤ B l :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left c 1)
        (Nat.cast_nonneg (α := ℝ) (k-l))) _).trans hle
    have hn : 0 ≤ d * ((k-l : ℕ) : ℝ) := by positivity
    have hmono : B k ≤ B l := by linarith
    have hx : 0 < B l := by linarith
    have hr : 1 ≤ B l / B k := (le_div_iff₀ hk0).2 (by simpa using hmono)
    have hroot : Real.sqrt (B l / B k) ≤ B l / B k := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hr (show (1/2 : ℝ) ≤ 1 by norm_num)
    calc
      _ ≤ B k * (B l / B k * B l ^ (-7 : ℝ)) := by gcongr
      _ = B l ^ (-6 : ℝ) := by
        rw [show (-6 : ℝ) = 1 + -7 by norm_num, Real.rpow_add hx, Real.rpow_one]
        field_simp
      _ ≤ (B k + d * ((k-l : ℕ) : ℝ)) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hc' (by norm_num)
      _ ≤ _ := by
        have he := reciprocal_step (x := B k+d*((k-l : ℕ) : ℝ))
          (by linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (k-l))]) hd hd'
        simpa only [f, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc] using he
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ l ∈ Finset.range (k+1), 32/d * (f (k-l) - f (k-l+1)) :=
      Finset.sum_le_sum fun l hl => hterm l (by have := Finset.mem_range.mp hl; omega)
    _ = (32/d) * ∑ l ∈ Finset.range (k+1), (f l - f (l+1)) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using Finset.sum_range_reflect (fun l => f l - f (l+1)) (k+1)
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      dsimp [f]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem horizontal_sum {L : ℕ} (hL : 2 ≤ L) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (B : ℕ → ℝ) (k : ℕ), 1 ≤ B k →
      (∀ l ≤ k, B k ≤ B l ∧ B l ≤ B k + C * (k-l : ℕ)) →
      (∑ l ∈ Finset.range k, (L : ℝ)^l * Real.sqrt (B l/B k) *
        (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ))) ≤ A * (L : ℝ)^k := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  let ρ := (L : ℝ)^(-1/2 : ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := by
    dsimp [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  let f (i : ℕ) := ρ^i * (1+(C+1)*(i : ℝ))^ (2 : ℝ)
  have hf : Summable f := by
    have hs := CostBudget.summable_geometric_affine_rpow (ρ := ρ) (c := C+1) (a := 2)
      hρ hρ' (by linarith) (by norm_num)
    refine hs.of_nonneg_of_le (fun i => by dsimp [f]; positivity) ?_
    intro i
    dsimp [f]
    gcongr
    linarith
  have hfn (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  refine ⟨∑' i, f i, tsum_nonneg hfn, ?_⟩
  intro B k hk hB
  have hk0 : 0 < B k := by linarith
  have hterm (l : ℕ) (hl : l < k) :
      (L : ℝ)^l * Real.sqrt (B l/B k) * (1+(k-l : ℕ)) *
        (L : ℝ)^((k-l : ℕ)/(2 : ℝ)) ≤ (L : ℝ)^k * f (k-l) := by
    let x := ((k-l : ℕ) : ℝ)
    have hx : 0 ≤ x := by positivity
    have hr : 1 ≤ B l/B k := (le_div_iff₀ hk0).2 (by simpa using (hB l hl.le).1)
    have hratio : B l/B k ≤ 1+C*x := by
      rw [div_le_iff₀ hk0]
      have h := (hB l hl.le).2
      change B l ≤ B k + C*x at h
      nlinarith only [h, mul_nonneg (mul_nonneg hC hx) (sub_nonneg.mpr hk)]
    have hroot : Real.sqrt (B l/B k) ≤ 1+(C+1)*x := by
      rw [Real.sqrt_eq_rpow]
      refine (Real.rpow_le_rpow_of_exponent_le hr (show (1/2 : ℝ) ≤ 1 by norm_num)).trans ?_
      rw [Real.rpow_one]
      linarith only [hratio, hx]
    have he : (L : ℝ)^l * (L : ℝ)^(x/2) = (L : ℝ)^k * ρ^(k-l) := by
      dsimp [ρ, x]
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), ← Real.rpow_mul_natCast
        (by positivity), ← Real.rpow_natCast (L : ℝ) k, ← Real.rpow_add (by positivity)]
      congr 1
      rw [Nat.cast_sub hl.le]
      ring
    calc
      _ = ((L : ℝ)^l * (L : ℝ)^(x/2)) * (Real.sqrt (B l/B k) * (1+x)) := by ring
      _ ≤ (L : ℝ)^k * ρ^(k-l) * ((1+(C+1)*x)^ (2 : ℝ)) := by
        rw [he, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, pow_two]
        gcongr
        nlinarith only [mul_nonneg hC hx]
      _ = _ := by dsimp [f,x]; ring
  calc
    _ ≤ ∑ l ∈ Finset.range k, (L : ℝ)^k * f (k-l) :=
      Finset.sum_le_sum fun l hl => hterm l (Finset.mem_range.mp hl)
    _ ≤ ∑ l ∈ Finset.range (k+1), (L : ℝ)^k * f (k-l) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => by positivity)
    _ = (L : ℝ)^k * ∑ l ∈ Finset.range (k+1), f l := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using Finset.sum_range_reflect f (k+1)
    _ ≤ _ := by rw [mul_comm]; gcongr; exact hf.sum_le_tsum _ (fun i _ => hfn i)

end SigmaModel.CostFixedRotation
