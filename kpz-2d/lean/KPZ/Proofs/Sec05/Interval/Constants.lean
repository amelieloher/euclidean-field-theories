module

public import KPZ.Proofs.Sec05.Interval.Cutoffs
import Mathlib.Tactic.Ring

/-!
# Collecting the uniform constants

The cutoff decay absorbs the derivative loss and the last insertion
retains its additional power of the coupling, as in Step 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

public theorem weakCoupling_mono {η : Mollifier} {u₀ u₁ d v : ℝ} (h : WeakCoupling η u₀ d v)
    (hu : u₀ ≤ u₁) : WeakCoupling η u₁ d v :=
  ⟨h.d_pos, h.d_le_one, h.v_pos, h.below_pole, h.coupling_pos, h.coupling_le.trans hu⟩

private theorem abs_rate {u M a A σ : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hm : 0 ≤ M)
    (hcut : A + 1 ≤ σ*a) (j : ℕ) :
    (u^j * Real.exp (A*M)) * (u * (Real.exp (-(a*M))) ^ σ) ≤ u * Real.exp (-M) := by
  calc
    _ = (u^j * u) * (Real.exp (A*M) * (Real.exp (-(a*M))) ^ σ) := by ring
    _ ≤ (1*u) * Real.exp (-M) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hu hu₁) hu)
        (cutoff_absorb hm hcut) (by positivity) (by positivity)
    _ = _ := by rw [one_mul]

public theorem collect_rates {i J k M : ℕ} (hi : i ≤ J) {u A H B E : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hA : 1 ≤ A)
    (hH : 0 ≤ H) (hHA : H ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A) (hE : 0 ≤ E) (hEA : E ≤ A)
    {L σ α R C : ℕ → ℝ} (hL : ∀ j ≤ i, 0 ≤ L j) (hLA : ∀ j ≤ i, L j ≤ A)
    (hC : ∀ j < i, 0 ≤ C j) (hCA : ∀ j < i, C j ≤ A)
    (hcut : ∀ j < i, R j + 1 ≤ σ j * α j) :
    let Z := 3 * (k+1) * (J+1) * A^4
    let C₀ := max Z (J : ℝ)
    let e := ENNReal.ofReal
    (k+1) * (e (L i * (B*u^i*(1+M)^i)) * (e H * e (E*u)) +
      ∑ j ∈ Finset.range i, (e (L j * (B*u^j*Real.exp (R j*M))) * 3) *
        (e H * e (C j*u*(trialCutoff α M j)^σ j))) ≤
      e (C₀ * (1+M)^C₀ * (u^(i+1) + u*Real.exp (-M))) := by
  let W : ℝ := 1+M
  let Q : ℝ := W^J * (u^(i+1) + u*Real.exp (-M))
  let Z : ℝ := 3 * (k+1) * (J+1) * A^4
  let C₀ := max Z (J : ℝ)
  let e := ENNReal.ofReal
  have hW : 1 ≤ W := by unfold W; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hprod {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hfA : f ≤ A) (hgA : g ≤ A) :
      L i * B * (f*g) ≤ A^4 := by
    calc
      _ ≤ A*A*(A*A) := by gcongr; exact hLA i le_rfl
      _ = _ := by ring
  have hLi := hL i le_rfl
  have hterm : e (L i * (B*u^i*W^i)) * (e H * e (E*u)) ≤ e (3*A^4*Q) := by
    dsimp only [e]
    rw [← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (L i*B*(H*E)) * (W^i*u^(i+1)) := by rw [pow_succ]; ring
      _ ≤ A^4 * Q := by
        apply mul_le_mul (hprod hH hE hHA hEA) _ (by positivity) (by positivity)
        unfold Q
        exact mul_le_mul (pow_le_pow_right₀ hW hi) (le_add_of_nonneg_right (by positivity))
          (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [pow_nonneg hA₀ 4]) hQ
  have hcmp (j : ℕ) (hj : j ∈ Finset.range i) :
      (e (L j * (B*u^j*Real.exp (R j*M))) * 3) *
        (e H * e (C j*u*(trialCutoff α M j)^σ j)) ≤ e (3*A^4*Q) := by
    have hj' := Finset.mem_range.mp hj
    have hLj := hL j hj'.le
    have hCj := hC j hj'
    dsimp only [e]
    rw [← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_ofNat (n := 3),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (3*(L j*B*(H*C j))) *
          ((u^j * Real.exp (R j*M)) * (u * Real.exp (-(α j*M)) ^ σ j)) := by
        unfold trialCutoff
        ring
      _ ≤ (3*A^4) * (u*Real.exp (-M)) := by
        apply mul_le_mul _ (abs_rate hu hu₁ (Nat.cast_nonneg M) (hcut j hj') j)
          (by positivity) (by positivity)
        calc
          _ ≤ 3*(A*A*(A*A)) := by gcongr <;> first | exact hLA j hj'.le | exact hCA j hj'
          _ = _ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ 1 * (u^(i+1)+u*Real.exp (-M)) := by
            rw [one_mul]
            exact le_add_of_nonneg_left (by positivity)
          _ ≤ Q := mul_le_mul_of_nonneg_right (one_le_pow₀ hW) (by positivity)
  have hsum : (∑ j ∈ Finset.range i,
      (e (L j * (B*u^j*Real.exp (R j*M))) * 3) *
        (e H * e (C j*u*(trialCutoff α M j)^σ j))) ≤ i * e (3*A^4*Q) :=
    (Finset.sum_le_sum hcmp).trans_eq (by simp)
  change (k+1) * (e (L i * (B*u^i*W^i)) * (e H * e (E*u)) + _) ≤ _
  refine (mul_le_mul_right (add_le_add hterm hsum) _).trans ?_
  rw [← one_add_mul]
  have hn : (1 + (i : ℝ≥0∞)) ≤ J+1 :=
    (add_le_add_right (show (i : ℝ≥0∞) ≤ J by exact_mod_cast hi) 1).trans_eq (add_comm _ _)
  refine (mul_le_mul_right (mul_le_mul_left hn _) _).trans ?_
  change (k+1) * ((J+1) * e (3*A^4*Q)) ≤ e (C₀ * W^C₀ * (u^(i+1)+u*Real.exp (-M)))
  have hz : (k+1) * ((J+1) * e (3*A^4*Q)) = e (Z * Q) := by
    dsimp only [Z, e]
    rw [show (3 : ℝ) * (k+1) * (J+1) * A^4 * Q = (k+1)*((J+1)*(3*A^4*Q)) by ring]
    simp only [ENNReal.ofReal_mul (show 0 ≤ (k : ℝ)+1 by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (J : ℝ)+1 by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _ : (0 : ℝ) ≤ _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hz]
  apply ENNReal.ofReal_le_ofReal
  have hp : W^J ≤ W^C₀ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW (le_max_right ..)
  unfold Q
  calc
    _ = Z * W^J * (u^(i+1)+u*Real.exp (-M)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left ..) hp (by positivity) ((by unfold Z; positivity : 0 ≤ Z).trans (le_max_left ..))) (by positivity)

end KPZ.Interval
