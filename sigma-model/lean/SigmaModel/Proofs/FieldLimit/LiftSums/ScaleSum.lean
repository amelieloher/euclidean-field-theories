module

public import SigmaModel.Statements.FieldLimit.Lift
import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-! FieldLiftScaleSum, the weighted geometric sum of L7999–L8012. -/

public section

namespace SigmaModel

private theorem liftScale_term {A b B : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ b)
    (j : ℕ) (hB : B ≤ b + A * ((j : ℝ) + 1)) :
    Real.sqrt (B / b) ≤ (1 + A * ((j : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ (by linarith : 0 < b)).2
  have hh := mul_nonneg (sub_nonneg.mpr hb)
    (mul_nonneg hA (show 0 ≤ (j : ℝ) + 1 by positivity))
  nlinarith

private theorem liftScale_prefactor {m b : ℝ} {L : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hL : m ≤ L * b ^ (1 / 6 : ℝ)) :
    m * (m⁻¹ ^ 2 + m⁻¹ / Real.sqrt b) ≤ (1 + L) / m := by
  have hm' : 0 < m := by linarith
  have hb' : 0 < Real.sqrt b := Real.sqrt_pos.2 (by linarith)
  have hpow : b ^ (1 / 6 : ℝ) ≤ Real.sqrt b := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have h : m ≤ L * Real.sqrt b :=
    hL.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg L))
  have he : m * (m⁻¹ ^ 2 + m⁻¹ / Real.sqrt b) = 1 / m + 1 / Real.sqrt b := by
    field_simp
  rw [he]
  have hd : 1 / Real.sqrt b ≤ (L : ℝ) / m := by
    apply (div_le_div_iff₀ hb' hm').2
    simpa using h
  rw [add_div]
  linarith

theorem FieldLiftScaleSum.proof : FieldLiftScaleSum.Stmt := by
  intro A q hA hq hq'
  let g : ℕ → ℝ := fun j => q ^ j * (1 + A * ((j : ℝ) + 1)) ^ (1 / 2 : ℝ)
  have hg : Summable g := CostBudget.summable_geometric_affine_rpow
    hq hq' hA (by norm_num)
  have hg₀ (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  have ht : 0 ≤ ∑' j, g j := tsum_nonneg hg₀
  refine ⟨1 + ∑' j, g j, by linarith, ?_⟩
  intro k L m b B hm hb hL _ hB
  have hs : (∑ i ∈ Finset.range k, Real.sqrt (B i / b) * q ^ (k - i - 1)) ≤
      ∑' j, g j := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, g (k - i - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik := Finset.mem_range.mp hi
        have he : (k : ℝ) - i = ((k - i - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hik.le]
          norm_num
        have hBi := (hB i hik.le).2
        rw [he] at hBi
        dsimp [g]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (liftScale_term hA hb _ hBi) (by positivity)
      _ ≤ _ := by
        have hinj : Set.InjOn (fun i : ℕ => k - i - 1) (Finset.range k : Set ℕ) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp at hab
          omega
        rw [← Finset.sum_image hinj]
        exact hg.sum_le_tsum _ (fun j _ => hg₀ j)
  have hp := liftScale_prefactor hm hb hL
  have hs₀ : 0 ≤ ∑ i ∈ Finset.range k, Real.sqrt (B i / b) * q ^ (k - i - 1) := by
    positivity
  calc
    _ ≤ ((1 + L) / m) * (∑' j, g j) := by gcongr
    _ ≤ _ := by
      rw [mul_comm, mul_div_assoc]
      gcongr
      linarith

end SigmaModel
