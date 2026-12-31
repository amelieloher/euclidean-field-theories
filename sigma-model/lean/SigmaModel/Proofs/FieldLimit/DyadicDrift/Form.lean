module

public import SigmaModel.Proofs.Drift.FiniteSide.Moment
public import SigmaModel.Proofs.Obs.EdgeLift.Forms
public import SigmaModel.Statements.Bg.Lattice.Basic

/-! The kinetic moment budgets in L8062–L8066. -/

public section

namespace SigmaModel.FieldDyadicDrift

theorem radius_eq (z : Lattice) : Bg.latticeRadius z = euclNorm z := by
  rw [Bg.latticeRadius, euclNorm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem form_weight {F : FormClass} {K : Lattice → ℝ} (hK : IsForm F K) :
    Summable (fun z => |K z| * (1 + Bg.latticeRadius z) ^ 5) ∧
      ∑' z, |K z| * (1 + Bg.latticeRadius z) ^ 5 ≤
        (120 / F.rate ^ 5 * Real.exp F.rate) * F.upper := by
  let A := 120 / F.rate ^ 5 * Real.exp F.rate
  have hbound (z : Lattice) : (1 + Bg.latticeRadius z) ^ 5 ≤
      A * Real.exp (F.rate * euclNorm z) := by
    rw [radius_eq]
    have h := Real.pow_div_factorial_le_exp (F.rate * (1 + euclNorm z))
      (mul_nonneg F.rate_pos.le (by unfold euclNorm; positivity)) 5
    rw [mul_pow] at h
    have hd := (div_le_iff₀ (show (0 : ℝ) < (Nat.factorial 5 : ℝ) by norm_num)).mp h
    rw [mul_comm (F.rate ^ 5)] at hd
    have hd' := (le_div_iff₀ (pow_pos F.rate_pos 5)).mpr hd
    rw [show A * Real.exp (F.rate * euclNorm z) =
      Real.exp (F.rate * (1 + euclNorm z)) * (Nat.factorial 5 : ℝ) / F.rate ^ 5 by
        unfold A
        rw [mul_add, mul_one, Real.exp_add]
        norm_num
        ring]
    exact hd'
  have hs (s : Finset Lattice) :
      ∑ z ∈ s, |K z| * (1 + Bg.latticeRadius z)^5 ≤ A * F.upper := by
    calc
      _ ≤ ∑ z ∈ s, A * (Real.exp (F.rate * euclNorm z) * |K z|) :=
        Finset.sum_le_sum fun z _ => by
          calc
            _ = (1 + Bg.latticeRadius z)^5 * |K z| := mul_comm ..
            _ ≤ (A * Real.exp (F.rate * euclNorm z)) * |K z| :=
              mul_le_mul_of_nonneg_right (hbound z) (abs_nonneg _)
            _ = _ := mul_assoc ..
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hK.decay s) (by have := F.rate_pos; dsimp [A]; positivity)
  have hn (z : Lattice) : 0 ≤ |K z| * (1 + Bg.latticeRadius z)^5 :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (add_nonneg zero_le_one
      (show 0 ≤ Bg.latticeRadius z from norm_nonneg _)) _)
  exact ⟨summable_of_sum_le hn hs, Real.tsum_le_of_sum_le hn hs⟩

theorem form_zero {F : FormClass} {K : Lattice → ℝ} (hK : IsForm F K) :
    ∑' z, K z = 0 := by
  have ⟨hl, hu⟩ := hK.elliptic 0 (by simp [Real.pi_pos.le])
  have hz : latticeSymbol 0 = 0 := by simp [latticeSymbol]
  rw [hz, mul_zero] at hl hu
  simpa [formSymbol] using le_antisymm hu hl

theorem form_second {F : FormClass} {K : Lattice → ℝ} (hK : IsForm F K)
    (i j : Fin 2) :
    ∑' v, K v * (v i : ℝ) * (v j : ℝ) = if i = j then -2 else 0 := by
  classical
  let e : Lattice ≃ Lattice :=
    { toFun := quarterTurn
      invFun := fun x => ![x 1, -x 0]
      left_inv := by intro x; funext i; fin_cases i <;> simp [quarterTurn]
      right_inv := by intro x; funext i; fin_cases i <;> simp [quarterTurn] }
  have hdiag : (∑' x : Lattice, K x * (x 0 : ℝ) * x 0) = -2 := by
    have h := DriftFiniteSide.form_affine_one hK
    change -(∑' x : Lattice, (x 0 : ℝ)^2 * K x) / 2 = 1 at h
    rw [tsum_congr (g := fun x => (x 0 : ℝ)^2 * K x) (fun x => by ring)]
    linarith
  have hdiag' : (∑' x : Lattice, K x * (x 1 : ℝ) * x 1) = -2 := by
    rw [← e.tsum_eq (fun x => K x * (x 1 : ℝ) * x 1)]
    convert hdiag using 1
    apply tsum_congr
    intro z
    change K (quarterTurn z) * (quarterTurn z 1 : ℝ) * quarterTurn z 1 = _
    rw [hK.turn]
    simp [quarterTurn]
  have hcross : (∑' x : Lattice, K x * (x 0 : ℝ) * x 1) = 0 := by
    have h := e.tsum_eq (fun x => K x * (x 0 : ℝ) * x 1)
    have he (z : Lattice) : K (e z) * (e z 0 : ℝ) * e z 1 =
        -(K z * (z 0 : ℝ) * z 1) := by
      change K (quarterTurn z) * (quarterTurn z 0 : ℝ) * quarterTurn z 1 = _
      rw [hK.turn]
      simp [quarterTurn]
      ring
    simp_rw [he, tsum_neg] at h
    linarith
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at *
  · simpa using hdiag
  · simpa using hcross
  · simpa [mul_right_comm] using hcross
  · simpa using hdiag'

end SigmaModel.FieldDyadicDrift
