module

public import SigmaModel.Statements.Obs.Scalar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The five-point Laplacian has symbol `ω` and belongs to a form class (L778-L780). -/

public section

namespace SigmaModel

open scoped Matrix

private theorem stepNorm_eq_one (x : Lattice) :
    stepNorm x = 1 ↔ x = ![1, 0] ∨ x = ![-1, 0] ∨ x = ![0, 1] ∨ x = ![0, -1] := by
  constructor
  · intro h
    change (x 0).natAbs + (x 1).natAbs = 1 at h
    have hc : ((x 0).natAbs = 1 ∧ (x 1).natAbs = 0) ∨
        ((x 0).natAbs = 0 ∧ (x 1).natAbs = 1) := by omega
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hz := Int.natAbs_eq_zero.mp h1
      have hsign : x 0 = 1 ∨ x 0 = -1 := by simpa [h0] using Int.natAbs_eq (x 0)
      rcases hsign with he | he
      · exact Or.inl (by ext i; fin_cases i <;> simp [he, hz])
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [he, hz]))
    · have hz := Int.natAbs_eq_zero.mp h0
      have hsign : x 1 = 1 ∨ x 1 = -1 := by simpa [h1] using Int.natAbs_eq (x 1)
      rcases hsign with he | he
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [he, hz])))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [he, hz])))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

open Classical in
theorem ObsFold.laplace_coeff (z : Lattice) :
    laplaceForm z = (if z = 0 then 4 else 0) -
      (if z = ![1, 0] then 1 else 0) - (if z = ![-1, 0] then 1 else 0) -
      (if z = ![0, 1] then 1 else 0) - (if z = ![0, -1] then 1 else 0) := by
  have h₀₁ : (0 : Lattice) ≠ ![1, 0] := by decide
  have h₀₂ : (0 : Lattice) ≠ ![-1, 0] := by decide
  have h₀₃ : (0 : Lattice) ≠ ![0, 1] := by decide
  have h₀₄ : (0 : Lattice) ≠ ![0, -1] := by decide
  have h₁₂ : (![1, 0] : Lattice) ≠ ![-1, 0] := by decide
  have h₁₃ : (![1, 0] : Lattice) ≠ ![0, 1] := by decide
  have h₁₄ : (![1, 0] : Lattice) ≠ ![0, -1] := by decide
  have h₂₃ : (![-1, 0] : Lattice) ≠ ![0, 1] := by decide
  have h₂₄ : (![-1, 0] : Lattice) ≠ ![0, -1] := by decide
  have h₃₄ : (![0, 1] : Lattice) ≠ ![0, -1] := by decide
  by_cases hz : z = 0
  · subst z
    rw [laplaceForm, ite_eq_left rfl]
    simp [*]
  · rw [laplaceForm, ite_eq_right hz, ite_eq_right hz]
    simp only [stepNorm_eq_one]
    by_cases h₁ : z = ![1, 0]
    · subst z
      simp [*]
    by_cases h₂ : z = ![-1, 0]
    · subst z
      simp [*]
    by_cases h₃ : z = ![0, 1]
    · subst z
      simp [*]
    by_cases h₄ : z = ![0, -1]
    · subst z
      simp [*]
    · simp [h₁, h₂, h₃, h₄]

private def stencil : Finset Lattice := {0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

private theorem laplace_off_stencil (x : Lattice) (h : x ∉ stencil) : laplaceForm x = 0 := by
  have hz : x ≠ 0 := fun hx => h (by simp [stencil, hx])
  have ho : stepNorm x ≠ 1 := fun hx => h (by simpa [stencil] using
    (Or.inr ((stepNorm_eq_one x).mp hx) :
      x = 0 ∨ x = ![1, 0] ∨ x = ![-1, 0] ∨ x = ![0, 1] ∨ x = ![0, -1]))
  simp [laplaceForm, hz, ho]

private theorem laplace_symbol (p : Fin 2 → ℝ) :
    formSymbol laplaceForm p = latticeSymbol p := by
  unfold formSymbol
  rw [tsum_eq_sum (s := stencil) (fun x hx => by rw [laplace_off_stencil x hx, zero_mul])]
  have h₀ : laplaceForm (0 : Lattice) = 4 := by simp [laplaceForm]
  have h₁ : laplaceForm ![1, 0] = -1 := by
    rw [laplaceForm, ite_eq_right (by decide), ite_eq_left (by decide)]
  have h₂ : laplaceForm ![-1, 0] = -1 := by
    rw [laplaceForm, ite_eq_right (by decide), ite_eq_left (by decide)]
  have h₃ : laplaceForm ![0, 1] = -1 := by
    rw [laplaceForm, ite_eq_right (by decide), ite_eq_left (by decide)]
  have h₄ : laplaceForm ![0, -1] = -1 := by
    rw [laplaceForm, ite_eq_right (by decide), ite_eq_left (by decide)]
  have hd₁ : (0 : Lattice) ∉ ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Finset Lattice) := by
    decide
  have hd₂ : (![1, 0] : Lattice) ∉ ({![-1, 0], ![0, 1], ![0, -1]} : Finset Lattice) := by
    decide
  have hd₃ : (![-1, 0] : Lattice) ∉ ({![0, 1], ![0, -1]} : Finset Lattice) := by decide
  have hd₄ : (![0, 1] : Lattice) ∉ ({![0, -1]} : Finset Lattice) := by decide
  simp only [stencil, Finset.sum_insert hd₁, Finset.sum_insert hd₂, Finset.sum_insert hd₃,
    Finset.sum_insert hd₄, Finset.sum_singleton, h₀, h₁, h₂, h₃, h₄, latticeSymbol,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
  norm_num [Real.cos_neg]
  ring

theorem LaplaceForm.proof : LaplaceForm.Stmt := by
  refine ⟨⟨⟨1, 1, 20 * Real.exp 1, zero_lt_one, zero_lt_one⟩, ?_⟩, laplace_symbol⟩
  constructor
  · intro S
    calc
      _ = ∑ x ∈ S ∩ stencil, Real.exp (1 * euclNorm x) * |laplaceForm x| := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro x hx hnot
        rw [laplace_off_stencil x (fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)), abs_zero,
          mul_zero]
      _ ≤ ∑ x ∈ stencil, Real.exp (1 * euclNorm x) * |laplaceForm x| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ 20 * Real.exp 1 := by
        have hcard : stencil.card ≤ 5 := by decide
        have hb (x : Lattice) (hx : x ∈ stencil) :
            Real.exp (1 * euclNorm x) * |laplaceForm x| ≤ 4 * Real.exp 1 := by
          have hn : euclNorm x ≤ 1 := by
            simp only [stencil, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with (rfl | rfl | rfl | rfl | rfl) <;> norm_num [euclNorm]
          have ha : |laplaceForm x| ≤ 4 := by
            unfold laplaceForm
            split_ifs <;> norm_num
          have he := Real.exp_le_exp.mpr (show 1 * euclNorm x ≤ 1 by simpa using hn)
          calc
            _ ≤ Real.exp 1 * 4 := mul_le_mul he ha (abs_nonneg _) (Real.exp_pos _).le
            _ = _ := mul_comm _ _
        calc
          _ ≤ ∑ _x ∈ stencil, 4 * Real.exp 1 := Finset.sum_le_sum hb
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc : (stencil.card : ℝ) ≤ 5 := by exact_mod_cast hcard
            calc
              _ ≤ 5 * (4 * Real.exp 1) := mul_le_mul_of_nonneg_right hc (by positivity)
              _ = _ := by ring
  · intro x
    have hz : quarterTurn x = 0 ↔ x = 0 := by
      constructor
      · intro h
        have h₀ := congrFun h 1
        have h₁ := congrFun h 0
        ext i
        fin_cases i <;> simp_all [quarterTurn]
      · rintro rfl
        ext i
        fin_cases i <;> simp [quarterTurn]
    have hs : stepNorm (quarterTurn x) = stepNorm x := by
      simp [stepNorm, quarterTurn, Nat.add_comm]
    simp only [laplaceForm, hz, hs]
  · intro p _
    rw [laplace_symbol]
    have hn : 0 ≤ latticeSymbol p := by
      apply Finset.sum_nonneg
      intro μ _
      linarith [Real.cos_le_one (p μ)]
    have hu : 1 ≤ 20 * Real.exp 1 := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
      linarith
    exact ⟨by simp, le_mul_of_one_le_left hn hu⟩
  · intro p _
    rw [laplace_symbol, sub_self, abs_zero]
    positivity

end SigmaModel

