module

public import YMFlow.M2.Proofs.BlockSymbols.Rs
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor27
import YMFlow.Lib.OneStep.OneStep01

/-!
# x.blocksymbols: the symbol of `∇̃` at `t = 0`

At `t = 0` the field `Ũ^{(0)}` is flat and `∇̃` is the fine gradient on the cells of side `b`: for the coordinate
`(r, i, α)` of a fine field and a fine function `ψ` on the cell, `(∇̃̂_0(k)ψ)(r,i,α) = e^{ik·z}ψ(r', α) - ψ(r, α)`, where
`r + e_i = bz + r'` with `r'` in the cell (`z = e_i` when `r_i = b - 1`, else `z = 0`). This is the symbol used at
11:372-374 (Step 3 of l.determinant).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2
open scoped Matrix

variable {N : ℕ}

/-- The offsets `r'` of `r + e_i = bz + r'` in the cell. -/
def shiftR {b : ℕ} (r : Dir → Fin b) (i : Dir) : Dir → Fin b := fun α =>
  if α = i then ⟨if (r α : ℕ) + 1 = b then 0 else (r α : ℕ) + 1, by have := (r α).2; split_ifs <;> omega⟩
  else r α

/-- The coarse step `z` of `r + e_i = bz + r'`. -/
def stepZ {b : ℕ} (r : Dir → Fin b) (i : Dir) : Pt ℤ := if (r i : ℕ) + 1 = b then unit i else 0

theorem int_decomp {b m z r : ℤ} (hb : 0 < b) (hm0 : 0 ≤ m) (hmb : m ≤ b) (hr0 : 0 ≤ r) (hrb : r < b) :
    m = b * z + r ↔ (if m = b then z = 1 ∧ r = 0 else z = 0 ∧ r = m) := by
  constructor
  · intro h
    have z0 : 0 ≤ z := by
      by_contra hz; push Not at hz
      have : b * z ≤ -b := by nlinarith
      linarith
    have z1 : z ≤ 1 := by
      by_contra hz; push Not at hz
      have : 2 * b ≤ b * z := by nlinarith
      linarith
    split_ifs with hm
    · subst hm
      rcases (show z = 0 ∨ z = 1 by omega) with hz | hz
      · subst hz; omega
      · subst hz; omega
    · rcases (show z = 0 ∨ z = 1 by omega) with hz | hz
      · subst hz; omega
      · subst hz; omega
  · intro h
    split_ifs at h with hm
    · obtain ⟨rfl, rfl⟩ := h; rw [hm]; ring
    · obtain ⟨rfl, rfl⟩ := h; ring

theorem src_iff' {b : ℕ} (hb : 0 < b) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    (a.link 0).1 = a'.pt z ↔ z = 0 ∧ a'.1 = a.1 := by
  constructor
  · intro h
    have hz : ∀ α, z α = 0 ∧ (a'.1 α : ℤ) = a.1 α := by
      intro α
      have e := congrFun h α
      simp only [CellIdx.link, FunIdx.pt, Pi.zero_apply, mul_zero, zero_add] at e
      have d := (int_decomp (b := b) (m := (a.1 α : ℤ)) (z := z α) (r := (a'.1 α : ℤ)) (by exact_mod_cast hb)
        (by positivity) (by have := (a.1 α).2; omega) (by positivity) (by have := (a'.1 α).2; omega)).1 e
      have hne : ((a.1 α : ℕ) : ℤ) ≠ b := by have := (a.1 α).2; omega
      rw [if_neg hne] at d
      exact d
    refine ⟨funext fun α => (hz α).1, funext fun α => Fin.ext ?_⟩
    exact_mod_cast (hz α).2
  · rintro ⟨rfl, h⟩
    funext α
    simp [CellIdx.link, FunIdx.pt, h]

theorem tgt_iff' {b : ℕ} (hb : 0 < b) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    (a.link 0).tgt = a'.pt z ↔ z = stepZ a.1 a.2.1 ∧ a'.1 = shiftR a.1 a.2.1 := by
  have key : ∀ α, (a.link 0).tgt α = a'.pt z α ↔
      z α = stepZ a.1 a.2.1 α ∧ (a'.1 α : ℕ) = (shiftR a.1 a.2.1 α : ℕ) := by
    intro α
    have r1 := (a.1 α).2
    have r2 := (a'.1 α).2
    simp only [Link.tgt, CellIdx.link, FunIdx.pt, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add, stepZ, shiftR, unit]
    by_cases hα : α = a.2.1
    · subst hα
      simp only [Pi.single_eq_same, if_true]
      have d := int_decomp (b := b) (m := (a.1 a.2.1 : ℤ) + 1) (z := z a.2.1) (r := (a'.1 a.2.1 : ℤ))
        (by exact_mod_cast hb) (by positivity) (by omega) (by positivity) (by omega)
      rw [d]
      by_cases h : (a.1 a.2.1 : ℕ) + 1 = b
      · have h' : ((a.1 a.2.1 : ℕ) : ℤ) + 1 = b := by exact_mod_cast h
        simp only [h', h, if_true, Pi.single_eq_same]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · have h' : ¬ (((a.1 a.2.1 : ℕ) : ℤ) + 1 = b) := by exact_mod_cast h
        simp only [h', h, if_false, Pi.zero_apply]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · simp only [Pi.single_eq_of_ne hα, add_zero, if_neg hα]
      have d := int_decomp (b := b) (m := (a.1 α : ℤ)) (z := z α) (r := (a'.1 α : ℤ))
        (by exact_mod_cast hb) (by positivity) (by omega) (by positivity) (by omega)
      have hne : ((a.1 α : ℕ) : ℤ) ≠ b := by omega
      have hs : (if (a.1 a.2.1 : ℕ) + 1 = b then (Pi.single a.2.1 1 : Pt ℤ) else 0) α = 0 := by
        split_ifs <;> simp [Pi.single_eq_of_ne hα]
      rw [d, if_neg hne, hs]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  constructor
  · intro h
    refine ⟨funext fun α => ((key α).1 (congrFun h α)).1, funext fun α => Fin.ext ?_⟩
    exact ((key α).1 (congrFun h α)).2
  · rintro ⟨h1, h2⟩
    funext α
    exact (key α).2 ⟨congrFun h1 α, by rw [h2]⟩

/-- The row `y = 0` of `∇̃` at `t = 0`. -/
theorem gradTilde_row0 (b : ℕ) (X : Lie N) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    gradTilde b X 0 0 z a a' =
      (if (a.link 0).tgt = a'.pt z then (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a.2.2 a'.2 else 0) -
        (if (a.link 0).1 = a'.pt z then (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a.2.2 a'.2 else 0) := by
  simp only [gradTilde, gradT, tKernelGen, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq,
    YMFlow.Lib.Taylor.magTilde_zero, covGradZ, Pi.one_apply, YMFlow.Lib.SUChart.adSU_one, inner_sub_right,
    Pi.single_apply]
  congr 1 <;> split_ifs <;>
    simp [YMFlow.Lib.Taylor.inner_basis]

/-- **The symbol of `∇̃` at `t = 0`.** -/
theorem rs_gradTilde {b : ℕ} (hb : 0 < b) (X : Lie N) (k : Dir → ℝ) (a : CellIdx b N) (a' : FunIdx b N) :
    rs (gradTilde b X) k a a' =
      if a.2.2 = a'.2 then
        (if a'.1 = shiftR a.1 a.2.1 then ewave k (stepZ a.1 a.2.1) else 0) - (if a'.1 = a.1 then 1 else 0)
      else 0 := by
  have eT : ∀ z : Pt ℤ, (((if (a.link 0).tgt = a'.pt z then (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a.2.2 a'.2
      else 0 : ℝ)) : ℂ) * ewave k z = if z = stepZ a.1 a.2.1 then
        (((if a'.1 = shiftR a.1 a.2.1 then (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a.2.2 a'.2 else 0 : ℝ)) : ℂ) *
          ewave k (stepZ a.1 a.2.1) else 0 := by
    intro z
    simp only [tgt_iff' hb]
    by_cases hz : z = stepZ a.1 a.2.1
    · subst hz; simp
    · simp [hz]
  have eS : ∀ z : Pt ℤ, (((if (a.link 0).1 = a'.pt z then (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a.2.2 a'.2
      else 0 : ℝ)) : ℂ) * ewave k z = if z = 0 then
        (((if a'.1 = a.1 then (1 : Matrix (LieIdx N) (LieIdx N) ℝ) a.2.2 a'.2 else 0 : ℝ)) : ℂ) else 0 := by
    intro z
    simp only [src_iff' hb]
    by_cases hz : z = 0
    · subst hz; simp [Lib.OneStep.ewave_zero]
    · simp [hz]
  simp only [rs, gradTilde_row0, Complex.ofReal_sub, sub_mul, eT, eS]
  rw [Summable.tsum_sub (hasSum_ite_eq _ _).summable (hasSum_ite_eq _ _).summable, tsum_ite_eq, tsum_ite_eq]
  simp only [Matrix.one_apply]
  split_ifs <;> simp

/-- `∇̃̂_0(k)` applied to a fine function on the cell. -/
theorem rs_gradTilde_mulVec {b : ℕ} (hb : 0 < b) (X : Lie N) (k : Dir → ℝ) (v : FunIdx b N → ℂ)
    (a : CellIdx b N) :
    (rs (gradTilde b X) k *ᵥ v) a =
      ewave k (stepZ a.1 a.2.1) * v (shiftR a.1 a.2.1, a.2.2) - v (a.1, a.2.2) := by
  simp only [Matrix.mulVec, dotProduct, rs_gradTilde hb, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, sub_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq]

end YMFlow.M2.Proofs.BlockSymbols
