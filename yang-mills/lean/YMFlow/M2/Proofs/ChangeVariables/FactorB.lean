module

public import YMFlow.M2.Proofs.ChangeVariables.Jfrak

/-!
# l.changevariables: `ℬ` (11:311, 11:331)

`ℬ = C_B·(1 + 𝔫_B)` with the constant `C_B(χ,φ) = χ + b⁻²φ̄` and `𝔫_B(χ,φ) = (b⁻²χ_{∇φ}, 0)`. The inverse of
`C_B` is `ψ ↦ (J*(ψ - (ψ(0))‾), b²ψ(0))`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

/-! ## The matrices -/

theorem ER_apply (b N : ℕ) (c c' : FunIdx b N) :
    (Ebar b N * Rmat b N) c c' = if (∀ i, (c'.1 i : ℕ) = 0) ∧ c.2 = c'.2 then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((fun _ => 0), c.2) fun p hp => by
    simp only [Ebar, Rmat]
    split_ifs with h1 h2 <;> try simp
    exact hp (Prod.ext (funext fun i => Fin.ext (by simp)) h1.symm)]
  simp only [Ebar, Rmat, if_true]
  split_ifs <;> simp_all

theorem base_eq {b N : ℕ} {c c' : FunIdx b N} (hc : ∀ i, (c.1 i : ℕ) = 0) (hc' : ∀ i, (c'.1 i : ℕ) = 0)
    (h : c.2 = c'.2) : c = c' :=
  Prod.ext (funext fun i => Fin.ext (by rw [hc, hc'])) h

/-- `JJ*(1 - ĒR) = 1 - ĒR`: `ψ - (ψ(0))‾` vanishes at the base point. -/
theorem JJt_proj (b N : ℕ) :
    Jint b N * ((Jint b N).transpose * (1 - Ebar b N * Rmat b N)) = 1 - Ebar b N * Rmat b N := by
  ext c c'
  have e : ∀ d : IntIdx b N,
      ((Jint b N).transpose * (1 - Ebar b N * Rmat b N) : Matrix (IntIdx b N) (FunIdx b N) ℝ) d c' =
      (1 - Ebar b N * Rmat b N : Matrix (FunIdx b N) (FunIdx b N) ℝ) d.1 c' := by
    intro d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Jint, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  simp only [Matrix.mul_apply, e, Jint, ite_mul, one_mul, zero_mul]
  by_cases hc : ∃ i, (c.1 i : ℕ) ≠ 0
  · rw [Fintype.sum_eq_single ⟨c, hc⟩ fun d hd => if_neg fun h => hd (Subtype.ext h.symm), if_pos rfl]
  · push Not at hc
    rw [Finset.sum_eq_zero fun d _ => if_neg fun h => by obtain ⟨i, hi⟩ := d.2; exact hi (h ▸ hc i)]
    rw [Matrix.sub_apply, ER_apply, Matrix.one_apply]
    by_cases h : c = c'
    · subst h; simp [hc]
    · rw [if_neg h, if_neg fun h' => h (base_eq hc h'.1 h'.2)]; simp

/-- The matrix of `C_B`. -/
@[expose] def MB (b N : ℕ) : Matrix (FunIdx b N) (IntIdx b N ⊕ FunIdx 1 N) ℝ :=
  Matrix.fromCols (Jint b N) (((b : ℝ) ^ 2)⁻¹ • Ebar b N)

/-- The matrix of `C_B⁻¹`. -/
@[expose] def MBi (b N : ℕ) : Matrix (IntIdx b N ⊕ FunIdx 1 N) (FunIdx b N) ℝ :=
  Matrix.fromRows ((Jint b N).transpose * (1 - Ebar b N * Rmat b N)) (((b : ℝ) ^ 2) • Rmat b N)

theorem MB_mul_MBi {b : ℕ} (hb : 0 < b) (N : ℕ) : MB b N * MBi b N = 1 := by
  have hb' : ((b : ℝ) ^ 2) ≠ 0 := by positivity
  rw [MB, MBi, Matrix.fromCols_mul_fromRows, JJt_proj, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hb', one_smul, sub_add_cancel]

theorem MBi_mul_MB {b : ℕ} (hb : 0 < b) (N : ℕ) : MBi b N * MB b N = 1 := by
  have hb' : ((b : ℝ) ^ 2) ≠ 0 := by positivity
  rw [MB, MBi, Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.mul_fromCols, blk_one']
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    Rmat_mul_Jint, Rmat_mul_Ebar hb, Matrix.mul_zero, Jint_t_mul_Jint, sub_zero, Matrix.mul_one, sub_self,
    smul_zero, smul_smul, inv_mul_cancel₀ hb', one_smul]

end YMFlow.M2.Proofs.ChangeVariables
