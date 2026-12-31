module

public import YMFlow.M2.Proofs.BlockSymbols.Iso
public import YMFlow.M2.Proofs.BlockSymbols.Weighted

/-!
# x.blocksymbols: the space `𝔳` at `k = 0` (11:370-374)

`𝔳 = {(b⁻²B̄, 0)}` is `𝒜̂(0)` of the constant triples `(0,0,B)` (`A_eBv`); `𝒜̂(0)` is an isometry there
(`nsq_fBv`, "a cell contains `b⁴` points"), and `𝔳` is orthogonal to the range of `∇̃̂(0) ⊕ 0` (`orth_v`: the
divergence of a constant field on the periodic cell vanishes).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2
open scoped Matrix

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The coarse coordinate of the same direction and colour as a fine coordinate. -/
def cIdx {b : ℕ} (a : CellIdx b N) : CellIdx 1 N := (fun _ => 0, a.2.1, a.2.2)

/-- The constant triple `(0, 0, B)`. -/
def eBv (b : ℕ) (B : CellIdx 1 N → ℂ) : FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N) → ℂ :=
  Sum.elim 0 (Sum.elim 0 B)

/-- The pair `(B̄, 0)` of the constant fine field `B̄` and zero. -/
def fBv (b : ℕ) (B : CellIdx 1 N → ℂ) : CellIdx b N ⊕ CellIdx 1 N → ℂ :=
  Sum.elim (fun a => B (cIdx a)) 0

theorem cell1_ext {c₁ c₂ : CellIdx 1 N} (h1 : c₁.2.1 = c₂.2.1) (h2 : c₁.2.2 = c₂.2.2) : c₁ = c₂ :=
  Prod.ext (Subsingleton.elim _ _) (Prod.ext h1 h2)

theorem eBv_eq (b : ℕ) (B : CellIdx 1 N → ℂ) : eBv b B = ∑ c' : CellIdx 1 N, B c' • eB b c'.2.1 c'.2.2 := by
  ext x
  rcases x with x | x | x
  · simp [eBv, eB]
  · simp [eBv, eB]
  · simp only [eBv, eB, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro c' _ hc
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hc (cell1_ext h1.symm h2.symm)
    · simp

theorem fBv_eq (b : ℕ) (B : CellIdx 1 N → ℂ) : fBv b B = ∑ c' : CellIdx 1 N, B c' • fB b c'.2.1 c'.2.2 := by
  ext x
  rcases x with x | x
  · simp only [fBv, fB, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (cIdx x)]
    · simp [cIdx]
    · intro c' _ hc
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hc (cell1_ext (by simp [cIdx, h1]) (by simp [cIdx, h2]))
    · simp
  · simp [fBv, fB]

/-- **11:372**: `𝒜̂_0(0)(0,0,B) = b⁻²(B̄, 0)`. -/
theorem A_eBv {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (d : Data0 K W0 X)
    (hb : 0 < K.b) (B : CellIdx 1 N → ℂ) :
    rs (changeA K W0 X) 0 *ᵥ eBv K.b B = (((K.b : ℂ) ^ 2)⁻¹) • fBv K.b B := by
  rw [eBv_eq, Matrix.mulVec_sum, fBv_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Matrix.mulVec_smul, A_eB d hb, smul_comm]

theorem card_offsets (b : ℕ) : Fintype.card (Dir → Fin b) = b ^ 4 := by
  simp

theorem sum_cIdx (b : ℕ) (g : CellIdx 1 N → ℝ) :
    ∑ a : CellIdx b N, g (cIdx a) = (b : ℝ) ^ 4 * ∑ c' : CellIdx 1 N, g c' := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := g)]
  simp only [cIdx, Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul, Nat.cast_pow,
    Fintype.sum_unique]
  congr 1

/-- **11:374**, "a cell contains `b⁴` points": `|b⁻²B̄|² = |B|²`. -/
theorem nsq_fBv {b : ℕ} (hb : 0 < b) (B : CellIdx 1 N → ℂ) :
    nsq ((((b : ℂ) ^ 2)⁻¹) • fBv b B) = nsq B := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : ∀ x, Complex.normSq (((((b : ℂ) ^ 2)⁻¹) • fBv b B) x) =
      ((b : ℝ) ^ 4)⁻¹ * Complex.normSq (fBv b B x) := by
    intro x
    rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_inv, map_pow, Complex.normSq_natCast]
    ring
  rw [nsq_eq, nsq_eq]
  simp only [h1]
  rw [← Finset.mul_sum, Fintype.sum_sum_type]
  simp only [fBv, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
  rw [sum_cIdx b (fun c' => Complex.normSq (B c'))]
  field_simp

theorem ewave_k0 (z : Pt ℤ) : ewave 0 z = 1 := by
  simp [ewave, kdot]

theorem shiftR_injective {b : ℕ} (i : Dir) : Function.Injective fun r : Dir → Fin b => shiftR r i := by
  intro r r' h
  funext α
  have e := congrFun h α
  simp only [shiftR] at e
  by_cases hα : α = i
  · subst hα
    simp only [if_true] at e
    have e' := congrArg Fin.val e
    simp only at e'
    apply Fin.ext
    have := (r α).2
    have := (r' α).2
    split_ifs at e' <;> omega
  · simpa [hα] using e

/-- **11:374**: `𝔳` is orthogonal to the range of `∇̃̂(0) ⊕ 0`. -/
theorem orth_v {b : ℕ} (hb : 0 < b) (X : Lie N) (B : CellIdx 1 N → ℂ) (ψ : FunIdx b N → ℂ) :
    star (fBv b B) ⬝ᵥ (Matrix.fromRows (rs (gradTilde b X) 0) (0 : Matrix (CellIdx 1 N) (FunIdx b N) ℂ) *ᵥ ψ) =
      0 := by
  rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, fBv, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.zero_apply,
    star_zero, zero_mul, Finset.sum_const_zero, add_zero, rs_gradTilde_mulVec hb, ewave_k0, one_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [cIdx, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [(shiftR_injective (b := b) p.1).bijective_of_finite.sum_comp (fun r => ψ (r, p.2)), sub_self, mul_zero]

end YMFlow.M2.Proofs.BlockSymbols
