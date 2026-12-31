module

public import YMFlow.M1.Proofs.Symbols.ConjBound

/-!
# (e.conj), pairing: the Fourier transform of `(T^*)^j g`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix MeasureTheory

theorem act_transpose_apply (b r j : ℕ) (g : Field ℤ ℝ) (e : Link ℤ) :
    ((Tpow b r j).transpose.act g) e = ∑' f, Tpow b r j f e * g f := by
  simp [Kern.act, Kern.transpose, smul_eq_mul]

theorem summable_coeff {b : ℕ} (hb : Odd b) (r j : ℕ) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) :
    Summable (fun p : Link ℤ × Link ℤ => Tpow b r j p.1 p.2 * |g p.1|) := by
  have hnn : 0 ≤ (fun p : Link ℤ × Link ℤ => Tpow b r j p.1 p.2 * |g p.1|) :=
    fun p => mul_nonneg (Tpow_nonneg b r j _ _) (abs_nonneg _)
  refine (summable_prod_of_nonneg hnn).2 ⟨?_, ?_⟩
  · intro f
    exact ((Tpow_row_hasSum hb r j f).summable.mul_right (|g f|) :)
  · have h2 : ∀ f : Link ℤ, ∑' e, Tpow b r j f e * |g f| = (b : ℝ) ^ j * |g f| := fun f => by
      rw [tsum_mul_right, (Tpow_row_hasSum hb r j f).tsum_eq]
    refine (hg.mul_left ((b : ℝ) ^ j)).congr fun f => ?_
    exact (h2 f).symm

end YMFlow.M1.Symbols
