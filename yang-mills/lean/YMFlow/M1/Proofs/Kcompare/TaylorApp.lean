module

public import YMFlow.M1.Proofs.Kcompare.ZG
public import YMFlow.M1.Proofs.Kcompare.Y0d
public import YMFlow.M1.Statements.Compare
import YMFlow.Lib.Series.Series01

/-!
# Kcompare, helper: the scores are close to those of `Y_0` (Step 2, Statement 6.5)

For `|A|, |B| ≤ r`, `s ≤ c₂/r` and `A = 0` on the tree:
`|L_i - f_i(A,B)| ≤ C s r²` and `|L_{12} - δ_{e_1e_2}⟨X,X⟩| ≤ C s r²`, since
`∂_{e,X}Y_0 = ⟨X, B_e - (T̄A)_e⟩ = f(A,B)` and `∂_{e_1,X}∂_{e_2,X}Y_0 = δ⟨X,X⟩` (`Y0d.lean`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem dirDeriv_sub' {L : ℕ+} {k : ℕ} (f g : Field (Torus L) (Lie N) → ℝ) (B : Field (Torus L) (Lie N))
    (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N)
    (hf : ContDiffAt ℝ k (fun t : Fin k → ℝ => f (B + ∑ i, t i • atLink (es i) (Xs i))) 0)
    (hg : ContDiffAt ℝ k (fun t : Fin k → ℝ => g (B + ∑ i, t i • atLink (es i) (Xs i))) 0) :
    dirDeriv (fun B' => f B' - g B') B es Xs = dirDeriv f B es Xs - dirDeriv g B es Xs := by
  unfold dirDeriv
  rw [fun_iteratedFDeriv_sub_apply hf hg]
  rfl

/-- A link of the fine torus outside the tree. -/
theorem exists_free {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) : ∃ e : Link (Torus Lf), ¬ inTreeT b e := by
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · have := Lf.pos; rw [h, hb, zero_mul] at this; exact absurd this (lt_irrefl 0)
    · exact hb
  have hlt : b - 1 < (Lf : ℕ) := by
    have : b ≤ (Lf : ℕ) := by rw [h]; exact Nat.le_mul_of_pos_right b Lc.pos
    omega
  refine ⟨(fun _ => ((b - 1 : ℕ) : Torus Lf), 0), fun ht => ?_⟩
  have h1 := ht.1
  simp only [liftLink, liftPt] at h1
  rw [ZMod.val_natCast_of_lt hlt] at h1
  have h2 : ((b - 1 : ℕ) : ℤ) % (b : ℤ) = ((b - 1 : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by omega)
  rw [h2] at h1
  omega

theorem fF_eq_inner (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (A : Field (Torus (F.side m)) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (f₀ : Link (Torus (F.side (m + 1)))) (X : Lie N) :
    inner ℝ X (B f₀ - F.TbarT m hm1 A f₀) = fF K.params f₀ X A B := by
  unfold fF Flow.TbarT
  rw [inner_sub_right, inner_sum]
  congr 1
  rw [Lib.Series.sum_free K.params.b (fun e => inner ℝ X (TbT K.params (F.side (m + 1)) (F.side m) f₀ e • A e))
    (fun e he => by rw [hA e he, smul_zero, inner_zero_right])]
  exact Finset.sum_congr rfl fun e _ => by rw [inner_smul_right]

/-- **The scores near those of `Y_0`.** -/
theorem score_taylor (hTay : Taylor.Stmt N ε K) (H : HaarChart N) :
    ∃ c₂ C : ℝ, 0 < c₂ ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (r s : ℝ), 1 ≤ r → 0 < s →
      s ≤ c₂ / r → ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      ∀ (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X : Lie N), ‖X‖ ≤ 1 →
        |Hessian.scoreL F m hm1 H s e₁ X A B - fF K.params e₁ X A B| ≤ C * s * r ^ 2 ∧
        |Hessian.scoreL F m hm1 H s e₂ X A B - fF K.params e₂ X A B| ≤ C * s * r ^ 2 ∧
        |Hessian.scoreL2 F m hm1 H s e₁ e₂ X X A B - (if e₁ = e₂ then inner ℝ X X else 0)| ≤
          C * s * r ^ 2 := by
  obtain ⟨c₂, C, hc₂, -, hT⟩ := hTay H
  refine ⟨c₂, C, hc₂, fun F m hm1 r s hr hs hsr A B hA hAr hBr e₁ e₂ X hX => ?_⟩
  obtain ⟨e, he⟩ := exists_free (F.side_succ hm1)
  obtain ⟨-, -, hsm, hb⟩ := hT F m hm1 r s hr hs hsr A B hA hAr hBr
  have h1 := hb e he e₁ e₂ X X hX hX
  have h2 := hb e he e₂ e₂ X X hX hX
  have hY0 : ∀ (k : ℕ) (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N),
      ContDiffAt ℝ k (fun t : Fin k → ℝ => F.Y0 m hm1 A (B + ∑ i, t i • atLink (es i) (Xs i))) 0 := by
    intro k es Xs
    refine ((contDiff_Y0B F m hm1 A).comp ?_).contDiffAt
    exact contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)
  have hd1 : ∀ f₀, dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f₀] ![X] =
      Hessian.scoreL F m hm1 H s f₀ X A B - fF K.params f₀ X A B := by
    intro f₀
    rw [dirDeriv_sub' _ _ B _ _ ((hsm 1 ![f₀] ![X]).of_le (by norm_num)) (hY0 1 ![f₀] ![X]),
      dirDeriv_Y0B_one, fF_eq_inner F m hm1 A hA]
    rfl
  have hd2 : dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![e₁, e₂] ![X, X] =
      Hessian.scoreL2 F m hm1 H s e₁ e₂ X X A B - (if e₁ = e₂ then inner ℝ X X else 0) := by
    rw [dirDeriv_sub' _ _ B _ _ (hsm 2 ![e₁, e₂] ![X, X]) (hY0 2 ![e₁, e₂] ![X, X]), dirDeriv_Y0B_two]
    rfl
  rw [hd1, hd2] at h1
  rw [hd1] at h2
  have a1 := abs_nonneg (dirDeriv (fun A' => F.Ys m hm1 H s A' B - F.Y0 m hm1 A' B) A ![e] ![X])
  have a2 := abs_nonneg (Hessian.scoreL F m hm1 H s e₁ X A B - fF K.params e₁ X A B)
  have a3 := abs_nonneg (Hessian.scoreL2 F m hm1 H s e₁ e₂ X X A B - (if e₁ = e₂ then inner ℝ X X else 0))
  have a4 := abs_nonneg (Hessian.scoreL F m hm1 H s e₂ X A B - fF K.params e₂ X A B)
  have a5 := abs_nonneg (dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![e₂, e₂] ![X, X])
  refine ⟨by linarith, by linarith, by linarith⟩

end YMFlow.M1.Kcompare
