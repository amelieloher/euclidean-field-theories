module

public import YMFlow.M1.Proofs.TreePoly.Loop
public import YMFlow.M1.Statements.Kernels

/-!
# TreePoly, Step 2: `P(𝒲_0(A)) = P(A)`

`𝒲_0(A) = A + ∇(-φ_A)` and `φ_A` grows linearly, so Statement 4.3 applies.
-/

public section

noncomputable section

namespace YMFlow.M1.TreePoly

open YMFlow

variable {N : ℕ}

theorem norm_segPos (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (p : Pt ℤ) (i : Dir) :
    ∀ k : ℕ, ‖Multiplicative.toAdd (segPos (fun e => Multiplicative.ofAdd (A e)) p i k)‖ ≤ k * rA
  | 0 => by simp [segPos]
  | k + 1 => by
    simp only [segPos, toAdd_mul, toAdd_ofAdd]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ _ := add_le_add (norm_segPos A rA hA p i k) (hA _)
      _ = ((k + 1 : ℕ) : ℝ) * rA := by push_cast; ring

theorem norm_segNeg (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (p : Pt ℤ) (i : Dir) :
    ∀ k : ℕ, ‖Multiplicative.toAdd (segNeg (fun e => Multiplicative.ofAdd (A e)) p i k)‖ ≤ k * rA
  | 0 => by simp [segNeg]
  | k + 1 => by
    simp only [segNeg, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    calc _ ≤ _ := add_le_add (norm_segNeg A rA hA p i k) (hA _)
      _ = ((k + 1 : ℕ) : ℝ) * rA := by push_cast; ring

theorem norm_segProd (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (p : Pt ℤ) (i : Dir)
    (t : ℤ) : ‖Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) p i t)‖ ≤
      |t| * rA := by
  unfold segProd
  split_ifs with h
  · have := norm_segPos A rA hA p i t.toNat
    rwa [show ((t.toNat : ℕ) : ℝ) = |(t : ℝ)| by
      rw [abs_of_nonneg (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg h,
      ← Int.cast_abs] at this
  · have := norm_segNeg A rA hA p i (-t).toNat
    rwa [show (((-t).toNat : ℕ) : ℝ) = |(t : ℝ)| by
      rw [abs_of_neg (by exact_mod_cast not_le.1 h)]
      exact_mod_cast Int.toNat_of_nonneg (by omega),
      ← Int.cast_abs] at this

theorem abs_le_pdist (x : Pt ℤ) (α : Dir) : |x α| ≤ (pdist x 0 : ℝ) := by
  have h := inCube_pdist x α
  simp only [Pi.zero_apply, sub_zero] at h
  exact_mod_cast h

theorem norm_phiA (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (x : Pt ℤ) :
    ‖phiA A x‖ ≤ 4 * (pdist x 0 : ℝ) * rA := by
  have h0 : 0 ≤ rA := (norm_nonneg _).trans (hA (0, 0))
  unfold phiA pathProd
  simp only [toAdd_mul]
  have h1 := norm_segProd A rA hA (pathPt 0 x 0) 0 (x 0)
  have h2 := norm_segProd A rA hA (pathPt 0 x 1) 1 (x 1)
  have h3 := norm_segProd A rA hA (pathPt 0 x 2) 2 (x 2)
  have h4 := norm_segProd A rA hA (pathPt 0 x 3) 3 (x 3)
  rw [Int.cast_abs] at h1 h2 h3 h4
  have e1 : |(x 0 : ℝ)| ≤ pdist x 0 := by exact_mod_cast abs_le_pdist x 0
  have e2 : |(x 1 : ℝ)| ≤ pdist x 0 := by exact_mod_cast abs_le_pdist x 1
  have e3 : |(x 2 : ℝ)| ≤ pdist x 0 := by exact_mod_cast abs_le_pdist x 2
  have e4 : |(x 3 : ℝ)| ≤ pdist x 0 := by exact_mod_cast abs_le_pdist x 3
  have n3 := norm_add_le (Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 0) 0 (x 0)) +
      Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 1) 1 (x 1)) +
      Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 2) 2 (x 2)))
    (Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 3) 3 (x 3)))
  have n2 := norm_add_le (Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 0) 0 (x 0)) +
      Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 1) 1 (x 1)))
    (Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 2) 2 (x 2)))
  have n1 := norm_add_le (Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 0) 0 (x 0)))
    (Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) (pathPt 0 x 1) 1 (x 1)))
  nlinarith [mul_le_mul_of_nonneg_right e1 h0, mul_le_mul_of_nonneg_right e2 h0,
    mul_le_mul_of_nonneg_right e3 h0, mul_le_mul_of_nonneg_right e4 h0]

theorem W0_eq_add_grad (A : Field ℤ (Lie N)) : W0 A = A + grad (fun x => -phiA A x) := by
  rw [W0_eq]
  funext e
  simp [grad, sub_eq_add_neg]
  abel

/-- Step 2 of the note (note:1802): `P(𝒲_0(A)) = P(A)`, and the series of `P(𝒲_0(A))` converge
absolutely. -/
theorem eval_W0 (hG : GradInv.Stmt N) {ν : ℝ} (hν : 0 < ν) {d : ℕ} (P : Poly N d)
    (hP : P.wnorm ν ≠ ⊤) (hV : P.VanishesOnGrad) (A : Field ℤ (Lie N)) (rA : ℝ)
    (hA : ∀ e, ‖A e‖ ≤ rA) : P.AbsConv (W0 A) ∧ P.eval (W0 A) = P.eval A := by
  have h0 : 0 ≤ rA := (norm_nonneg _).trans (hA (0, 0))
  have hg : GrowsPoly A := ⟨rA, 0, fun e => by simpa using hA e⟩
  have hgp : GrowsPolyPt (fun x => -phiA A x) := ⟨4 * rA, 1, fun x => by
    rw [norm_neg]
    refine (norm_phiA A rA hA x).trans ?_
    have : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
    nlinarith⟩
  have := (hG d ν hν P hP A hg).2 hV _ hgp
  rw [← W0_eq_add_grad] at this
  exact this

end YMFlow.M1.TreePoly

end
