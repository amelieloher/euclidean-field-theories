module

public import Mathlib.Analysis.Normed.Group.Basic
public import YMFlow.M1.Defs.Gauge
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.LatticeSym.LatticeSym04
import YMFlow.Lib.Misc.Misc01

/-!
# YMFlow.Lib.LatticeSym.XU1

Library subject `LatticeSym`: bounds along lattice paths with the same type in two M2 proofs, or in an M1 and an M2
proof, copied here unchanged except for their namespace (and `private` dropped). Sources:

- `path_bound`: `YMFlow.M2.Proofs.Halving` (`Arith.lean`, this text, for any seminormed group) and `YMFlow.M2.Proofs.ThirdGauge`
  (`Path.lean`, for `Lie N`); also `YMFlow.M1.Proofs.Mean` (`Path.lean`)
- `norm_segPos`, `norm_segNeg`, `norm_segProd`, `norm_phiA`, `W0_eq_add_grad`: `YMFlow.M1.Proofs.TreePoly` (`Grad.lean`) and
  `YMFlow.M2.Proofs.TreePolyN` (`GradB.lean`, this text)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow Finset

variable {N : ℕ}

/-- **The path bound**: `|φ(y) - φ(x)| ≤ (Σ_k |y_k - x_k|) G` if `|∇φ| ≤ G` on the links with base
point within `|x - y|` of `x`. -/
theorem path_bound {M : Type} [SeminormedAddCommGroup M] (φ : Pt ℤ → M) (x : Pt ℤ) {G : ℝ} (hG0 : 0 ≤ G) :
    ∀ (n : ℕ) (y : Pt ℤ), (∑ k, (x k - y k).natAbs) = n →
      (∀ (z : Pt ℤ) (i : Dir), pdist x z ≤ pdist x y → ‖grad φ (z, i)‖ ≤ G) →
        ‖φ y - φ x‖ ≤ n * G
  | 0, y, hn, _ => by
    have : y = x := funext fun k => by
      have h := (Finset.sum_eq_zero_iff.1 hn) k (Finset.mem_univ k)
      omega
    subst this; simp
  | n + 1, y, hn, hG => by
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      push Not at h
      have : ∑ k, (x k - y k).natAbs = 0 := Finset.sum_eq_zero fun k _ => by rw [h k]; simp
      omega
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · -- step up: `y' = y + e_i`
      set y' := y + unit i
      have hk : ∀ k, (x k - y' k).natAbs = if k = i then (x k - y k).natAbs - 1 else (x k - y k).natAbs := by
        intro k
        simp only [y', Pi.add_apply, Lib.Misc.unit_apply]
        split_ifs with h
        · subst h; omega
        · simp
      have hd : pdist x y' ≤ pdist x y := Lib.LatticeSym.pdist_le_of_ThirdGauge fun k => by rw [hk k]; split_ifs <;> omega
      have hsum : ∑ k, (x k - y' k).natAbs = n := by
        simp_rw [hk]
        have h1 : 1 ≤ (x i - y i).natAbs := by omega
        rw [Fin.sum_univ_four] at hn ⊢
        fin_cases i <;> simp at h1 ⊢ <;> omega
      have ih := path_bound φ x hG0 n y' hsum fun z j hz => hG z j (hz.trans hd)
      have hgrad : φ y - φ y' = -grad φ (y, i) := by
        simp [grad, Link.tgt, y']
      calc ‖φ y - φ x‖ = ‖(φ y - φ y') + (φ y' - φ x)‖ := by abel_nf
        _ ≤ ‖φ y - φ y'‖ + ‖φ y' - φ x‖ := norm_add_le _ _
        _ ≤ G + n * G := by
          refine add_le_add ?_ ih
          rw [hgrad, norm_neg]; exact hG y i le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * G := by push_cast; ring
    · -- step down: `y' = y - e_i`
      set y' := y - unit i
      have hk : ∀ k, (x k - y' k).natAbs = if k = i then (x k - y k).natAbs - 1 else (x k - y k).natAbs := by
        intro k
        simp only [y', Pi.sub_apply, Lib.Misc.unit_apply]
        split_ifs with h
        · subst h; omega
        · simp
      have hd : pdist x y' ≤ pdist x y := Lib.LatticeSym.pdist_le_of_ThirdGauge fun k => by rw [hk k]; split_ifs <;> omega
      have hsum : ∑ k, (x k - y' k).natAbs = n := by
        simp_rw [hk]
        have h1 : 1 ≤ (x i - y i).natAbs := by omega
        rw [Fin.sum_univ_four] at hn ⊢
        fin_cases i <;> simp at h1 ⊢ <;> omega
      have ih := path_bound φ x hG0 n y' hsum fun z j hz => hG z j (hz.trans hd)
      have hgrad : φ y - φ y' = grad φ (y', i) := by
        simp [grad, Link.tgt, y']
      calc ‖φ y - φ x‖ = ‖(φ y - φ y') + (φ y' - φ x)‖ := by abel_nf
        _ ≤ ‖φ y - φ y'‖ + ‖φ y' - φ x‖ := norm_add_le _ _
        _ ≤ G + n * G := by
          refine add_le_add ?_ ih
          rw [hgrad]; exact hG y' i hd
        _ = ((n + 1 : ℕ) : ℝ) * G := by push_cast; ring

theorem norm_segPos (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (p : Pt ℤ)
    (i : Dir) : ∀ k : ℕ,
    ‖Multiplicative.toAdd (segPos (fun e => Multiplicative.ofAdd (A e)) p i k)‖ ≤ k * rA
  | 0 => by simp [segPos]
  | k + 1 => by
    simp only [segPos, toAdd_mul, toAdd_ofAdd]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ _ := add_le_add (norm_segPos A rA hA p i k) (hA _)
      _ = ((k + 1 : ℕ) : ℝ) * rA := by push_cast; ring

theorem norm_segNeg (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (p : Pt ℤ)
    (i : Dir) : ∀ k : ℕ,
    ‖Multiplicative.toAdd (segNeg (fun e => Multiplicative.ofAdd (A e)) p i k)‖ ≤ k * rA
  | 0 => by simp [segNeg]
  | k + 1 => by
    simp only [segNeg, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    calc _ ≤ _ := add_le_add (norm_segNeg A rA hA p i k) (hA _)
      _ = ((k + 1 : ℕ) : ℝ) * rA := by push_cast; ring

theorem norm_segProd (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (p : Pt ℤ)
    (i : Dir) (t : ℤ) :
    ‖Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (A e)) p i t)‖ ≤ |(t : ℝ)| * rA := by
  unfold segProd
  split_ifs with h
  · have := norm_segPos A rA hA p i t.toNat
    rwa [show ((t.toNat : ℕ) : ℝ) = |(t : ℝ)| by
      rw [abs_of_nonneg (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg h] at this
  · have := norm_segNeg A rA hA p i (-t).toNat
    rwa [show (((-t).toNat : ℕ) : ℝ) = |(t : ℝ)| by
      rw [abs_of_neg (by exact_mod_cast not_le.1 h)]
      exact_mod_cast Int.toNat_of_nonneg (by omega)] at this

theorem norm_phiA (A : Field ℤ (Lie N)) (rA : ℝ) (hA : ∀ e, ‖A e‖ ≤ rA) (x : Pt ℤ) :
    ‖phiA A x‖ ≤ 4 * (pdist x 0 : ℝ) * rA := by
  have h0 : 0 ≤ rA := (norm_nonneg _).trans (hA (0, 0))
  unfold phiA pathProd
  simp only [toAdd_mul]
  set U := fun e => Multiplicative.ofAdd (A e)
  have h1 := norm_segProd A rA hA (pathPt 0 x 0) 0 (x 0)
  have h2 := norm_segProd A rA hA (pathPt 0 x 1) 1 (x 1)
  have h3 := norm_segProd A rA hA (pathPt 0 x 2) 2 (x 2)
  have h4 := norm_segProd A rA hA (pathPt 0 x 3) 3 (x 3)
  have e1 := Lib.LatticeSym.abs_le_pdist x 0
  have e2 := Lib.LatticeSym.abs_le_pdist x 1
  have e3 := Lib.LatticeSym.abs_le_pdist x 2
  have e4 := Lib.LatticeSym.abs_le_pdist x 3
  have n3 := norm_add_le (Multiplicative.toAdd (segProd U (pathPt 0 x 0) 0 (x 0)) +
      Multiplicative.toAdd (segProd U (pathPt 0 x 1) 1 (x 1)) +
      Multiplicative.toAdd (segProd U (pathPt 0 x 2) 2 (x 2)))
    (Multiplicative.toAdd (segProd U (pathPt 0 x 3) 3 (x 3)))
  have n2 := norm_add_le (Multiplicative.toAdd (segProd U (pathPt 0 x 0) 0 (x 0)) +
      Multiplicative.toAdd (segProd U (pathPt 0 x 1) 1 (x 1)))
    (Multiplicative.toAdd (segProd U (pathPt 0 x 2) 2 (x 2)))
  have n1 := norm_add_le (Multiplicative.toAdd (segProd U (pathPt 0 x 0) 0 (x 0)))
    (Multiplicative.toAdd (segProd U (pathPt 0 x 1) 1 (x 1)))
  nlinarith [mul_le_mul_of_nonneg_right e1 h0, mul_le_mul_of_nonneg_right e2 h0,
    mul_le_mul_of_nonneg_right e3 h0, mul_le_mul_of_nonneg_right e4 h0]

theorem W0_eq_add_grad (A : Field ℤ (Lie N)) : W0 A = A + grad (fun x => -phiA A x) := by
  rw [W0_eq]
  funext e
  simp [grad, sub_eq_add_neg]
  abel

end YMFlow.Lib.LatticeSym
