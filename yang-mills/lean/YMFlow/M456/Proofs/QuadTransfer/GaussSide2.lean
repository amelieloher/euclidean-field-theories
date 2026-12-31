module

public import YMFlow.M456.Proofs.QuadTransfer.GaussSide
import YMFlow.Lib.Misc.Misc01

/-!
# l.quadtransfer: the terms of (e.gaussianenergy) on the box

`𝔣A = f_p ⊗ γ_p` (`lmatApply_flat`), `⟨𝔣A, 𝔮A⟩`, `⟨𝔮A, K𝔮A⟩` and `‖𝔮‖²_HS` as finite sums over `boxLinks R`, and
`𝔣°(A) = ½(Σ_a γ_{p,a}² - c)` with a constant `c` (`centredQuad_flat`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow

variable {N : ℕ}

theorem plaqWithin_p0 {R : ℕ} (hR : 1 ≤ R) : PlaqWithin (InCube 0 R) (plaqJ 0) := by
  have hx : (((0 : ℕ) : ℤ) • (unit 3 : Pt ℤ)) = 0 := by simp
  have hp : plaqJ 0 = ((0 : Pt ℤ), plane12) := by
    unfold plaqJ; rw [hx]
  rw [hp]
  have hv : ∀ s t : ℤ, (s = 0 ∨ s = 1) → (t = 0 ∨ t = 1) →
      InCube 0 R ((0 : Pt ℤ) + s • unit 0 + t • unit 1) := by
    intro s t hs ht a
    have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> fin_cases a <;> simp [Lib.Misc.unit_apply] <;> omega
  refine YMFlow.Lib.LatticeSym.plaqWithin_of (by decide) ?_ ?_ ?_ ?_
  · simpa using hv 0 0 (Or.inl rfl) (Or.inl rfl)
  · simpa using hv 1 0 (Or.inr rfl) (Or.inl rfl)
  · simpa using hv 0 1 (Or.inl rfl) (Or.inr rfl)
  · simpa using hv 1 1 (Or.inr rfl) (Or.inr rfl)

/-- **`𝔣A`.** -/
theorem lmatApply_flat {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (A : Field ℤ (Lie N))
    (x : Link ℤ × LieIdx N) : lmatApply (flatHess p) A x = curlTest p x.1 * gv p x.2 A := by
  rw [lmatApply, tsum_box (R := R) (fun y => flatHess p x y * coordOf A y) fun y hy => by
    simp only [flatHess]; split_ifs <;> simp [curlTest_eq_zero hp hy], gv_eq hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [flatHess]
  rw [Finset.sum_eq_single x.2 (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  ring

theorem vecInner_flat {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (A : Field ℤ (Lie N))
    (v : Link ℤ × LieIdx N → ℝ) :
    vecInner (lmatApply (flatHess p) A) v = ∑ e ∈ boxLinks R, ∑ a, curlTest p e * gv p a A * v (e, a) := by
  rw [vecInner, tsum_box (R := R) (fun x => lmatApply (flatHess p) A x * v x) fun y hy => by
    rw [lmatApply_flat hp, curlTest_eq_zero hp hy, zero_mul, zero_mul]]
  simp only [lmatApply_flat hp]

/-- **`‖𝔮‖²_HS` on the box.** -/
theorem hsNorm_sq {R : ℕ} {q : LMat N} (hq : q.SupportedIn R) :
    (q.hsNorm.toReal) ^ 2 = ∑ e ∈ boxLinks R, ∑ a, ∑ e' ∈ boxLinks R, ∑ b, q (e, a) (e', b) ^ 2 := by
  set S := (boxLinks R ×ˢ (Finset.univ : Finset (LieIdx N))) ×ˢ (boxLinks R ×ˢ (Finset.univ : Finset (LieIdx N)))
  have hsupp : ∀ xy ∉ S, ‖q xy.1 xy.2‖ₑ ^ (2 : ℝ) = 0 := by
    intro xy hxy
    have : q xy.1 xy.2 = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := hq _ _ h
      exact hxy (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨mem_boxLinks.2 h1, Finset.mem_univ _⟩,
        Finset.mem_product.2 ⟨mem_boxLinks.2 h2, Finset.mem_univ _⟩⟩)
    rw [this]; simp
  have hT : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ‖q xy.1 xy.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∑ xy ∈ S, q xy.1 xy.2 ^ 2) := by
    rw [tsum_eq_sum hsupp, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h0 : 0 ≤ ∑ xy ∈ S, q xy.1 xy.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [LMat.hsNorm, hT, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h0, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]

/-- **`𝔣°(A) = ½(Σ_a γ_{p,a}² - c)`.** -/
theorem centredQuad_flat {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (Cov : Kern)
    (A : Field ℤ (Lie N)) :
    centredQuad (flatHess p) Cov A = (∑ a, gv p a A ^ 2 -
      ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), flatHess p xy.1 xy.2 * scalarCov Cov xy.2 xy.1) / 2 := by
  rw [centredQuad]
  congr 2
  rw [tsum_eq_sum (s := (boxLinks R ×ˢ Finset.univ) ×ˢ (boxLinks R ×ˢ Finset.univ)) fun xy hxy => ?_]
  · rw [Finset.sum_product]
    have h1 : ∀ x ∈ boxLinks R ×ˢ (Finset.univ : Finset (LieIdx N)),
        ∑ y ∈ boxLinks R ×ˢ (Finset.univ : Finset (LieIdx N)), coordOf A x * flatHess p x y * coordOf A y =
        coordOf A x * curlTest p x.1 * gv p x.2 A := by
      intro x _
      rw [Finset.sum_product, gv_eq hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single x.2 (fun b _ hb => by simp [flatHess, Ne.symm hb])
        (fun h => absurd (Finset.mem_univ x.2) h)]
      simp only [flatHess, if_true]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hg := gv_eq hp a A
    dsimp only
    rw [← Finset.sum_mul, sq]
    congr 1
    rw [hg]
    exact Finset.sum_congr rfl fun e _ => by ring
  · simp only [Finset.mem_product, Finset.mem_univ, and_true, not_and_or] at hxy
    simp only [flatHess]
    split_ifs
    · rcases hxy with h | h
      · rw [curlTest_eq_zero hp (fun hb => h (mem_boxLinks.2 hb))]; ring
      · rw [curlTest_eq_zero hp (fun hb => h (mem_boxLinks.2 hb))]; ring
    · ring

end YMFlow.M456.Proofs.QuadTransfer
