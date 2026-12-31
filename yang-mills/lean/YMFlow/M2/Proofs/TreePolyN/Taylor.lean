module

public import YMFlow.M2.Proofs.TreePolyN.Words
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor11

/-!
# TreePolyN: Taylor kernels of functions which are polynomials on finitely supported fields

If `G(A) = Σ_{m ≤ M} Σ_{w ∈ Z^m} c_m(w) Π_j ⟪u_{α_j}, A_{e_j}⟫` whenever the coordinates of `A` vanish
off the finite set `Z` of slots (`PolyRep`), then the Taylor kernels of `G` are the symmetrisations
`(d!)⁻¹ Σ_σ c_d(z ∘ σ)` (`tk_kernel`), they give back `G` on finitely supported fields (`tk_eval`),
and their sums against `l` fields are the mixed derivatives of `t ↦ G(Σ_j t_j B_j)` (`tk_multi`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset

variable {N : ℕ}

/-- Precomposition with a permutation is a bijection of `Z^l`. -/
theorem sum_piFinset_perm {l : ℕ} (Z : Finset (Lib.Taylor.Slot N)) (σ : Equiv.Perm (Fin l))
    (g : (Fin l → Lib.Taylor.Slot N) → ℝ) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin l => Z), g (w ∘ σ) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin l => Z), g w := by
  classical
  refine Finset.sum_nbij' (fun w => w ∘ σ) (fun w => w ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Fintype.mem_piFinset, Function.comp_apply] at hw ⊢
    exact fun j => hw _
  · intro w hw
    simp only [Fintype.mem_piFinset, Function.comp_apply] at hw ⊢
    exact fun j => hw _
  · intro w _
    funext j
    simp
  · intro w _
    funext j
    simp
  · intro w _
    rfl

/-- The symmetrised coefficients against `l` fields. -/
theorem sym_sum {l : ℕ} (Z : Finset (Lib.Taylor.Slot N)) (c' : (Fin l → Lib.Taylor.Slot N) → ℝ)
    (B : Fin l → Field ℤ (Lie N)) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin l => Z),
        ((l.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin l), c' (s ∘ σ)) * ∏ i, Lib.Taylor.coord (B i) (s i) =
      (l.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin l), ∑ w ∈ Fintype.piFinset (fun _ : Fin l => Z),
        c' w * ∏ j, Lib.Taylor.coord (B (σ j)) (w j) := by
  classical
  have e1 : ∀ s : Fin l → Lib.Taylor.Slot N, ((l.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin l), c' (s ∘ σ)) *
      ∏ i, Lib.Taylor.coord (B i) (s i) =
      (l.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin l), c' (s ∘ σ) * ∏ i, Lib.Taylor.coord (B i) (s i) := by
    intro s
    rw [mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun s _ => e1 s, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← sum_piFinset_perm Z σ (fun w => c' w * ∏ j, Lib.Taylor.coord (B (σ j)) (w j))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => Lib.Taylor.coord (B i) (s i))]

/-- Sums of the Taylor kernels against `l` fields. -/
theorem tk_multi {G : Field ℤ (Lie N) → ℝ} {M : ℕ} {c : (m : ℕ) → (Fin m → Lib.Taylor.Slot N) → ℝ}
    (hG : Lib.Taylor.PolyRep G M c) {l : ℕ} (B : Fin l → Field ℤ (Lie N)) (Z : Finset (Lib.Taylor.Slot N))
    (hB : ∀ j, ∀ x ∉ Z, Lib.Taylor.coord (B j) x = 0) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin l => Z), taylorKernelZ G l s * ∏ i, Lib.Taylor.coord (B i) (s i) =
      (l.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ l (fun t : Fin l → ℝ => G (∑ j, t j • B j)) 0 (fun j => Pi.single j 1) := by
  classical
  rw [Lib.Taylor.tk_deriv hG B Z hB]
  simp only [Lib.Taylor.tk_kernel hG]
  split_ifs with hl
  · exact sym_sum Z (c l) B
  · simp

/-- The Taylor kernels give back `G` on finitely supported fields. -/
theorem tk_eval {G : Field ℤ (Lie N) → ℝ} {M : ℕ} {c : (m : ℕ) → (Fin m → Lib.Taylor.Slot N) → ℝ}
    (hG : Lib.Taylor.PolyRep G M c) (A : Field ℤ (Lie N)) (hA : {e | A e ≠ 0}.Finite) :
    ZPoly.eval (fun d => taylorKernelZ G d) A = G A := by
  classical
  set Z : Finset (Lib.Taylor.Slot N) := hA.toFinset ×ˢ (univ : Finset (LieIdx N)) with hZd
  have hZ : ∀ x ∉ Z, Lib.Taylor.coord A x = 0 := by
    intro x hx
    have : A x.1 = 0 := by
      by_contra h
      exact hx (by rw [hZd, mem_product]; exact ⟨hA.mem_toFinset.2 h, mem_univ _⟩)
    simp [Lib.Taylor.coord, this]
  rw [hG Z A hZ]
  unfold ZPoly.eval
  rw [tsum_eq_sum (s := range (M + 1))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [mem_range] at hd
    rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin d => Z))]
    · simp only [Lib.Taylor.tk_kernel hG, if_pos (show d ≤ M by omega)]
      change ∑ x ∈ Fintype.piFinset (fun _ => Z), ((d.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin d), c d (x ∘ σ)) * ∏ i, Lib.Taylor.coord A (x i) = _
      rw [sym_sum Z (c d) (fun _ => A), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    · intro s hs
      rw [Fintype.mem_piFinset] at hs
      push Not at hs
      obtain ⟨i, hi⟩ := hs
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) ?_)
      exact hZ _ hi
  · intro d hd
    rw [mem_range, not_lt] at hd
    simp [Lib.Taylor.tk_kernel hG, if_neg (show ¬ d ≤ M by omega)]

end YMFlow.M2.Proofs.TreePolyN
