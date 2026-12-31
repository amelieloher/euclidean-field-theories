module

public import YMFlow.M1.Proofs.Kcompare.Wfar
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.PJ2
import YMFlow.Lib.Taylor.Taylor03

/-!
# Kcompare, helper: the second derivative along a segment from the flat field (Step 3(d))

`mvt_flat`: if the third derivatives satisfy `Σ_{e₂,e₃} |∂_{e₁}∂_{e₂}∂_{e₃}φ| ≤ C_c` in unit
directions at every field, then `|D²φ(A)[u₁,u₂] - D²φ(0)[u₁,u₂]| ≤ (N²-1) r C_c` for `|A_e| ≤ r`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Ray

variable {N : ℕ}

/-- The third derivative with a field in the last slot. -/
theorem third_last_bound {L : ℕ+} (φ : Field (Torus L) (Lie N) → ℝ) (hφ : ContDiff ℝ 3 φ) (Cc : ℝ)
    (h3 : ∀ (y : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (Xs : Fin 3 → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus L),
        |dirDeriv φ y (Fin.cons e₁ es : Fin 3 → Link (Torus L)) Xs| ≤ Cc)
    (y A : Field (Torus L) (Lie N)) {r : ℝ} (hA : ∀ e, ‖A e‖ ≤ r) (e₁ e₂ : Link (Torus L))
    (X₁ X₂ : Lie N) (hX₁ : ‖X₁‖ ≤ 1) (hX₂ : ‖X₂‖ ≤ 1) :
    |iteratedFDeriv ℝ 3 φ y ![atLink e₁ X₁, atLink e₂ X₂, A]| ≤
      (Module.finrank ℝ (Lie N) : ℝ) * r * Cc := by
  classical
  set M := iteratedFDeriv ℝ 3 φ y
  let ℓ : Field (Torus L) (Lie N) →L[ℝ] ℝ :=
    M.toContinuousLinearMap ![atLink e₁ X₁, atLink e₂ X₂, 0] 2
  have hℓ : ∀ z, ℓ z = M ![atLink e₁ X₁, atLink e₂ X₂, z] := by
    intro z
    simp only [ℓ, ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  have hb : ∀ k, ‖lieBasis N k‖ = 1 := fun k => (lieBasis N).orthonormal.1 k
  have hr : 0 ≤ r := (norm_nonneg _).trans (hA e₁)
  rw [← hℓ, Lib.Misc.field_expand A, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p : Link (Torus L) × LieIdx N,
      |ℓ (inner ℝ (lieBasis N p.2) (A p.1) • atLink p.1 (lieBasis N p.2))| ≤
        r * |M ![atLink e₁ X₁, atLink e₂ X₂, atLink p.1 (lieBasis N p.2)]| := by
    intro p
    rw [map_smul, smul_eq_mul, abs_mul, hℓ]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hb, one_mul]; exact hA _
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
  -- for one basis vector, the sum over the links
  have hk : ∀ k : LieIdx N, ∑ e, |M ![atLink e₁ X₁, atLink e₂ X₂, atLink e (lieBasis N k)]| ≤ Cc := by
    intro k
    have hXs : ∀ i, ‖(![X₁, X₂, lieBasis N k] : Fin 3 → Lie N) i‖ ≤ 1 := by
      intro i; fin_cases i
      · exact hX₁
      · exact hX₂
      · exact (hb k).le
    refine le_trans ?_ (h3 y e₁ ![X₁, X₂, lieBasis N k] hXs)
    let ι : Link (Torus L) → (Fin 2 → Link (Torus L)) := fun e => ![e₂, e]
    have hinj : Function.Injective ι := by
      intro a b h
      have := congrFun h 1
      simpa [ι] using this
    have e1 : ∀ e, |M ![atLink e₁ X₁, atLink e₂ X₂, atLink e (lieBasis N k)]| =
        |dirDeriv φ y (Fin.cons e₁ (ι e) : Fin 3 → Link (Torus L)) ![X₁, X₂, lieBasis N k]| := by
      intro e
      rw [dirDeriv_eq_iter _ _ hφ.contDiffAt]
      congr 2
      funext i; fin_cases i <;> rfl
    simp_rw [e1]
    rw [← Finset.sum_image (f := fun es : Fin 2 → Link (Torus L) =>
      |dirDeriv φ y (Fin.cons e₁ es : Fin 3 → Link (Torus L)) ![X₁, X₂, lieBasis N k]|)
      (fun a _ b _ h => hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  calc r * ∑ k : LieIdx N, ∑ e, |M ![atLink e₁ X₁, atLink e₂ X₂, atLink e (lieBasis N k)]|
      ≤ r * ∑ _k : LieIdx N, Cc := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) hr
    _ = (Module.finrank ℝ (Lie N) : ℝ) * r * Cc := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The mean value bound** of Step 3(d). -/
theorem mvt_flat {L : ℕ+} (φ : Field (Torus L) (Lie N) → ℝ) (hφ : ContDiff ℝ 3 φ) (Cc : ℝ)
    (h3 : ∀ (y : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (Xs : Fin 3 → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus L),
        |dirDeriv φ y (Fin.cons e₁ es : Fin 3 → Link (Torus L)) Xs| ≤ Cc)
    (A : Field (Torus L) (Lie N)) {r : ℝ} (hA : ∀ e, ‖A e‖ ≤ r) (e₁ e₂ : Link (Torus L))
    (X₁ X₂ : Lie N) (hX₁ : ‖X₁‖ ≤ 1) (hX₂ : ‖X₂‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 φ A ![atLink e₁ X₁, atLink e₂ X₂] -
      iteratedFDeriv ℝ 2 φ 0 ![atLink e₁ X₁, atLink e₂ X₂]| ≤
      (Module.finrank ℝ (Lie N) : ℝ) * r * Cc := by
  set g : ℝ → ℝ := fun t => iteratedFDeriv ℝ 2 φ (t • A) ![atLink e₁ X₁, atLink e₂ X₂]
  have hg : ∀ t, HasDerivAt g (iteratedFDeriv ℝ 3 φ (t • A) ![atLink e₁ X₁, atLink e₂ X₂, A]) t := by
    intro t
    have := Lib.Taylor.hasDerivAt_iter hφ 2 (by norm_num) A ![atLink e₁ X₁, atLink e₂ X₂] t
    have e1 : (Fin.cons A ![atLink e₁ X₁, atLink e₂ X₂] : Fin 3 → Field (Torus L) (Lie N)) =
        ![A, atLink e₁ X₁, atLink e₂ X₂] := by
      funext i; fin_cases i <;> rfl
    rw [e1, ← Lib.Misc.iter3_rot hφ _ (atLink e₁ X₁) (atLink e₂ X₂) A] at this
    exact this
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g _ (zero_lt_one' ℝ)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have h1 : g 1 = iteratedFDeriv ℝ 2 φ A ![atLink e₁ X₁, atLink e₂ X₂] := by simp [g]
  have h0 : g 0 = iteratedFDeriv ℝ 2 φ 0 ![atLink e₁ X₁, atLink e₂ X₂] := by simp [g]
  rw [← h1, ← h0]
  have : g 1 - g 0 = iteratedFDeriv ℝ 3 φ (c • A) ![atLink e₁ X₁, atLink e₂ X₂, A] := by
    rw [hc]; ring
  rw [this]
  exact third_last_bound φ hφ Cc h3 (c • A) A hA e₁ e₂ X₁ X₂ hX₁ hX₂

end YMFlow.M1.Kcompare
