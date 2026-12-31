module

public import YMFlow.M2.Proofs.PolyBridge.BoundMG
import YMFlow.Lib.Poly.PC1

/-!
# x.polybridge, helper: the derivative of a vertex kernel at a fixed slot

If `kernANorm pos c F ≤ C₁` (the norm with one slot fixed, weight `e^{c diam}`), then for `0 ≤ r ≤ c`
`Σ_{s₂} e^{r spread_y(s₂)} |Sym F((y,α), s₂)| ≤ C₁`: each permuted tuple has the slot `y` at a fixed place and its
spread from `y` is at most its diameter.
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co R : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] [CommRing R]
  [CoordAbs R] {pos : Fi ⊕ Co → Pt R}

theorem real_le_of_kernANorm {c C₁ : ℝ} (hC₁ : 0 ≤ C₁) {m : ℕ} {F : MKern Fi Co N m}
    (hF : kernANorm pos c F ≤ ENNReal.ofReal C₁) (x : Fi ⊕ Co) (i : Fin m) :
    ∑ es : {es : Fin m → Fi ⊕ Co // es i = x}, ∑ α : Fin m → LieIdx N,
      Real.exp (c * posDiam pos es.1) * |F (fun k => (es.1 k, α k))| ≤ C₁ := by
  have h1 : (∑' es : {es : Fin m → Fi ⊕ Co // es i = x}, ENNReal.ofReal (Real.exp (c * posDiam pos es.1)) *
      ∑ α : Fin m → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ENNReal)) ≤ kernANorm pos c F := by
    unfold kernANorm
    exact le_iSup₂ (f := fun x i => ∑' es : {es : Fin m → Fi ⊕ Co // es i = x},
      ENNReal.ofReal (Real.exp (c * posDiam pos es.1)) *
        ∑ α : Fin m → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ENNReal)) x i
  have e : (∑' es : {es : Fin m → Fi ⊕ Co // es i = x}, ENNReal.ofReal (Real.exp (c * posDiam pos es.1)) *
      ∑ α : Fin m → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ENNReal)) =
      ENNReal.ofReal (∑ es : {es : Fin m → Fi ⊕ Co // es i = x}, ∑ α : Fin m → LieIdx N,
        Real.exp (c * posDiam pos es.1) * |F (fun k => (es.1 k, α k))|) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)]
    refine Finset.sum_congr rfl fun es _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.norm_eq_abs, ofReal_norm]
    rfl
  rw [e] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hC₁).1 (h1.trans hF)

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem spread_le_posDiam {n : ℕ} (y : Fi ⊕ Co) (α : LieIdx N) (s₂ : Fin n → MSlot Fi Co N)
    (π : Equiv.Perm (Fin (n + 1))) :
    spread pos y s₂ ≤ posDiam pos (fun k => ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) (π k)).1) := by
  unfold spread posDiam
  refine Finset.sup_le fun j _ => ?_
  have h := Finset.le_sup (f := fun st : Fin (n + 1) × Fin (n + 1) =>
    pdist (pos ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) (π st.1)).1)
      (pos ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) (π st.2)).1)) (mem_univ (π.symm 0, π.symm j.succ))
  simpa using h

theorem sum_perm_le {r c C₁ : ℝ} (hr : 0 ≤ r) (hrc : r ≤ c) (hC₁ : 0 ≤ C₁) {n : ℕ} {F : MKern Fi Co N (n + 1)}
    (hF : kernANorm pos c F ≤ ENNReal.ofReal C₁) (y : Fi ⊕ Co) (α : LieIdx N) (π : Equiv.Perm (Fin (n + 1))) :
    ∑ s₂ : Fin n → MSlot Fi Co N, Real.exp (r * (spread pos y s₂ : ℕ)) *
      |F ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) ∘ π)| ≤ C₁ := by
  set i0 : Fin (n + 1) := π.symm 0 with hi0
  let φ : (Fin n → MSlot Fi Co N) → {es : Fin (n + 1) → Fi ⊕ Co // es i0 = y} × (Fin (n + 1) → LieIdx N) :=
    fun s₂ => (⟨fun k => ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) (π k)).1, by simp [hi0]⟩,
      fun k => ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) (π k)).2)
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := congrArg (fun z => z.1.1) h
    have h2 := congrArg (fun z => z.2) h
    simp only [φ] at h1 h2
    funext j
    have a1 := congrFun h1 (π.symm j.succ)
    have a2 := congrFun h2 (π.symm j.succ)
    simp only [Equiv.apply_symm_apply, Fin.cons_succ] at a1 a2
    exact Prod.ext a1 a2
  set g : {es : Fin (n + 1) → Fi ⊕ Co // es i0 = y} × (Fin (n + 1) → LieIdx N) → ℝ :=
    fun z => Real.exp (c * posDiam pos z.1.1) * |F (fun k => (z.1.1 k, z.2 k))| with hg
  calc ∑ s₂ : Fin n → MSlot Fi Co N, Real.exp (r * (spread pos y s₂ : ℕ)) *
        |F ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) ∘ π)|
      ≤ ∑ s₂ : Fin n → MSlot Fi Co N, g (φ s₂) := by
        refine Finset.sum_le_sum fun s₂ _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine Real.exp_le_exp.2 ?_
        have h1 : ((spread pos y s₂ : ℕ) : ℝ) ≤ posDiam pos (φ s₂).1.1 := by
          exact_mod_cast spread_le_posDiam y α s₂ π
        have h2 : (0 : ℝ) ≤ (spread pos y s₂ : ℕ) := Nat.cast_nonneg _
        nlinarith
    _ ≤ ∑ z, g z := Lib.Poly.sum_inj_le hφ fun z => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    _ ≤ C₁ := by
        rw [Fintype.sum_prod_type]
        exact real_le_of_kernANorm hC₁ hF y i0

theorem sum_sym_le {r c C₁ : ℝ} (hr : 0 ≤ r) (hrc : r ≤ c) (hC₁ : 0 ≤ C₁) {n : ℕ} {F : MKern Fi Co N (n + 1)}
    (hF : kernANorm pos c F ≤ ENNReal.ofReal C₁) (y : Fi ⊕ Co) (α : LieIdx N) :
    ∑ s₂ : Fin n → MSlot Fi Co N, Real.exp (r * (spread pos y s₂ : ℕ)) *
      |MKern.sym F (Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N)| ≤ C₁ := by
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  calc ∑ s₂ : Fin n → MSlot Fi Co N, Real.exp (r * (spread pos y s₂ : ℕ)) *
        |MKern.sym F (Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N)|
      ≤ ∑ s₂ : Fin n → MSlot Fi Co N, Real.exp (r * (spread pos y s₂ : ℕ)) *
          (((n + 1).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)),
            |F ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) ∘ π)|) := by
        refine Finset.sum_le_sum fun s₂ _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [MKern.sym, abs_mul, abs_of_pos (inv_pos.2 hf)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hf).le
    _ = ((n + 1).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)), ∑ s₂ : Fin n → MSlot Fi Co N,
          Real.exp (r * (spread pos y s₂ : ℕ)) * |F ((Fin.cons (y, α) s₂ : Fin (n + 1) → MSlot Fi Co N) ∘ π)| := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s₂ _ => by ring
    _ ≤ ((n + 1).factorial : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin (n + 1)), C₁ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => sum_perm_le hr hrc hC₁ hF y α π)
          (inv_pos.2 hf).le
    _ = C₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp

theorem sum_dfine_le {r c C₁ : ℝ} (hr : 0 ≤ r) (hrc : r ≤ c) (hC₁ : 0 ≤ C₁) (Y : MFam Fi Co N) (n : ℕ)
    (hY : kernANorm pos c (Y (n + 1)) ≤ ENNReal.ofReal C₁) (y : Fi) (α : LieIdx N) :
    ∑ s₂ : Fin n → MSlot Fi Co N, Real.exp (r * (spread pos (Sum.inl y) s₂ : ℕ)) * |MFam.dfine Y y α n s₂| ≤
      (n + 1) * C₁ := by
  have e : ∀ s₂ : Fin n → MSlot Fi Co N, |MFam.dfine Y y α n s₂| =
      (n + 1) * |MKern.sym (Y (n + 1)) (Fin.cons (Sum.inl y, α) s₂ : Fin (n + 1) → MSlot Fi Co N)| := fun s₂ => by
    rw [MFam.dfine, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  simp only [e, mul_left_comm _ ((n : ℝ) + 1), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sym_le hr hrc hC₁ hY _ α) (by positivity)

end YMFlow.M2.Proofs.PolyBridge
