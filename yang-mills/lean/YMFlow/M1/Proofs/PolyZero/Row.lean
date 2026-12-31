module

public import YMFlow.M1.Proofs.PolyZero.Calc
public import YMFlow.M1.Statements.Compare

/-!
# PolyZero, helper: the real components of the interpolated gradient

`f^{ea} = ⟨X_a, f_{[e]}⟩` satisfies the hypotheses of Statement 6.10 (`Byparts.FunHyp`) when `f_{[e]}`
has the properties given by Statement 6.13, and `interpDiv` is the sum over `a` of the derivatives of
`f^{ea}` in the direction `X_a`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))

/-- The row function `f^{ea}(A, B) = ⟨X_a, f_{[e]}(A, B)⟩`. -/
def rowFn (G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (e : Link (Torus (F.side m))) (a : LieIdx N) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  inner ℝ (lieBasis N a) (F.interpGrad m hm1 G e A B)

/-- The properties of Statement 6.13 of the interpolated gradient `f_{[e]}` which the proof uses. -/
structure RowGood (D : ℝ)
    (G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (Fb : Link (Torus (F.side m)) → ℝ) : Prop where
  hyp : InterpHyp F m G
  meas : ∀ e, ¬ inTreeT K.b e →
    Measurable (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      F.interpGrad m hm1 G e p.1 p.2)
  smooth : ∀ e, ¬ inTreeT K.b e → ∀ B,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => F.interpGrad m hm1 G e A B)
  bound : ∀ e, ¬ inTreeT K.b e → ∀ (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)),
    (∀ e'', inTreeT K.b e'' → A e'' = 0) →
    (∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
    (∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
    ‖F.interpGrad m hm1 G e A B‖ ≤ Fb e ∧
    ∀ e', ¬ inTreeT K.b e' →
      DifferentiableAt ℝ (fun X : Lie N => F.interpGrad m hm1 G e (A + atLink e' X) B) 0 ∧
      ‖fderiv ℝ (fun X : Lie N => F.interpGrad m hm1 G e (A + atLink e' X) B) 0‖ ≤ Fb e

variable {F m hm1} {D : ℝ}
  {G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
  {Fb : Link (Torus (F.side m)) → ℝ}

theorem RowGood.contDiff (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => rowFn F m hm1 G e a A B) :=
  contDiff_const.inner ℝ (h.smooth e he B)

theorem RowGood.measurable (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) :
    Measurable (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      rowFn F m hm1 G e a p.1 p.2) :=
  (innerSL ℝ (lieBasis N a)).continuous.measurable.comp (h.meas e he)

theorem RowGood.differentiable (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (A : Field (Torus (F.side m)) (Lie N)) :
    DifferentiableAt ℝ (fun A' => rowFn F m hm1 G e a A' B) A :=
  ((h.contDiff he a B).differentiable (by simp)) A

theorem contDiff_zeroTree {L : ℕ+} (b : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (zeroTree (N := N) b (L := L)) := by
  refine contDiff_pi.2 fun e => ?_
  by_cases h : inTreeT b e
  · simp only [zeroTree, h, if_true]; exact contDiff_const
  · simp only [zeroTree, h, if_false]; exact contDiff_apply ℝ (Lie N) e

theorem zeroTree_of_tree {L : ℕ+} (b : ℕ) {A : Field (Torus L) (Lie N)}
    (h : ∀ e, inTreeT b e → A e = 0) : zeroTree b A = A := by
  funext e
  by_cases he : inTreeT b e
  · simp [zeroTree, he, h e he]
  · simp [zeroTree, he]

theorem norm_inner_basis_le (a : LieIdx N) (v : Lie N) : ‖inner ℝ (lieBasis N a) v‖ ≤ ‖v‖ := by
  have := norm_inner_le_norm (𝕜 := ℝ) (lieBasis N a) v
  simpa using this

theorem RowGood.norm_rowFn_le (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hA0 : ∀ e'', inTreeT K.b e'' → A e'' = 0)
    (hA : ∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7))
    (hB : ∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) :
    |rowFn F m hm1 G e a A B| ≤ Fb e := by
  have := (h.bound e he A B hA0 hA hB).1
  have h2 := norm_inner_basis_le a (F.interpGrad m hm1 G e A B)
  rw [← Real.norm_eq_abs]
  exact h2.trans this

theorem RowGood.norm_fderiv_rowFn_le (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hA0 : ∀ e'', inTreeT K.b e'' → A e'' = 0)
    (hA : ∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7))
    (hB : ∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) {e' : Link (Torus (F.side m))}
    (he' : ¬ inTreeT K.b e') :
    ‖fderiv ℝ (fun X : Lie N => rowFn F m hm1 G e a (A + atLink e' X) B) 0‖ ≤ Fb e := by
  obtain ⟨hd, hn⟩ := (h.bound e he A B hA0 hA hB).2 e' he'
  have h1 : (fun X : Lie N => rowFn F m hm1 G e a (A + atLink e' X) B) =
      fun X => innerSL ℝ (lieBasis N a) (F.interpGrad m hm1 G e (A + atLink e' X) B) := by
    funext X; simp [rowFn]
  have h2 := ((innerSL ℝ (lieBasis N a)).hasFDerivAt
    (x := F.interpGrad m hm1 G e (A + atLink e' (0 : Lie N)) B)).comp (0 : Lie N) hd.hasFDerivAt
  have h3 : fderiv ℝ (fun X : Lie N =>
      innerSL ℝ (lieBasis N a) (F.interpGrad m hm1 G e (A + atLink e' X) B)) 0 =
      (innerSL ℝ (lieBasis N a)).comp (fderiv ℝ (fun X : Lie N =>
        F.interpGrad m hm1 G e (A + atLink e' X) B) 0) := h2.fderiv
  rw [h1, h3]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm, OrthonormalBasis.norm_eq_one, one_mul]
  exact hn

theorem RowGood.norm_coordGrad_le (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hA0 : ∀ e'', inTreeT K.b e'' → A e'' = 0)
    (hA : ∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7))
    (hB : ∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) {e' : Link (Torus (F.side m))}
    (he' : ¬ inTreeT K.b e') :
    ‖coordGrad (fun A' => rowFn F m hm1 G e a A' B) A e'‖ ≤ Fb e :=
  (YMFlow.M1.PolyZero.norm_coordGrad_le _ _ _).trans (h.norm_fderiv_rowFn_le he a A B hA0 hA hB he')

theorem RowGood.fb_nonneg (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (hlog : 0 < Real.log (F.βs m)) : 0 ≤ Fb e := by
  have hr : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg hlog.le _)
  have := (h.bound e he 0 0 (fun _ _ => rfl) (fun e'' => by simpa using hr)
    (fun f' => by simpa using hr)).1
  exact (norm_nonneg _).trans this

theorem RowGood.funHyp {c₁ : ℝ} {χ₀ : ℝ → ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)
    (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e)
    (hlog : 0 < Real.log (F.βs m)) (a : LieIdx N) :
    _root_.YMFlow.Byparts.FunHyp S (rowFn F m hm1 G e a) (Fb e) := by
  refine ⟨h.measurable he a, fun B => ?_, h.fb_nonneg he hlog, fun A B hA0 hA hB => ?_⟩
  · have := (h.contDiff he a B).comp (contDiff_zeroTree (N := N) K.b _)
    exact (this.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ _))
  · exact ⟨h.norm_rowFn_le he a A B hA0 hA hB, fun e' he' => h.norm_coordGrad_le he a A B hA0 hA hB he'⟩

variable (F m hm1 G) in
/-- The integrand of the row `(e, a)`: `f^{ea} ⟨X_a, (A - J^ΛB)_e⟩ - Σ_{e'} Γ^Λ(e,e') ∂_{e',X_a} f^{ea}`. -/
def hRow (e : Link (Torus (F.side m))) (a : LieIdx N) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  rowFn F m hm1 G e a A B * inner ℝ (lieBasis N a) (A e - F.JL m hm1 B e) -
    ∑ e' : FreeT K.b (F.side m), F.GammaL m hm1 e e'.1 *
      fderiv ℝ (fun A' => rowFn F m hm1 G e a A' B) A (atLink e'.1 (lieBasis N a))

theorem RowGood.interpDiv_eq (h : RowGood F m hm1 D G Fb) {e e' : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    interpDiv F m hm1 G e e' A B =
      ∑ a, fderiv ℝ (fun A' => rowFn F m hm1 G e a A' B) A (atLink e' (lieBasis N a)) := by
  unfold interpDiv
  refine Finset.sum_congr rfl fun a _ => ?_
  have hΦ : DifferentiableAt ℝ (fun A' => F.interpGrad m hm1 G e A' B) A :=
    ((h.smooth e he B).differentiable (by simp)) A
  have h1 := fderiv_atLink (fun A' => F.interpGrad m hm1 G e A' B) A e' hΦ
  have h2 : fderiv ℝ (fun X : Lie N => F.interpGrad m hm1 G e (A + atLink e' X) B) 0 =
      (fderiv ℝ (fun A' => F.interpGrad m hm1 G e A' B) A).comp
        (ContinuousLinearMap.single ℝ (fun _ : Link (Torus (F.side m)) => Lie N) e') := h1
  have h3 : fderiv ℝ (fun A' => rowFn F m hm1 G e a A' B) A =
      (innerSL ℝ (lieBasis N a)).comp (fderiv ℝ (fun A' => F.interpGrad m hm1 G e A' B) A) := by
    have := ((innerSL ℝ (lieBasis N a)).hasFDerivAt
      (x := F.interpGrad m hm1 G e A B)).comp A hΦ.hasFDerivAt
    exact this.fderiv
  rw [h2, h3]
  simp [atLink]

theorem sum_hRow (h : RowGood F m hm1 D G Fb) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hI : G A B - F.ZExp m hm1 G B =
        (∑ e : FreeT K.b (F.side m), inner ℝ ((A - F.JL m hm1 B) e.1) (F.interpGrad m hm1 G e.1 A B)) -
          ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m),
            F.GammaL m hm1 e.1 e'.1 * interpDiv F m hm1 G e.1 e'.1 A B) :
    ∑ e : FreeT K.b (F.side m), ∑ a, hRow F m hm1 G e.1 a A B = G A B - F.ZExp m hm1 G B := by
  rw [hI]
  unfold hRow
  simp only [Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    have key := (lieBasis N).sum_inner_mul_inner (F.interpGrad m hm1 G e.1 A B)
      ((A - F.JL m hm1 B) e.1)
    simp only [rowFn, Pi.sub_apply] at key ⊢
    calc ∑ a, inner ℝ (lieBasis N a) (F.interpGrad m hm1 G e.1 A B) *
          inner ℝ (lieBasis N a) (A e.1 - F.JL m hm1 B e.1)
        = ∑ a, inner ℝ (F.interpGrad m hm1 G e.1 A B) (lieBasis N a) *
          inner ℝ (lieBasis N a) (A e.1 - F.JL m hm1 B e.1) :=
          Finset.sum_congr rfl fun a _ => by rw [real_inner_comm]
      _ = _ := by rw [key, real_inner_comm]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [h.interpDiv_eq e.2 A B, Finset.mul_sum]

end YMFlow.M1.PolyZero
