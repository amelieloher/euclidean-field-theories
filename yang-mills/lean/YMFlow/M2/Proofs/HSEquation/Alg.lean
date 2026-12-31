module

public import YMFlow.M2.Proofs.HSEquation.Support
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Poly.PC2
import YMFlow.Lib.Taylor.Taylor28

/-!
# HSEquation, helper: the identity behind (e.hsequation)

For `e ∉ 𝒯` and a basis vector `t_a`, `h_{e,a}(A,B) = G(A,B)⟨t_a, f_{[e]}(A,B)⟩` (with `f_{[e]}` read through
`zeroTree`) and the integrand `v_{e,a}` of (e.byparts) for `h_{e,a}`:
`v_{e,a} = h_{e,a}(A-JB)_e - Σ_{e'} Γ(e,e')(∂_{e'}h_{e,a} - h_{e,a}∂_{e'}P)`. At the fields which vanish on the tree,
by the product rule `∂_{e'}h = ⟨t_a,f_{[e]}⟩∂_{e'}G + G ∂_{e'}⟨t_a,f_{[e]}⟩` and `Σ_a ⟨t_a,x⟩⟨t_a,y⟩ = ⟨x,y⟩`,
`Σ_{e,a} ⟨t_a, v_{e,a}⟩ = G(f - E) - 𝓜_G f + G 𝓜_P f` once (e.interpolation) gives `f - E`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open YMFlow

variable {N : ℕ} {b : ℕ} {Lf Lc : ℕ+}

theorem tree_add_atLink {A : Field (Torus Lf) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    {e' : Link (Torus Lf)} (he' : ¬ inTreeT b e') (X : Lie N) :
    ∀ e, inTreeT b e → (A + atLink e' X) e = 0 := by
  intro e he
  have hne : e ≠ e' := fun h => he' (h ▸ he)
  simp [atLink, hA e he, hne]

theorem zt_add_atLink {A : Field (Torus Lf) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    {e' : Link (Torus Lf)} (he' : ¬ inTreeT b e') (X : Lie N) :
    zeroTree b (A + atLink e' X) = A + atLink e' X :=
  Lib.Graphs.zeroTree_eq_self (tree_add_atLink hA he' X)

/-- A function of the fine field which is `C¹` through `zeroTree` is differentiable along a free link at
a field which vanishes on the tree, with the derivative of the function itself. -/
theorem hasFDerivAt_of_zt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Field (Torus Lf) (Lie N) → E} (hg : ContDiff ℝ 1 fun A => g (zeroTree b A))
    {A : Field (Torus Lf) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    {e' : Link (Torus Lf)} (he' : ¬ inTreeT b e') :
    HasFDerivAt (fun X => g (A + atLink e' X)) (fderiv ℝ (fun X => g (A + atLink e' X)) 0) 0 := by
  have e1 : (fun X => g (A + atLink e' X)) = fun X => g (zeroTree b (A + atLink e' X)) := by
    funext X; rw [zt_add_atLink hA he' X]
  have hd : DifferentiableAt ℝ (fun X => g (zeroTree b (A + atLink e' X))) 0 :=
    ((hg.comp (Lib.Taylor.contDiff_add_atLink A e')).differentiable one_ne_zero) 0
  rw [e1]
  exact hd.hasFDerivAt

variable (b) in
/-- `h_{e,a}(A,B) = G(A,B)⟨t_a, f_{[e]}(A,B)⟩`, `f_{[e]}` read through `zeroTree`. -/
def hfun (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f G : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (e : Link (Torus Lf)) (a : LieIdx N) :
    Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ :=
  fun A B => G A B * inner ℝ (lieBasis N a) (fBracket Γ J f e (zeroTree b A) B)

variable (b) in
/-- The integrand of (e.byparts) for `h_{e,a}`. -/
def vfun (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f G P : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (e : Link (Torus Lf)) (a : LieIdx N) :
    Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → Lie N := fun A B =>
  hfun b Γ J f G e a A B • (A e - applyJT J B e) -
    ∑ e' : FreeT b Lf, Γ e e'.1 • (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e'.1 -
      hfun b Γ J f G e a A B • coordGrad (fun A' => P A' B) A e'.1)

variable (b) in
/-- `w_e = Σ_a ⟨t_a, v_{e,a}⟩`. -/
def wfun (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f G P : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (e : Link (Torus Lf)) :
    Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ := fun A B =>
  ∑ a, inner ℝ (lieBasis N a) (vfun b Γ J f G P e a A B)

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {f G P : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}

/-- **The product rule for `h_{e,a}`.** -/
theorem inner_coordGrad_hfun {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) {e e' : Link (Torus Lf)} (he' : ¬ inTreeT b e') (a : LieIdx N)
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ContDiff ℝ 1 fun A => fBracket Γ J f e (zeroTree b A) B) (Y : Lie N) :
    inner ℝ (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e') Y =
      G A B * inner ℝ (lieBasis N a) (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0 Y) +
        inner ℝ (lieBasis N a) (fBracket Γ J f e A B) * inner ℝ (coordGrad (fun A' => G A' B) A e') Y := by
  have h1 := hasFDerivAt_of_zt (g := fun A => G A B) hG hA he'
  have h2 := hasFDerivAt_of_zt (g := fun A => fBracket Γ J f e A B) hf hA he'
  have h3 := ((innerSL ℝ (lieBasis N a)).hasFDerivAt).comp (0 : Lie N) h2
  have h4 : HasFDerivAt (fun X => G (A + atLink e' X) B *
      innerSL ℝ (lieBasis N a) (fBracket Γ J f e (A + atLink e' X) B))
      (G (A + atLink e' 0) B • (innerSL ℝ (lieBasis N a)).comp
          (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0) +
        innerSL ℝ (lieBasis N a) (fBracket Γ J f e (A + atLink e' 0) B) •
          fderiv ℝ (fun X => G (A + atLink e' X) B) 0) 0 := h1.mul h3
  have e1 : (fun X => hfun b Γ J f G e a (A + atLink e' X) B) =
      fun X => G (A + atLink e' X) B * innerSL ℝ (lieBasis N a) (fBracket Γ J f e (A + atLink e' X) B) := by
    funext X
    simp only [hfun, zt_add_atLink hA he' X, innerSL_apply_apply]
  have h0 : A + atLink e' (0 : Lie N) = A := by simp [atLink]
  rw [inner_coordGrad, e1, h4.fderiv, inner_coordGrad]
  simp only [h0, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]

/-- `Σ_a ⟨t_a, ∂_{e'}h_{e,a}⟩ = ⟨f_{[e]}, ∂_{e'}G⟩ + G Σ_a ⟨t_a, ∂_{e',t_a}f_{[e]}⟩`. -/
theorem sum_inner_coordGrad_hfun {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) {e e' : Link (Torus Lf)} (he' : ¬ inTreeT b e')
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ContDiff ℝ 1 fun A => fBracket Γ J f e (zeroTree b A) B) :
    ∑ a, inner ℝ (lieBasis N a) (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e') =
      inner ℝ (fBracket Γ J f e A B) (coordGrad (fun A' => G A' B) A e') +
        G A B * ∑ a, inner ℝ (lieBasis N a)
          (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0 (lieBasis N a)) := by
  have e1 : ∀ a, inner ℝ (lieBasis N a) (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e') =
      G A B * inner ℝ (lieBasis N a) (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0
        (lieBasis N a)) + inner ℝ (fBracket Γ J f e A B) (lieBasis N a) *
          inner ℝ (lieBasis N a) (coordGrad (fun A' => G A' B) A e') := fun a => by
    rw [real_inner_comm, inner_coordGrad_hfun B hA he' a hG hf, real_inner_comm (lieBasis N a)
      (fBracket Γ J f e A B), real_inner_comm (coordGrad (fun A' => G A' B) A e') (lieBasis N a)]
  simp_rw [e1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (lieBasis N).sum_inner_mul_inner]
  ring

/-- **`w_e` at a field which vanishes on the tree.** -/
theorem wfun_eq {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) (e : Link (Torus Lf))
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ContDiff ℝ 1 fun A => fBracket Γ J f e (zeroTree b A) B) :
    wfun b Γ J f G P e A B =
      G A B * inner ℝ (A e - applyJT J B e) (fBracket Γ J f e A B) -
        ∑ e' : FreeT b Lf, Γ e e'.1 * (inner ℝ (fBracket Γ J f e A B) (coordGrad (fun A' => G A' B) A e'.1) +
          G A B * ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e'.1 X) B) 0 (lieBasis N a)) -
          G A B * inner ℝ (fBracket Γ J f e A B) (coordGrad (fun A' => P A' B) A e'.1)) := by
  have hh : ∀ a, hfun b Γ J f G e a A B = G A B * inner ℝ (lieBasis N a) (fBracket Γ J f e A B) :=
    fun a => by simp only [hfun, Lib.Graphs.zeroTree_eq_self hA]
  have e1 : ∀ a, inner ℝ (lieBasis N a) (vfun b Γ J f G P e a A B) =
      G A B * (inner ℝ (fBracket Γ J f e A B) (lieBasis N a) * inner ℝ (lieBasis N a) (A e - applyJT J B e)) -
        ∑ e' : FreeT b Lf, Γ e e'.1 * (inner ℝ (lieBasis N a)
          (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e'.1) -
          G A B * (inner ℝ (fBracket Γ J f e A B) (lieBasis N a) *
            inner ℝ (lieBasis N a) (coordGrad (fun A' => P A' B) A e'.1))) := fun a => by
    simp only [vfun, inner_sub_right, inner_smul_right, inner_sum, hh a]
    rw [real_inner_comm (lieBasis N a) (fBracket Γ J f e A B)]
    ring_nf
  have e2 : ∀ e' : FreeT b Lf, ∑ a, Γ e e'.1 * (inner ℝ (lieBasis N a)
      (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e'.1) - G A B * (inner ℝ (fBracket Γ J f e A B)
        (lieBasis N a) * inner ℝ (lieBasis N a) (coordGrad (fun A' => P A' B) A e'.1))) =
      Γ e e'.1 * (inner ℝ (fBracket Γ J f e A B) (coordGrad (fun A' => G A' B) A e'.1) +
          G A B * ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e'.1 X) B) 0 (lieBasis N a)) -
          G A B * inner ℝ (fBracket Γ J f e A B) (coordGrad (fun A' => P A' B) A e'.1)) := fun e' => by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_inner_coordGrad_hfun B hA e'.2 hG hf,
      ← Finset.mul_sum, (lieBasis N).sum_inner_mul_inner]
  unfold wfun
  simp_rw [e1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (lieBasis N).sum_inner_mul_inner, Finset.sum_comm]
  simp_rw [e2]
  rw [real_inner_comm]

/-- **The identity of the proof of l.hsequation**: at a field which vanishes on the tree,
`G(f - E) - 𝓜_G f + G 𝓜_P f = Σ_{e ∉ 𝒯} w_e` once (e.interpolation) gives `f - E`. -/
theorem sum_wfun (hΓ : ∀ e e', inTreeT b e → Γ e e' = 0) (hΓ' : ∀ e e', inTreeT b e' → Γ e e' = 0)
    {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0)
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ∀ e : FreeT b Lf, ContDiff ℝ 1 fun A => fBracket Γ J f e.1 (zeroTree b A) B) (E : ℝ)
    (hId : f A B - E =
      (∑ e : FreeT b Lf, inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)) -
        ∑ e : FreeT b Lf, ∑ e' : FreeT b Lf, Γ e.1 e'.1 *
          ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))) :
    G A B * (f A B - E) - MG Γ J G f A B + G A B * MG Γ J (fun A' _ => P A' B) f A B =
      ∑ e : FreeT b Lf, wfun b Γ J f G P e.1 A B := by
  conv_rhs => arg 2; ext e; rw [wfun_eq (P := P) B hA e.1 hG (hf e)]
  rw [Lib.Poly.MG_eq_free hΓ hΓ', Lib.Poly.MG_eq_free hΓ hΓ', hId]
  have h1 : ∀ e e' : FreeT b Lf,
      Γ e.1 e'.1 * (inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => G A' B) A e'.1) +
        G A B * ∑ a, inner ℝ (lieBasis N a)
          (fderiv ℝ (fun X => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a)) -
        G A B * inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => P A' B) A e'.1)) =
      Γ e.1 e'.1 * inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => G A' B) A e'.1) +
        G A B * (Γ e.1 e'.1 * ∑ a, inner ℝ (lieBasis N a)
          (fderiv ℝ (fun X => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))) -
        G A B * (Γ e.1 e'.1 * inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => P A' B) A e'.1)) :=
    fun e e' => by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Pi.sub_apply]
  ring

end YMFlow.M2.Proofs.HSEquation
