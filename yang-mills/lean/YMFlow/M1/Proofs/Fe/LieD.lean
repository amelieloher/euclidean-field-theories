module

public import YMFlow.M1.Proofs.Fe.Lie
public import YMFlow.M1.Proofs.Fe.Deriv
public import YMFlow.M1.Defs.Derivs
import YMFlow.Lib.SUChart.SUChart03

public section

namespace YMFlow.M1.Fe

open YMFlow MvPolynomial

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem coordGrad_local (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (B : Field (Torus Lc) (Lie N))
    (Y : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf)) (he : ¬ inTreeT b e) (a : LieIdx N) :
    inner ℝ (lieBasis N a) (coordGrad (fun A' => localEval f A' B) Y e) =
      eval (Sum.elim (aco Y) (bco B) : LocalVar b Lc Lf N → ℝ)
        (pderiv (Sum.inl (⟨e, he⟩, a) : LocalVar b Lc Lf N) f) := by
  classical
  let v0 : LocalVar b Lc Lf N → ℝ := Sum.elim (aco Y) (bco B)
  let i0 : LocalVar b Lc Lf N := Sum.inl (⟨e, he⟩, a)
  let L : Lie N → (LocalVar b Lc Lf N → ℝ) := fun X => Sum.elim (aco (Y + atLink e X)) (bco B)
  have key : ∀ X, localEval f (Y + atLink e X) B = eval (L X) f := fun X => by
    unfold localEval; rw [val_eq]
  have hLd : Differentiable ℝ L := by
    refine differentiable_pi.2 fun i => ?_
    rcases i with p | q
    · simp only [L, Sum.elim_inl, aco, Pi.add_apply, atLink, Pi.single_apply]
      by_cases h : p.1.1 = e
      · simp only [h, if_true]
        have := (innerSL ℝ (lieBasis N p.2)).differentiable.comp
          ((differentiable_const (Y e)).add differentiable_id)
        simpa [Function.comp_def] using this
      · simp only [h, if_false]
        simp
    · simp only [L, Sum.elim_inr]
      fun_prop
  have hdiff : Differentiable ℝ (fun X => eval (L X) f) :=
    ((Lib.SUChart.contDiff_eval 1 f).differentiable one_ne_zero).comp hLd
  have hd0 : HasFDerivAt (fun X => eval (L X) f) (fderiv ℝ (fun X => eval (L X) f) 0) 0 :=
    (hdiff 0).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => eval (L (s • lieBasis N a)) f)
      (fderiv ℝ (fun X => eval (L X) f) 0 (lieBasis N a)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • lieBasis N a) (lieBasis N a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (lieBasis N a)
    have hl : HasFDerivAt (fun X => eval (L X) f) (fderiv ℝ (fun X => eval (L X) f) 0)
        ((fun s : ℝ => s • lieBasis N a) 0) := by simpa using hd0
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hl h1
  have hLeq : ∀ s : ℝ, L (s • lieBasis N a) = v0 + s • (Pi.single i0 (1 : ℝ) : LocalVar b Lc Lf N → ℝ) := by
    intro s
    funext i
    rcases i with p | q
    · simp only [L, v0, Sum.elim_inl, aco, Pi.add_apply, atLink, Pi.single_apply, Pi.smul_apply,
        smul_eq_mul]
      by_cases h : p.1.1 = e
      · have hp : (Sum.inl p : LocalVar b Lc Lf N) = i0 ↔ p.2 = a := by
          simp only [i0, Sum.inl.injEq, Prod.ext_iff]
          constructor
          · exact fun h' => h'.2
          · exact fun h' => ⟨Subtype.ext h, h'⟩
        rw [if_pos h, inner_add_right, inner_smul_right, (lieBasis N).inner_eq_ite]
        by_cases h2 : p.2 = a
        · rw [if_pos h2, if_pos (hp.mpr h2)]
        · rw [if_neg h2, if_neg (fun h3 => h2 (hp.mp h3))]
      · have hp : (Sum.inl p : LocalVar b Lc Lf N) ≠ i0 := fun h' => h (by
          simp only [i0, Sum.inl.injEq, Prod.ext_iff] at h'
          exact congrArg Subtype.val h'.1)
        rw [if_neg h, if_neg hp]
        simp
    · simp [L, v0]
  have hline2 : HasDerivAt (fun s : ℝ => eval (L (s • lieBasis N a)) f)
      (eval v0 (pderiv i0 f)) 0 := by
    have := hasDerivAt_eval_line f v0 (Pi.single i0 (1 : ℝ)) 0
    simp only [hLeq]
    refine HasDerivAt.congr_deriv this ?_
    rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hu := hline.unique hline2
  rw [real_inner_comm, inner_coordGrad]
  have : (fun X => localEval f (Y + atLink e X) B) = fun X => eval (L X) f := funext key
  rw [this, hu]

end YMFlow.M1.Fe
