module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # Differentiating a linear field in the rotation subtraction for RegularSizeEstimate
(P2:L2654–2658). -/

public section

namespace SigmaModel.RegularSizeEstimate

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem derivative_eval {n : ℕ} {f : E → F} {x : E}
    (h : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ENat) f x) (u : Fin n → E) (w : E) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ n f y u) x w =
      iteratedFDeriv ℝ (n+1) f x (Fin.cons w u) := by
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F u
  have hd := ((h.iteratedFDeriv_right (m := 1) (i := n)
    (by push_cast; simp [add_comm])).differentiableAt one_ne_zero).hasFDerivAt
  have he := (e.hasFDerivAt.comp x hd).fderiv
  rw [iteratedFDeriv_succ_apply_left]
  change fderiv ℝ (e ∘ iteratedFDeriv ℝ n f) x w = _
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, e, ContinuousMultilinearMap.apply_apply,
    Fin.cons_zero, Fin.tail_cons]

private theorem derivative_eval_map {n : ℕ} {f : E → F} {x : E}
    (h : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ENat) f x) (u : Fin n → E) :
    HasFDerivAt (fun y => iteratedFDeriv ℝ n f y u)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F u).comp
        (fderiv ℝ (iteratedFDeriv ℝ n f) x)) x := by
  have hd := ((h.iteratedFDeriv_right (m := 1) (i := n)
    (by push_cast; simp [add_comm])).differentiableAt one_ne_zero).hasFDerivAt
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F u).hasFDerivAt.comp x hd

private theorem derivative_eval_linear {n : ℕ} {f : E → F →L[ℝ] G} {x : E}
    (h : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ENat) f x)
    (A : E →L[ℝ] F) (u : Fin n → E) (w : E) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ n f y u (A y)) x w =
      iteratedFDeriv ℝ (n+1) f x (Fin.cons w u) (A x) +
        iteratedFDeriv ℝ n f x u (A w) := by
  have hd := ((derivative_eval_map h u).clm_apply A.hasFDerivAt).fderiv
  rw [hd, iteratedFDeriv_succ_apply_left]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousMultilinearMap.apply_apply, Fin.cons_zero,
    Fin.tail_cons, add_comm]


/-- The Leibniz rule for evaluating a family of continuous linear maps on a
linear field. Each correction differentiates the field in exactly one slot. -/
theorem iteratedFDeriv_apply_linear {n : ℕ} {f : E → F →L[ℝ] G} {x : E}
    (h : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ENat) f x)
    (A : E →L[ℝ] F) (u : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) (fun y => f y (A y)) x u =
      iteratedFDeriv ℝ (n+1) f x u (A x) +
        ∑ i : Fin (n+1), iteratedFDeriv ℝ n f x (u ∘ i.succAbove) (A (u i)) := by
  induction n generalizing x with
  | zero =>
    have hd := ((h.differentiableAt (by simp)).hasFDerivAt.clm_apply A.hasFDerivAt).fderiv
    change iteratedFDeriv ℝ 1 _ x u = iteratedFDeriv ℝ 1 f x u (A x) +
      ∑ i : Fin 1, iteratedFDeriv ℝ 0 f x (u ∘ i.succAbove) (A (u i))
    simp only [iteratedFDeriv_one_apply, hd, Fin.sum_univ_one,
      iteratedFDeriv_zero_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, add_comm]
  | succ n ih =>
    classical
    let w := u 0
    let v := Fin.tail u
    have hu : Fin.cons w v = u := Fin.cons_self_tail _
    have hn : ((n+1 : ℕ) : WithTop ENat) ≤ ((n+1+1 : ℕ) : WithTop ENat) := by
      exact_mod_cast (n+1).le_succ
    have he : (fun y => iteratedFDeriv ℝ (n+1) (fun z => f z (A z)) y v) =ᶠ[nhds x]
        (fun y => iteratedFDeriv ℝ (n+1) f y v (A y) +
          ∑ i : Fin (n+1), iteratedFDeriv ℝ n f y (v ∘ i.succAbove) (A (v i))) := by
      filter_upwards [(h.of_le hn).eventually (by simp)] with y hy
      exact ih hy v
    rw [← hu, ← derivative_eval (h.clm_apply A.contDiff.contDiffAt) v w, he.fderiv_eq]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    let f₁ (y : E) := iteratedFDeriv ℝ (n+1) f y v (A y)
    let f₂ (i : Fin (n+1)) (y : E) :=
      iteratedFDeriv ℝ n f y (v ∘ i.succAbove) (A (v i))
    have hd₁ : DifferentiableAt ℝ f₁ x :=
      ((derivative_eval_map h v).clm_apply A.hasFDerivAt).differentiableAt
    have hd₂ (i : Fin (n+1)) : DifferentiableAt ℝ (f₂ i) x :=
      (((ContinuousLinearMap.apply ℝ G (A (v i))).hasFDerivAt).comp x
        (derivative_eval_map (h.of_le hn) (v ∘ i.succAbove))).differentiableAt
    change fderiv ℝ (fun y => f₁ y + ∑ i, f₂ i y) x w = _
    rw [fderiv_fun_add hd₁ (DifferentiableAt.fun_sum fun i _ => hd₂ i),
      fderiv_fun_sum (fun i _ => hd₂ i)]
    simp only [add_apply, sum_apply, f₁, derivative_eval_linear h,
      Fin.succAbove_zero, Fin.cons_comp_succ]
    rw [add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    let ev := ContinuousLinearMap.apply ℝ G (A (v i))
    change fderiv ℝ (ev ∘ fun y => iteratedFDeriv ℝ n f y (v ∘ i.succAbove)) x w = _
    rw [(ev.hasFDerivAt.comp x (derivative_eval_map (h.of_le hn) (v ∘ i.succAbove))).fderiv]
    rw [iteratedFDeriv_succ_apply_left]
    have hi : Fin.tail (Fin.cons w v ∘ i.succ.succAbove) = v ∘ i.succAbove := by
      funext j
      simp only [Fin.tail_def, Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
    have h0 : (Fin.cons w v ∘ i.succ.succAbove) 0 = w := by simp
    rw [hi, h0]
    rfl

/-- The differentiated infinitesimal invariance identity for a linear field. -/
theorem linear_field_invariance_jet {n : ℕ} {f : E → G} {x : E}
    (hf : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) f x) (A : E →L[ℝ] E)
    (hA : (fun y => fderiv ℝ f y (A y)) =ᶠ[nhds x] (fun _ => 0))
    (u : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+2) f x (Fin.snoc u (A x)) =
      -∑ i : Fin (n+1), iteratedFDeriv ℝ (n+1) f x
        (Fin.snoc (u ∘ i.succAbove) (A (u i))) := by
  have hs : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) (fderiv ℝ f) x :=
    hf.fderiv_right (by push_cast; rfl)
  have hj := iteratedFDeriv_apply_linear hs A u
  rw [(hA.iteratedFDeriv ℝ (n+1)).eq_of_nhds] at hj
  have htop := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := x)
    (Fin.snoc u (A x))
  have hrest (i : Fin (n+1)) :=
    iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := x)
      (Fin.snoc (u ∘ i.succAbove) (A (u i)))
  simp only [Fin.init_snoc, Fin.snoc_last] at htop hrest
  simp only [htop, hrest]
  apply eq_neg_of_add_eq_zero_left
  rw [← hj]
  simp


end SigmaModel.RegularSizeEstimate
