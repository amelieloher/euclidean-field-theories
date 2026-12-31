module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Calculus for `ScaledRemainder` (P2:L2714–2716)

Successive directional derivatives of a function which is smooth on an open set: symmetry,
the derivatives along a line, Taylor's formula on the segment, and the fact that a derivative of
the Taylor polynomial is the Taylor polynomial of the derivative.
-/

public section

open Set Filter Finset
open scoped Topology Nat

namespace SigmaModel.ScaledRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Successive directional derivatives along a list of directions, the head outermost. -/
@[expose] noncomputable def dirs (l : List E) (f : E → ℝ) : E → ℝ :=
  l.foldr (fun w h x => fderiv ℝ h x w) f

@[simp] theorem dirs_nil (f : E → ℝ) : dirs [] f = f := rfl

theorem dirs_cons (w : E) (l : List E) (f : E → ℝ) :
    dirs (w :: l) f = fun x => fderiv ℝ (dirs l f) x w := rfl

theorem dirs_append (l l' : List E) (f : E → ℝ) : dirs (l ++ l') f = dirs l (dirs l' f) := by
  simp only [dirs, List.foldr_append]

variable {U : Set E} {f g : E → ℝ}

theorem contDiffOn_dirs (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (l : List E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dirs l f) U := by
  induction l with
  | nil => exact hf
  | cons w l ih =>
    rw [dirs_cons]
    exact (ih.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_dirs (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (l : List E)
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ (dirs l f) x :=
  ((contDiffOn_dirs hU hf l).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- A derivative in `w` of functions which agree on the open set. -/
private theorem dirs_cons_eqOn (hU : IsOpen U) {l l' : List E} (w : E)
    (h : EqOn (dirs l f) (dirs l' g) U) : EqOn (dirs (w :: l) f) (dirs (w :: l') g) U := by
  intro x hx
  have he : dirs l f =ᶠ[𝓝 x] dirs l' g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact h hy
  simp only [dirs_cons, he.fderiv_eq]

private theorem dirs_swap (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (a b : E)
    (l : List E) : EqOn (dirs (a :: b :: l) f) (dirs (b :: a :: l) f) U := by
  intro x hx
  set h := dirs l f with hh
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) h x :=
    (contDiffOn_dirs hU hf l).contDiffAt (hU.mem_nhds hx)
  have hsym : IsSymmSndFDerivAt ℝ h x :=
    hs.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have key (u v : E) : fderiv ℝ (fun y => fderiv ℝ h y v) x u = fderiv ℝ (fderiv ℝ h) x u v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  change fderiv ℝ (fun y => fderiv ℝ h y b) x a = fderiv ℝ (fun y => fderiv ℝ h y a) x b
  rw [key, key, hsym.eq]

theorem dirs_perm (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {l l' : List E}
    (h : l.Perm l') : EqOn (dirs l f) (dirs l' f) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons w _ ih => exact dirs_cons_eqOn hU w ih
  | swap a b l => exact dirs_swap hU hf b a l
  | trans _ _ ih ih' => exact ih.trans ih'

theorem iteratedFDeriv_eq_dirs (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (k : ℕ)
    (m : Fin k → E) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k f x m = dirs (List.ofFn m) f x := by
  induction k generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, dirs_cons]
    have he : (fun y => iteratedFDeriv ℝ k f y (Fin.tail m)) =ᶠ[𝓝 x]
        dirs (List.ofFn (Fin.tail m)) f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (Fin.tail m) hy
    change _ = fderiv ℝ (dirs (List.ofFn (Fin.tail m)) f) x (m 0)
    rw [← he.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd]

theorem dirs_sub (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (l : List E) :
    EqOn (dirs l (fun x => f x - g x)) (fun x => dirs l f x - dirs l g x) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons w l ih =>
    intro x hx
    have he : dirs l (fun x => f x - g x) =ᶠ[𝓝 x] fun x => dirs l f x - dirs l g x := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    simp only [dirs_cons, he.fderiv_eq]
    rw [fderiv_fun_sub (differentiableAt_dirs hU hf l hx) (differentiableAt_dirs hU hg l hx)]
    rfl

theorem dirs_add (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (l : List E) :
    EqOn (dirs l (fun x => f x + g x)) (fun x => dirs l f x + dirs l g x) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons w l ih =>
    intro x hx
    have he : dirs l (fun x => f x + g x) =ᶠ[𝓝 x] fun x => dirs l f x + dirs l g x := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    simp only [dirs_cons, he.fderiv_eq]
    rw [fderiv_fun_add (differentiableAt_dirs hU hf l hx) (differentiableAt_dirs hU hg l hx)]
    rfl

/-- The derivatives of a rescaled function. -/
theorem dirs_scale (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (b s : ℝ) (l : List E)
    {x : E} (hx : s • x ∈ U) :
    dirs l (fun y => b * f (s • y)) x = b * s ^ l.length * dirs l f (s • x) := by
  have hV : IsOpen ((fun y : E => s • y) ⁻¹' U) := hU.preimage (continuous_const_smul s)
  induction l generalizing x with
  | nil => simp
  | cons w l ih =>
    have he : dirs l (fun y => b * f (s • y)) =ᶠ[𝓝 x]
        fun y => b * s ^ l.length * dirs l f (s • y) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact ih hy
    have h := ((differentiableAt_dirs hU hf l hx).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)).const_mul (b * s ^ l.length)
    simp only [dirs_cons, he.fderiv_eq]
    refine (congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv).trans ?_
    simp [pow_succ, mul_assoc]

/-! ## Lines and Taylor's formula -/

theorem iteratedDeriv_line (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (q : E) (k : ℕ)
    {r : ℝ} (hr : r • q ∈ U) :
    iteratedDeriv k (fun t : ℝ => f (t • q)) r = dirs (List.replicate k q) f (r • q) := by
  have hV : IsOpen ((fun t : ℝ => t • q) ⁻¹' U) :=
    hU.preimage (continuous_id.smul continuous_const)
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (fun t : ℝ => f (t • q)) =ᶠ[𝓝 r]
        fun t => dirs (List.replicate k q) f (t • q) := by
      filter_upwards [hV.mem_nhds hr] with t ht
      exact ih ht
    have h := (differentiableAt_dirs hU hf (List.replicate k q) hr).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).smul_const q)
    rw [iteratedDeriv_succ, he.deriv_eq, List.replicate_succ, dirs_cons]
    simpa [Function.comp_def] using h.deriv

/-- The Taylor polynomial of `f` at zero, with the terms of degree less than `N`. -/
@[expose] noncomputable def taylorPoly (N : ℕ) (f : E → ℝ) (p : E) : ℝ :=
  ∑ k ∈ range N, dirs (List.replicate k p) f 0 / (k ! : ℝ)

/-- Taylor's formula on the segment from zero to `q`. -/
theorem abs_sub_taylorPoly_le (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (q : E)
    (hq : ∀ r ∈ Icc (0 : ℝ) 1, r • q ∈ U) (n : ℕ) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) 1, |dirs (List.replicate (n + 1) q) f (r • q)| ≤ M) :
    |f q - taylorPoly (n + 1) f q| ≤ M / (n ! : ℝ) := by
  set h : ℝ → ℝ := fun t => f (t • q) with hh
  have hV : IsOpen ((fun t : ℝ => t • q) ⁻¹' U) :=
    hU.preimage (continuous_id.smul continuous_const)
  have hs : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) h r := fun r hr =>
    (hf.comp ((contDiff_id.smul contDiff_const).contDiffOn) fun t ht => ht).contDiffAt
      (hV.mem_nhds (hq r hr))
  have hd (k : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k h (Icc 0 1) r = dirs (List.replicate k q) f (r • q) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hs r hr).of_le (WithTop.coe_le_coe.2 le_top)) hr]
    exact iteratedDeriv_line hU hf q k (hq r hr)
  have key := taylor_mean_remainder_bound (f := h) (a := 0) (b := 1) (x := 1) (n := n) (C := M)
    zero_le_one
    (fun r hr => ((hs r hr).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt)
    (right_mem_Icc.2 zero_le_one)
    (fun r hr => by
      rw [hd _ r hr, Real.norm_eq_abs]
      exact hM r hr)
  have he : taylorWithinEval h n (Icc 0 1) 0 1 = taylorPoly (n + 1) f q := by
    rw [taylor_within_apply, taylorPoly]
    refine sum_congr rfl fun k _ => ?_
    rw [hd k 0 (left_mem_Icc.2 zero_le_one), zero_smul, sub_zero, one_pow, mul_one, smul_eq_mul,
      div_eq_inv_mul]
  have h1 : h 1 = f q := by simp [hh]
  rw [he, h1, Real.norm_eq_abs, sub_zero, one_pow, mul_one] at key
  exact key

/-! ## Derivatives of the Taylor polynomial -/

private theorem dirs_replicate_eq (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (h0 : (0 : E) ∈ U) (k : ℕ) (p : E) :
    dirs (List.replicate k p) f 0 = iteratedFDeriv ℝ k f 0 (fun _ => p) := by
  rw [iteratedFDeriv_eq_dirs hU hf k _ h0, List.ofFn_const]

theorem contDiff_taylorPoly (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (h0 : (0 : E) ∈ U) (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (taylorPoly N f) := by
  refine ContDiff.sum fun k _ => ?_
  simp only [dirs_replicate_eq hU hf h0]
  exact ((iteratedFDeriv ℝ k f 0).contDiff.comp
    (contDiff_pi.2 fun _ => contDiff_id)).div_const _

theorem taylorPoly_smul (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (h0 : (0 : E) ∈ U)
    (N : ℕ) (s : ℝ) (p : E) :
    taylorPoly N f (s • p) =
      ∑ k ∈ range N, s ^ k * (dirs (List.replicate k p) f 0 / (k ! : ℝ)) := by
  refine sum_congr rfl fun k _ => ?_
  have h := (iteratedFDeriv ℝ k f 0).map_smul_univ (fun _ : Fin k => s) (fun _ => p)
  rw [prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [dirs_replicate_eq hU hf h0, dirs_replicate_eq hU hf h0, h, mul_div_assoc]

/-- One derivative of the diagonal of the `k`th derivative at zero. -/
private theorem fderiv_dirs_replicate (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (h0 : (0 : E) ∈ U) (k : ℕ) (p w : E) :
    fderiv ℝ (fun y => dirs (List.replicate (k + 1) y) f 0) p w =
      (k + 1 : ℕ) * dirs (List.replicate k p) (dirs [w] f) 0 := by
  classical
  set A := iteratedFDeriv ℝ (k + 1) f 0 with hA
  have he : (fun y => dirs (List.replicate (k + 1) y) f 0) = fun y => A (fun _ => y) :=
    funext fun y => dirs_replicate_eq hU hf h0 _ y
  have hdiag : HasFDerivAt (fun y : E => fun _ : Fin (k + 1) => y)
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E) p :=
    hasFDerivAt_pi.2 fun _ => hasFDerivAt_id p
  have h := (A.hasFDerivAt (fun _ => p)).comp p hdiag
  have hterm (i : Fin (k + 1)) :
      A (Function.update (fun _ => p) i w) = dirs (List.replicate k p) (dirs [w] f) 0 := by
    rw [hA, iteratedFDeriv_eq_dirs hU hf _ _ h0, ← dirs_append]
    refine dirs_perm hU hf ?_ h0
    have hi : (i : ℕ) < (List.replicate (k + 1) p).length := i.isLt.trans_eq
      List.length_replicate.symm
    have hu : List.ofFn (Function.update (fun _ => p) i w) =
        (List.replicate (k + 1) p).set i w := by
      refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
      rw [List.getElem_ofFn, List.getElem_set, Function.update_apply]
      simp only [Fin.ext_iff, List.getElem_replicate, eq_comm]
    have herase : (List.replicate (k + 1) p).eraseIdx i = List.replicate k p := by
      rw [List.eraseIdx_replicate, ite_eq_left i.isLt, Nat.add_sub_cancel]
    rw [hu]
    refine (List.set_perm_cons_eraseIdx hi w).trans ?_
    rw [herase]
    exact (List.perm_append_singleton w _).symm
  rw [he]
  refine (congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv).trans ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply, hterm]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem fderiv_taylorPoly (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (h0 : (0 : E) ∈ U) (N : ℕ) (p w : E) :
    fderiv ℝ (taylorPoly N f) p w = taylorPoly (N - 1) (dirs [w] f) p := by
  cases N with
  | zero =>
    have h : taylorPoly 0 f = fun _ => (0 : ℝ) := funext fun _ => by simp [taylorPoly]
    simp [h, taylorPoly]
  | succ N =>
    have hdiff (k : ℕ) : DifferentiableAt ℝ (fun y => dirs (List.replicate k y) f 0) p := by
      simp only [dirs_replicate_eq hU hf h0]
      exact (((iteratedFDeriv ℝ k f 0).contDiff.comp
        (contDiff_pi.2 fun _ => contDiff_id)).differentiable one_ne_zero).differentiableAt
    have hsum : HasFDerivAt (taylorPoly (N + 1) f)
        (∑ k ∈ range (N + 1),
          (k ! : ℝ)⁻¹ • fderiv ℝ (fun y => dirs (List.replicate k y) f 0) p) p := by
      have h := HasFDerivAt.fun_sum (u := range (N + 1)) fun k _ =>
        ((hdiff k).hasFDerivAt.const_mul (k ! : ℝ)⁻¹)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact sum_congr rfl fun k _ => div_eq_inv_mul _ _
    rw [hsum.fderiv, _root_.sum_apply, sum_range_succ', Nat.add_sub_cancel]
    have hz : fderiv ℝ (fun y => dirs (List.replicate 0 y) f 0) p = 0 := by
      simp only [List.replicate_zero, dirs_nil, fderiv_fun_const]
      rfl
    rw [hz, smul_zero, _root_.zero_apply, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [_root_.smul_apply, fderiv_dirs_replicate hU hf h0, smul_eq_mul,
      Nat.factorial_succ]
    have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    push_cast
    field_simp

/-- A derivative of the Taylor polynomial is the Taylor polynomial of the derivative. -/
theorem dirs_taylorPoly (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (h0 : (0 : E) ∈ U)
    (N : ℕ) (l : List E) : dirs l (taylorPoly N f) = taylorPoly (N - l.length) (dirs l f) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    funext p
    rw [dirs_cons, ih]
    change fderiv ℝ (taylorPoly (N - l.length) (dirs l f)) p w = _
    rw [fderiv_taylorPoly hU (contDiffOn_dirs hU hf l) h0, ← dirs_append]
    rfl

end SigmaModel.ScaledRemainder
