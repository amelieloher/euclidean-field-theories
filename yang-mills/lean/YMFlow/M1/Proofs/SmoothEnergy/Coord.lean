module

public import YMFlow.M1.Proofs.SmoothEnergy.Multi
public import YMFlow.M1.Proofs.SmoothEnergy.Faa
public import YMFlow.M1.Statements.Basics

/-!
# SmoothEnergy: the mixed derivative and the coordinate derivatives

`mixed_decomp`: for unit directions `x_i` at links `e_i`, the mixed derivative of `G` is the coordinate
derivative `D^k c(0)(x_1 δ_{e_1}, …, x_k δ_{e_k})` of `c(A) = G(exp(A)U)` plus a sum over the finpartitions
with fewer than `k` parts of coordinate derivatives of lower order, in directions at one link each, of
norm at most `‖D^p Psi0 k (0)‖` (Faà di Bruno, `Faa.lean`).
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow OrderedFinpartition

variable {N : ℕ} {R : Type} [Fintype (Link R)] [DecidableEq R]

/-- The derivative of `Psi0 k` at `0` is the sum, on the unit vectors. -/
theorem fderiv_Psi0_single (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (hMix : Mixed.Stmt N)
    (k : ℕ) (hk : 1 ≤ k) (m : Fin k) (x : Lie N) (hx : ‖x‖ ≤ 1) :
    fderiv ℝ (Psi0 (N := N) k) 0 (Pi.single m x) = x := by
  obtain ⟨C, -, -, -, hLog⟩ := hMix k hk
  set Xs : Fin k → Lie N := fun l => if l = m then x else 0 with hXs
  have hXn : ∀ i, ‖Xs i‖ ≤ 1 := fun i => by
    by_cases hi : i = m
    · simpa [hXs, hi] using hx
    · simp [hXs, hi]
  obtain ⟨-, hD, -⟩ := hLog k hk le_rfl Xs hXn
  let Ls : (Fin k → ℝ) →L[ℝ] (Fin k → Lie N) :=
    ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (Xs i)
  have hcomp : Mixed.logProd Xs = Psi0 k ∘ Ls := by
    funext t; rfl
  have hPd : DifferentiableAt ℝ (Psi0 (N := N) k) (Ls 0) := by
    rw [map_zero]
    exact ((contDiffAt_Psi0 hN h k).differentiableAt (by simp))
  have h2 : HasFDerivAt (Psi0 k ∘ Ls) ((fderiv ℝ (Psi0 (N := N) k) 0).comp Ls) 0 := by
    have := hPd.hasFDerivAt.comp (0 : Fin k → ℝ) Ls.hasFDerivAt
    simpa using this
  rw [← hcomp] at h2
  have h3 := h2.unique hD
  have h4 := congrArg (fun L => L (Pi.single m (1 : ℝ))) h3
  have h5 : Ls (Pi.single m 1) = Pi.single m x := by
    funext i
    by_cases hi : i = m
    · subst hi; simp [Ls, hXs]
    · simp [Ls, hXs, hi]
  simp only [ContinuousLinearMap.comp_apply, h5] at h4
  rw [h4]
  simp [hXs, Pi.single_apply]

omit [DecidableEq R] in
/-- The derivatives of `PsiF k` act link by link. -/
theorem iteratedFDeriv_PsiF_apply (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k p : ℕ)
    (v : Fin p → Fin k → Field R (Lie N)) (e : Link R) :
    iteratedFDeriv ℝ p (PsiF (N := N) (R := R) k) 0 v e =
      iteratedFDeriv ℝ p (Psi0 (N := N) k) 0 (fun a => evalL k e (v a)) := by
  have hF : ContDiffAt ℝ p (PsiF (N := N) (R := R) k) 0 :=
    (contDiffAt_PsiF hN h k).of_le (by exact_mod_cast le_top)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link R => Lie N) e).iteratedFDeriv_comp_left
    hF (le_refl (p : WithTop ℕ∞))
  have hP : ContDiffAt ℝ p (Psi0 (N := N) k) (evalL k e (0 : Fin k → Field R (Lie N))) := by
    rw [map_zero]
    exact (contDiffAt_Psi0 hN h k).of_le (by exact_mod_cast le_top)
  have h2 := iteratedFDeriv_comp_clm_at (evalL k e) (x := (0 : Fin k → Field R (Lie N))) hP
    (le_refl p)
  have h3 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link R => Lie N) e) ∘ PsiF k =
      Psi0 k ∘ evalL k e := rfl
  rw [h3, h2] at h1
  have := congrArg (fun T => T v) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_zero] at this
  exact this.symm

omit [DecidableEq R] in
/-- The derivative of `PsiF k` at `0` on `Pi.single m A`, for a field `A` with `‖A_e‖ ≤ 1`. -/
theorem fderiv_PsiF_single (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (hMix : Mixed.Stmt N)
    (k : ℕ) (hk : 1 ≤ k) (m : Fin k) (A : Field R (Lie N)) (hA : ∀ e, ‖A e‖ ≤ 1) :
    fderiv ℝ (PsiF (N := N) (R := R) k) 0 (Pi.single m A) = A := by
  funext e
  have := iteratedFDeriv_PsiF_apply (R := R) hN h k 1 (fun _ => Pi.single m A) e
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at this
  rw [this]
  have h5 : evalL k e (Pi.single m A : Fin k → Field R (Lie N)) = Pi.single m (A e) := by
    funext i
    by_cases hi : i = m
    · subst hi; simp [evalL_apply]
    · simp [evalL_apply, hi]
  rw [h5]
  exact fderiv_Psi0_single hN h hMix k hk m (A e) (hA e)

omit [Fintype (Link R)] in
theorem norm_atLink_le (e e' : Link R) (x : Lie N) : ‖(atLink e' x : Field R (Lie N)) e‖ ≤ ‖x‖ := by
  by_cases h : e = e'
  · subst h; simp [atLink]
  · simp [atLink, h]

/-- The vectors `Pi.single i (x_i δ_{e_i})` at which the mixed derivative is the derivative of `c ∘ PsiF`. -/
noncomputable def wvec (k : ℕ) (es : Fin k → Link R) (x : Fin k → Lie N) (i : Fin k) :
    Fin k → Field R (Lie N) :=
  Pi.single i (atLink (es i) (x i))

/-- The derivative of `PsiF k` along a part of the partition. -/
noncomputable def uvec (k : ℕ) (es : Fin k → Link R) (x : Fin k → Lie N)
    (ofp : OrderedFinpartition k) (m : Fin ofp.length) : Field R (Lie N) :=
  iteratedFDeriv ℝ (ofp.partSize m) (PsiF (N := N) (R := R) k) 0
    (fun a => wvec k es x (ofp.emb m a))

/-- The link of the part `m`. -/
def plink (k : ℕ) (es : Fin k → Link R) (ofp : OrderedFinpartition k) (m : Fin ofp.length) :
    Link R :=
  es (ofp.emb m ⟨0, ofp.partSize_pos m⟩)

/-- The value of `uvec` at the link of the part. -/
noncomputable def uLie (k : ℕ) (es : Fin k → Link R) (x : Fin k → Lie N)
    (ofp : OrderedFinpartition k) (m : Fin ofp.length) : Lie N :=
  uvec k es x ofp m (plink k es ofp m)

theorem uvec_eq (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) (es : Fin k → Link R)
    (x : Fin k → Lie N) (ofp : OrderedFinpartition k) (m : Fin ofp.length) :
    uvec k es x ofp m = atLink (plink k es ofp m) (uLie k es x ofp m) := by
  funext e
  by_cases he : e = plink k es ofp m
  · subst he; simp [atLink, uLie]
  · simp only [atLink, Pi.single_apply, he, if_false]
    rw [uvec, iteratedFDeriv_PsiF_apply hN h]
    refine ContinuousMultilinearMap.map_coord_zero _ (⟨0, ofp.partSize_pos m⟩ : Fin (ofp.partSize m)) ?_
    funext i
    rw [evalL_apply]
    simp only [wvec, Pi.zero_apply]
    by_cases hi : i = ofp.emb m ⟨0, ofp.partSize_pos m⟩
    · subst hi
      simp only [Pi.single_eq_same]
      simp [atLink, plink] at he ⊢
      simp [he]
    · simp [hi]

theorem norm_uLie_le (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) (es : Fin k → Link R)
    (x : Fin k → Lie N) (hx : ∀ i, ‖x i‖ ≤ 1) (ofp : OrderedFinpartition k) (m : Fin ofp.length) :
    ‖uLie k es x ofp m‖ ≤ ‖iteratedFDeriv ℝ (ofp.partSize m) (Psi0 (N := N) k) 0‖ := by
  unfold uLie uvec
  rw [iteratedFDeriv_PsiF_apply hN h]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have : ∏ a : Fin (ofp.partSize m), ‖evalL k (plink k es ofp m)
      (wvec k es x (ofp.emb m a))‖ ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun a _ => ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    simp only [wvec, evalL_apply]
    by_cases hj : j = ofp.emb m a
    · subst hj
      simp only [Pi.single_eq_same]
      exact (norm_atLink_le _ _ _).trans (hx _)
    · simp [hj]
  calc _ ≤ ‖iteratedFDeriv ℝ (ofp.partSize m) (Psi0 (N := N) k) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := mul_one _

/-- The term of the partition `ofp` of the formula of Faà di Bruno, when it has fewer than `k` parts. -/
noncomputable def lowTerm (c : Field R (Lie N) → ℝ) (k : ℕ) (es : Fin k → Link R)
    (x : Fin k → Lie N) (ofp : OrderedFinpartition k) : ℝ :=
  if ofp.length < k then
    iteratedFDeriv ℝ ofp.length c 0
      (fun m => atLink (plink k es ofp m) (uLie k es x ofp m))
  else 0

theorem mixed_decomp (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (hMix : Mixed.Stmt N)
    (k : ℕ) (hk : 1 ≤ k) (c : Field R (Lie N) → ℝ) (hc : ContDiffAt ℝ k c 0)
    (es : Fin k → Link R) (x : Fin k → Lie N) (hx : ∀ i, ‖x i‖ ≤ 1) :
    iteratedFDeriv ℝ k (c ∘ PsiF k) 0 (fun i => Pi.single i (atLink (es i) (x i))) =
      iteratedFDeriv ℝ k c 0 (fun i => atLink (es i) (x i)) +
        ∑ ofp : OrderedFinpartition k, lowTerm c k es x ofp := by
  have hF : ContDiffAt ℝ k (PsiF (N := N) (R := R) k) 0 :=
    (contDiffAt_PsiF hN h k).of_le (by exact_mod_cast le_top)
  have hg : ContDiffAt ℝ k c (PsiF (N := N) (R := R) k 0) := by
    rw [PsiF_zero h]; exact hc
  rw [iteratedFDeriv_comp_eq_sum hF hg, PsiF_zero h]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (atomic k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (atomic k))]
  have hat : lowTerm c k es x (atomic k) = 0 := by simp [lowTerm]
  rw [hat, zero_add]
  congr 1
  · congr 1
    funext m
    have := fderiv_PsiF_single (R := R) hN h hMix k hk m (atLink (es m) (x m))
      (fun e => (norm_atLink_le _ _ _).trans (hx m))
    show iteratedFDeriv ℝ 1 (PsiF (N := N) (R := R) k) 0 (fun _ => Pi.single m (atLink (es m) (x m)))
      = _
    rw [iteratedFDeriv_one_apply]
    exact this
  · refine Finset.sum_congr rfl fun ofp hofp => ?_
    have hne : ofp ≠ atomic k := Finset.ne_of_mem_erase hofp
    have hlen : ofp.length < k :=
      lt_of_le_of_ne ofp.length_le (fun h' => hne (length_eq_atomic ofp h'))
    simp only [lowTerm, if_pos hlen]
    congr 1
    funext m
    exact (uvec_eq hN h k es x ofp m)

end YMFlow.M1.SmoothEnergy
