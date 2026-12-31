module

public import YMFlow.M1.Proofs.SmoothEnergy.Chain
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# SmoothEnergy: the mixed derivative as a multilinear map in the directions

`expSeq As s U = exp(Ψ̂(s_i A_i)) U` near `s = 0` with `Ψ̂` the link-wise `Psi0`; hence
`mixedDeriv G As U = D^k(c_U ∘ Ψ̂)(0)(Pi.single i (A_i))` (`mixedDeriv_eq`), `c_U A = G(exp(A) U)`.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {R : Type} [Fintype (Link R)]

/-- The iterated derivative of a composition with a continuous linear map on the right, for a function
which is `C^n` at the image point only. -/
theorem iteratedFDeriv_comp_clm_at {n : ℕ} {F G E' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : F → G} (g : E' →L[ℝ] F) {x : E'} (hf : ContDiffAt ℝ n f (g x)) {i : ℕ}
    (hi : i ≤ n) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨u, hu, hxu, hfu⟩ := (hf.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfu
  have hgo : IsOpen (g ⁻¹' u) := hu.preimage g.continuous
  have key := g.iteratedFDerivWithin_comp_right hfu hu.uniqueDiffOn hgo.uniqueDiffOn hxu
    (i := i) (by exact_mod_cast hi)
  rwa [iteratedFDerivWithin_of_isOpen _ hgo hxu, iteratedFDerivWithin_of_isOpen _ hu hxu] at key

/-- `Ψ̂(y)_e = log(exp(y_{k-1}(e)) ⋯ exp(y_0(e)))`. -/
noncomputable def PsiF (k : ℕ) (y : Fin k → Field R (Lie N)) : Field R (Lie N) :=
  fun e => Psi0 k (fun i => y i e)

/-- The evaluation at the link `e`, `(Fin k → Field R (Lie N)) → (Fin k → Lie N)`. -/
noncomputable def evalL (k : ℕ) (e : Link R) :
    (Fin k → Field R (Lie N)) →L[ℝ] (Fin k → Lie N) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link R => Lie N) e).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Field R (Lie N)) i)

omit [Fintype (Link R)] in
theorem evalL_apply (k : ℕ) (e : Link R) (y : Fin k → Field R (Lie N)) (i : Fin k) :
    evalL k e y i = y i e := rfl

omit [Fintype (Link R)] in
theorem PsiF_zero {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) :
    PsiF (N := N) (R := R) k 0 = 0 := by
  funext e
  exact Psi0_zero h k

theorem contDiffAt_PsiF (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (PsiF (N := N) (R := R) k) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h1 := contDiffAt_Psi0 hN h k
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin k → Field R (Lie N) => evalL k e y) 0 :=
    (evalL k e).contDiff.contDiffAt
  exact ContDiffAt.comp (g := Psi0 k) (f := fun y => evalL k e y) (0 : Fin k → Field R (Lie N))
    (by simpa using h1) h2

omit [Fintype (Link R)] in
/-- `expSeq` as a product (`expSeq_apply`). -/
theorem expSeq_apply (k : ℕ) (As : Fin k → Field R (Lie N)) (s : Fin k → ℝ) (U : Field R (SU N))
    (e : Link R) :
    expSeq As s U e =
      (List.ofFn fun i : Fin k => expSU (s (Fin.rev i) • As (Fin.rev i) e)).prod * U e := by
  induction k generalizing U with
  | zero => simp [expSeq]
  | succ k ih =>
    have h1 : expSeq As s U = expSeq (fun i => As i.succ) (fun i => s i.succ)
        (expMul (s 0 • As 0) U) := by
      unfold expSeq
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    rw [h1, ih (fun i => As i.succ) (fun i => s i.succ) (expMul (s 0 • As 0) U), List.ofFn_succ']
    simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.rev_last,
      Fin.rev_castSucc, expMul, mul_assoc]
    rfl

/-- The linear map `s ↦ (s_i A_i)_i`. -/
noncomputable def lineL (k : ℕ) (As : Fin k → Field R (Lie N)) :
    (Fin k → ℝ) →L[ℝ] (Fin k → Field R (Lie N)) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (As i)

omit [Fintype (Link R)] in
theorem lineL_apply (k : ℕ) (As : Fin k → Field R (Lie N)) (s : Fin k → ℝ) (i : Fin k) :
    lineL k As s i = s i • As i := rfl

omit [Fintype (Link R)] in
theorem lineL_single (k : ℕ) (As : Fin k → Field R (Lie N)) (i : Fin k) :
    lineL k As (Pi.single i 1) = Pi.single i (As i) := by
  funext l
  by_cases h : l = i
  · subst h; simp [lineL_apply]
  · simp [lineL_apply, h]

theorem expSeq_eventually (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ)
    (As : Fin k → Field R (Lie N)) (U : Field R (SU N)) :
    ∀ᶠ s in nhds (0 : Fin k → ℝ),
      expSeq As s U = expMul (PsiF k (lineL k As s)) U := by
  have hall : ∀ e : Link R, ∀ᶠ s in nhds (0 : Fin k → ℝ),
      expSU (Psi0 k (evalL k e (lineL k As s))) =
        (List.ofFn fun i : Fin k => expSU ((evalL k e (lineL k As s)) (Fin.rev i))).prod := by
    intro e
    have hc : Continuous fun s : Fin k → ℝ => evalL k e (lineL k As s) :=
      (evalL k e).continuous.comp (lineL k As).continuous
    have h0 : evalL k e (lineL k As 0) = 0 := by simp
    have := (hc.continuousAt (x := 0)).tendsto
    rw [h0] at this
    exact this.eventually (expSU_Psi0 hN h k)
  filter_upwards [Filter.eventually_all.2 hall] with s hs
  funext e
  rw [expSeq_apply]
  show _ = expSU (Psi0 k (fun i => (lineL k As s i) e)) * U e
  have := hs e
  simp only [evalL_apply] at this
  have h2 : (fun i => (lineL k As) s i e) = evalL k e (lineL k As s) := rfl
  rw [h2, this]
  simp only [lineL_apply, Pi.smul_apply]

theorem mixedDeriv_eq (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ)
    (G : Field R (SU N) → ℝ) (U : Field R (SU N))
    (hG : ContDiffAt ℝ k (fun A : Field R (Lie N) => G (expMul A U)) 0)
    (As : Fin k → Field R (Lie N)) :
    mixedDeriv G As U =
      iteratedFDeriv ℝ k ((fun A : Field R (Lie N) => G (expMul A U)) ∘ PsiF k) 0
        (fun i => Pi.single i (As i)) := by
  have hcomp : ContDiffAt ℝ k ((fun A : Field R (Lie N) => G (expMul A U)) ∘ PsiF k)
      (lineL k As 0) := by
    have h1 : ContDiffAt ℝ k (PsiF (N := N) (R := R) k) 0 :=
      (contDiffAt_PsiF hN h k).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ k (fun A : Field R (Lie N) => G (expMul A U)) (PsiF k 0) := by
      rw [PsiF_zero h]; exact hG
    rw [map_zero]
    exact h2.comp (0 : Fin k → Field R (Lie N)) h1
  have h3 := iteratedFDeriv_comp_clm_at (lineL k As) hcomp (le_refl k)
  have hev : (fun s : Fin k → ℝ => G (expSeq As s U)) =ᶠ[nhds 0]
      ((fun A : Field R (Lie N) => G (expMul A U)) ∘ PsiF k) ∘ lineL k As := by
    filter_upwards [expSeq_eventually hN h k As U] with s hs
    simp only [Function.comp_apply, hs]
  unfold mixedDeriv
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, h3]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, lineL_single, map_zero]

variable [DecidableEq R]

/-- The expansion of `∂_{A_1}⋯∂_{A_k}G(U)` for unit fields `A_i` at the links `e_i` in the directions
`b_a` of an orthonormal basis: a combination with coefficients `∏_i ⟨b_{a_i}, A_i(e_i)⟩`. -/
theorem mixedDeriv_expand (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (k : ℕ)
    (G : Field R (SU N) → ℝ) (U : Field R (SU N))
    (hG : ContDiffAt ℝ k (fun A : Field R (Lie N) => G (expMul A U)) 0)
    (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) (es : Fin k → Link R)
    (As : Fin k → Field R (Lie N)) (hAs : ∀ i, IsUnitFieldAt (es i) (As i)) :
    mixedDeriv G As U = ∑ a : Fin k → LieIdx N,
      (∏ i, inner ℝ (b (a i)) (As i (es i))) *
        mixedDeriv G (fun i => atLink (es i) (b (a i))) U := by
  set M := iteratedFDeriv ℝ k ((fun A : Field R (Lie N) => G (expMul A U)) ∘ PsiF k) 0 with hM
  have key : ∀ i : Fin k, (Pi.single i (As i) : Fin k → Field R (Lie N)) =
      ∑ a : LieIdx N, inner ℝ (b a) (As i (es i)) •
        (Pi.single i (atLink (es i) (b a)) : Fin k → Field R (Lie N)) := by
    intro i
    funext l f
    simp only [Finset.sum_apply, Pi.smul_apply]
    by_cases hl : l = i
    · subst hl
      simp only [Pi.single_eq_same]
      by_cases hf : f = es l
      · subst hf
        have := (b.sum_repr' (As l (es l)))
        simp only [atLink, Pi.single_eq_same]
        conv_lhs => rw [← this]
      · simp [atLink, hf, (hAs l).1 f hf]
    · simp [hl]
  rw [mixedDeriv_eq hN h k G U hG As]
  have hb : ∀ a : Fin k → LieIdx N, mixedDeriv G (fun i => atLink (es i) (b (a i))) U =
      M (fun i => Pi.single i (atLink (es i) (b (a i)))) := fun a =>
    mixedDeriv_eq hN h k G U hG _
  simp_rw [hb]
  simp_rw [key]
  have hs := M.toMultilinearMap.map_sum (fun (i : Fin k) (a : LieIdx N) =>
    inner ℝ (b a) (As i (es i)) • (Pi.single i (atLink (es i) (b a)) : Fin k → Field R (Lie N)))
  refine hs.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [M.toMultilinearMap.map_smul_univ]
  rfl

end YMFlow.M1.SmoothEnergy
