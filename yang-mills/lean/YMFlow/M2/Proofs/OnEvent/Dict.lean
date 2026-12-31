module

public import YMFlow.M2.Proofs.OnEvent.Pointwise
public import YMFlow.Lib.Taylor.Taylor03

/-!
# OnEvent: the three forms of the derivatives

The iterated derivatives `itD` along a list of directions, the derivatives `dirDeriv` along slices, and the
derivatives in the Gaussian variable: `∂^L_B E[𝓡(JB+Z)] = Σ_{e'} Π J(e'_i,e_i) E[∂_{e'}𝓡(JB+Z)]` (09:40).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow

section Gen

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E}

theorem itD_ofFn {f : E → ℝ} : ∀ {j : ℕ} (w : Fin j → ι) {x : E}, ContDiffAt ℝ j f x →
    itD v f (List.ofFn w) x = iteratedFDeriv ℝ j f x fun i => v (w i)
  | 0, w, x, _ => by simp [itD]
  | j + 1, w, x, h => by
    have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ (j + 1 : ℕ) f y := h.eventually (by simp)
    have he : itD v f (List.ofFn fun i => w i.succ) =ᶠ[nhds x]
        fun y => iteratedFDeriv ℝ j f y fun i => v (w i.succ) := by
      filter_upwards [hev] with y hy
      exact itD_ofFn (fun i => w i.succ) (hy.of_le (by exact_mod_cast Nat.le_succ j))
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      h.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
    have hc : fderiv ℝ (fun y => iteratedFDeriv ℝ j f y fun i => v (w i.succ)) x (v (w 0)) =
        fderiv ℝ (iteratedFDeriv ℝ j f) x (v (w 0)) fun i => v (w i.succ) := by
      have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ fun i => v (w i.succ)).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv
      exact congrArg (fun g : E →L[ℝ] ℝ => g (v (w 0))) this
    rw [List.ofFn_succ]
    simp only [itD]
    rw [he.fderiv_eq, hc, iteratedFDeriv_succ_apply_left]
    rfl

end Gen

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The derivative along a slice, in fixed directions. -/
theorem dirDeriv_eq_itD {F : Field (Torus Lc) (Lie N) → ℝ} {j : ℕ} {A : Field (Torus Lc) (Lie N)}
    (hF : ContDiffAt ℝ j F A) (es : Fin j → Link (Torus Lc)) (Xs : Fin j → Lie N) :
    dirDeriv F A es Xs = itD (fun i : Fin j => atLink (es i) (Xs i)) F (List.ofFn fun i : Fin j => i) A := by
  set T : (Fin j → ℝ) →L[ℝ] Field (Torus Lc) (Lie N) :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin j → ℝ) →L[ℝ] ℝ).smulRight (atLink (es i) (Xs i))
  have hT : ∀ t, T t = ∑ i, t i • atLink (es i) (Xs i) := fun t => by simp [T]
  have hT1 : ∀ i, T (Pi.single i 1) = atLink (es i) (Xs i) := fun i => by
    rw [hT, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
  have hF' : ContDiffAt ℝ j F (A + T 0) := by rw [map_zero, add_zero]; exact hF
  have h := itD_comp_affine (v := fun i : Fin j => (Pi.single i 1 : Fin j → ℝ)) T A (h := F) (x := 0)
    (List.ofFn fun i : Fin j => i) (by rw [List.length_ofFn]; exact hF')
  have hs : ContDiffAt ℝ j (fun t => F (A + T t)) 0 :=
    ContDiffAt.comp (g := F) (f := fun t => A + T t) 0 hF' (contDiffAt_const.add T.contDiff.contDiffAt)
  rw [itD_ofFn (v := fun i : Fin j => (Pi.single i 1 : Fin j → ℝ)) (fun i => i) hs, map_zero, add_zero] at h
  simp only [hT1] at h
  rw [← h, dirDeriv]
  simp only [hT]

/-- The derivatives in the coordinates of the coarse field. -/
theorem itD_vC {F : Field (Torus Lc) (Lie N) → ℝ} {j : ℕ} {A : Field (Torus Lc) (Lie N)} (hF : ContDiffAt ℝ j F A)
    (w : Fin j → Cs Lc N) :
    itD vC F (List.ofFn w) A = dirDeriv F A (fun i => (w i).1) fun i => lieBasis N (w i).2 := by
  rw [dirDeriv_eq_itD hF, itD_ofFn _ hF, itD_ofFn _ hF]; rfl

/-- `fieldOfCoord` as a linear map. -/
def focL (Lf : ℕ+) (N : ℕ) : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) →L[ℝ] Field (Torus Lf) (Lie N) :=
  ∑ p : Link (Torus Lf) × LieIdx N,
    (EuclideanSpace.proj p : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) →L[ℝ] ℝ).smulRight
      (atLink p.1 (lieBasis N p.2))

theorem focL_apply (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) : focL Lf N x = fieldOfCoord x := by
  funext e
  simp only [focL, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    Finset.sum_apply, Pi.smul_apply, fieldOfCoord]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · exact Finset.sum_congr rfl fun a _ => by simp [atLink]
  · intro e' _ he
    exact Finset.sum_eq_zero fun a _ => by simp [atLink, he.symm]
  · simp

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {T : Link (Torus Lc) → Link (Torus Lf) → ℝ} {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}

/-- The Gaussian direction of `(T̄Z)_b` is the column `J(·,b)`. -/
theorem focL_vt (R : StepRel Γ J T K') (b : Cs Lc N) : focL Lf N (vt (covMatT (N := N) Γ) (tauT T b)) =
    ∑ e, J e b.1 • atLink e (lieBasis N b.2) := by
  rw [focL_apply]
  funext e
  rw [fieldOfCoord, Finset.sum_apply, Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single b.2]
    · rw [Pi.smul_apply, atLink, Pi.single_eq_same]
      congr 1
      simp only [vt, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (e, b.2)]
      · have a1 : ∑ i, tauT T b i * covMatT (N := N) Γ i (e, b.2) = ∑ x, T b.1 x * Γ x e := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single b.2 (fun a _ ha => by simp [tauT, ha]) (by simp)]
          simp [tauT, covMatT]
        rw [a1, sum_T_gamma R b.1 e]; simp
      · intro p _ hp
        simp [Ne.symm hp]
      · simp
    · intro a _ ha
      have : vt (covMatT (N := N) Γ) (tauT T b) (e, a) = 0 := by
        simp only [vt, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p = (e, a)
        · subst hp
          rw [Finset.sum_eq_zero, zero_mul]
          rintro ⟨x, c⟩ _
          by_cases hc : c = b.2
          · subst hc; simp [covMatT, Ne.symm ha]
          · simp [tauT, hc]
        · simp [Ne.symm hp]
      rw [this, zero_smul]
    · simp
  · intro e' _ he
    simp [atLink, he.symm]
  · simp

theorem ddL_eq_itD (G : Matrix (Link (Torus Lf) × LieIdx N) (Link (Torus Lf) × LieIdx N) ℝ)
    (τ : Cs Lc N → Link (Torus Lf) × LieIdx N → ℝ) (h : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) → ℝ)
    (L : List (Cs Lc N)) : ddL G τ h L = itD (fun b => vt G (τ b)) h L := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [ddL, ih]; rfl

/-- **The derivative of `B ↦ 𝓡(JB+Z)`** in terms of the derivatives of `𝓡`. -/
theorem ddL_eq_sum (R : StepRel Γ J T K') {j : ℕ} {H : Field (Torus Lf) (Lie N) → ℝ} (hH : ContDiff ℝ j H)
    (A : Field (Torus Lf) (Lie N)) (w : Fin j → Cs Lc N) (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) :
    ddL (covMatT (N := N) Γ) (tauT T) (fun x => H (A + fieldOfCoord x)) (List.ofFn w) x =
      ∑ es : Fin j → Link (Torus Lf), (∏ i, J (es i) (w i).1) *
        dirDeriv H (A + fieldOfCoord x) es fun i => lieBasis N (w i).2 := by
  rw [ddL_eq_itD]
  simp only [← focL_apply]
  rw [itD_comp_affine (focL Lf N) A _ (by rw [List.length_ofFn]; exact hH.contDiffAt), itD_ofFn _ hH.contDiffAt]
  simp only [focL_vt R]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, dirDeriv_eq_itD hH.contDiffAt, itD_ofFn _ hH.contDiffAt]

/-! ## Bounded derivatives -/

theorem opNorm_le_basis {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ ι) ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p : Fin j → ι, |M fun i => EuclideanSpace.single (p i) 1| ≤ B) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) ^ j * B := by
  refine M.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun i => ∑ p, v i p • EuclideanSpace.single p (1 : ℝ) := by
    funext i; ext q; simp [Pi.single_apply]
  conv_lhs => rw [hv, ContinuousMultilinearMap.map_sum]
  calc ‖∑ r : Fin j → ι, M fun i => v i (r i) • EuclideanSpace.single (r i) (1 : ℝ)‖
      ≤ ∑ _r : Fin j → ι, (∏ i, ‖v i‖) * B := norm_sum_le_of_le _ fun r _ => by
        rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
        exact mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (r i))
          (hB r) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring

/-- A function with bounded derivatives along the links has bounded derivatives in the Gaussian coordinates. -/
theorem bd_of_dirDeriv {H : Field (Torus Lf) (Lie N) → ℝ} {k : ℕ} (hH : ContDiff ℝ k H) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j, 1 ≤ j → j ≤ k → ∀ (A : Field (Torus Lf) (Lie N)) (es : Fin j → Link (Torus Lf)) (as : Fin j → LieIdx N),
      |dirDeriv H A es fun i => lieBasis N (as i)| ≤ M) (A : Field (Torus Lf) (Lie N)) :
    BD k fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) => H (A + fieldOfCoord x) := by
  have he : (fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) => H (A + fieldOfCoord x)) =
      fun x => H (A + focL Lf N x) := by funext x; rw [focL_apply]
  rw [he]
  refine ⟨hH.comp (contDiff_const.add (focL Lf N).contDiff), ∑ j ∈ range (k + 1),
    (Fintype.card (Link (Torus Lf) × LieIdx N) : ℝ) ^ j * M, fun j hj hjk x => ?_⟩
  have hj' : ContDiff ℝ j H := hH.of_le (by exact_mod_cast hjk)
  refine (opNorm_le_basis _ hM0 fun p => ?_).trans (Finset.single_le_sum
    (f := fun j => (Fintype.card (Link (Torus Lf) × LieIdx N) : ℝ) ^ j * M) (fun _ _ => by positivity)
    (mem_range.2 (Nat.lt_succ_of_le hjk)))
  have hcomp : ContDiffAt ℝ j (fun x => H (A + focL Lf N x)) x :=
    (hj'.comp (contDiff_const.add (focL Lf N).contDiff)).contDiffAt
  have h1 := itD_ofFn (v := fun p : Link (Torus Lf) × LieIdx N => EuclideanSpace.single p (1 : ℝ)) p hcomp
  have h2 := itD_comp_affine (v := fun p : Link (Torus Lf) × LieIdx N => EuclideanSpace.single p (1 : ℝ))
    (focL Lf N) A (h := H) (x := x) (List.ofFn p) (by rw [List.length_ofFn]; exact hj'.contDiffAt)
  have h3 : (fun q : Link (Torus Lf) × LieIdx N => focL Lf N (EuclideanSpace.single q (1 : ℝ))) = vC := by
    funext q
    simp only [focL, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, vC]
    rw [Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp)]
    simp
  rw [← h1, h2, h3, itD_vC hj'.contDiffAt]
  exact hM j hj hjk _ _ _

end YMFlow.M2.Proofs.OnEvent
