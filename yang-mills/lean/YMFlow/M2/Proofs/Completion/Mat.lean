module

public import YMFlow.M2.Proofs.Completion.Words
public import YMFlow.M2.Proofs.Completion.Multi
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart03

/-!
# Matrices, the projection onto the Lie algebra, and the factors of a word

The matrices carry the `L²` operator norm (`Matrix.Norms.L2Operator`), for which unitary matrices have
norm at most one. `prL` is the projection `V ↦ (V - V*)/2 - tr((V - V*)/2)/N` of the matrices onto the
Lie algebra (the `pr` of 06:434): real linear, equivariant under conjugation, `pr 1 = 0`, the identity on
the Lie algebra. `facF s U X a` is the factor of the step `s` in the holonomy of `exp(a)U`, a function of
the variables `a : X → Lie N` of a chart; `factor_bound` bounds its derivatives at `0` uniformly in `U`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow
open scoped Matrix.Norms.L2Operator ContDiff

variable {N : ℕ}

theorem contDiff_exp_mat : ContDiff ℝ ∞ (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt.of_le le_top

theorem norm_SU_le (U : SU N) : ‖(U : Lib.SUChart.Mat N)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have : (U : Lib.SUChart.Mat 0) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact zero_le_one
  · haveI : Nonempty (Fin N) := ⟨⟨0, h⟩⟩
    have hU : (U : Lib.SUChart.Mat N) ∈ unitary (Lib.SUChart.Mat N) := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
    exact (CStarRing.norm_of_mem_unitary hU).le

theorem norm_star_SU_le (U : SU N) : ‖star (U : Lib.SUChart.Mat N)‖ ≤ 1 := by
  have : star (U : Lib.SUChart.Mat N) = ((U⁻¹ : SU N) : Lib.SUChart.Mat N) := rfl
  rw [this]
  exact norm_SU_le _

theorem norm_one_mat_le : ‖(1 : Lib.SUChart.Mat N)‖ ≤ 1 := by
  have : (1 : Lib.SUChart.Mat N) = ((1 : SU N) : Lib.SUChart.Mat N) := rfl
  rw [this]
  exact norm_SU_le _

/-! ## The matrix of a Lie algebra element, the projection -/

/-- `X ↦ X.mat` as a real linear map. -/
def matLin : Lie N →ₗ[ℝ] Lib.SUChart.Mat N where
  toFun X := X.mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `X ↦ X.mat` as a continuous linear map. -/
def matL : Lie N →L[ℝ] Lib.SUChart.Mat N := LinearMap.toContinuousLinearMap matLin

theorem matL_apply (X : Lie N) : matL X = X.mat := rfl

/-- The skew-Hermitian part. -/
def skewPart (V : Lib.SUChart.Mat N) : Lib.SUChart.Mat N := (1 / 2 : ℂ) • (V - star V)

/-- The projection of a matrix onto the traceless skew-Hermitian matrices. -/
def prMat (V : Lib.SUChart.Mat N) : Lib.SUChart.Mat N := skewPart V - ((skewPart V).trace / N) • (1 : Lib.SUChart.Mat N)

theorem star_skewPart (V : Lib.SUChart.Mat N) : star (skewPart V) = -skewPart V := by
  simp only [skewPart, star_smul, star_sub, star_star]
  have : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [this, ← smul_neg, neg_sub]

theorem star_trace_skewPart (V : Lib.SUChart.Mat N) : star (skewPart V).trace = -(skewPart V).trace := by
  rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_skewPart,
    Matrix.trace_neg]

theorem prMat_mem (V : Lib.SUChart.Mat N) : prMat V ∈ lieSub N := by
  refine ⟨?_, ?_⟩
  · simp only [prMat, star_sub, star_skewPart, star_smul, star_one]
    have : star ((skewPart V).trace / (N : ℂ)) = -((skewPart V).trace / N) := by
      rw [star_div₀, star_trace_skewPart, neg_div]
      simp
    rw [this, neg_smul]
    abel
  · simp only [prMat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp [Matrix.trace]
    · have : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
      ring

/-- The projection as a real linear map. -/
def prLin : Lib.SUChart.Mat N →ₗ[ℝ] Lie N where
  toFun V := ⟨prMat V, prMat_mem V⟩
  map_add' V W := by
    apply Subtype.ext
    change prMat (V + W) = prMat V + prMat W
    simp only [prMat, skewPart, star_add, Matrix.trace_add, smul_sub, smul_add, add_div, add_smul,
      Matrix.trace_sub, Matrix.trace_smul, sub_div, sub_smul]
    abel
  map_smul' r V := by
    apply Subtype.ext
    change prMat (r • V) = r • prMat V
    have hr : ∀ A : Lib.SUChart.Mat N, r • A = (r : ℂ) • A := fun A => rfl
    rw [hr, hr]
    have h1 : star ((r : ℂ) • V) = (r : ℂ) • star V := by
      rw [star_smul]
      congr 1
      simp
    have h2 : skewPart ((r : ℂ) • V) = (r : ℂ) • skewPart V := by
      rw [skewPart, skewPart, h1, ← smul_sub, smul_comm]
    rw [prMat, prMat, h2, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, ← smul_smul, ← smul_sub]

/-- The projection `pr` (06:434) as a continuous linear map. -/
def prL : Lib.SUChart.Mat N →L[ℝ] Lie N := LinearMap.toContinuousLinearMap prLin

theorem prL_matL (X : Lie N) : prL (matL X) = X := by
  apply Subtype.ext
  change prMat X.mat = X.mat
  have hs : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
  have ht : X.mat.trace = 0 := (X : ↥(lieSub N)).2.2
  have h1 : skewPart X.mat = X.mat := by
    rw [skewPart, hs, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  simp [prMat, h1, ht]

theorem prL_one : prL (1 : Lib.SUChart.Mat N) = 0 := by
  apply Subtype.ext
  change prMat 1 = 0
  simp [prMat, skewPart]

/-- `pr(W V W⁻¹) = Ad_W pr(V)`. -/
theorem prL_conj (W : SU N) (V : Lib.SUChart.Mat N) :
    prL ((W : Lib.SUChart.Mat N) * V * star (W : Lib.SUChart.Mat N)) = adSU W (prL V) := by
  apply Subtype.ext
  change prMat ((W : Lib.SUChart.Mat N) * V * star (W : Lib.SUChart.Mat N)) = (W : Lib.SUChart.Mat N) * prMat V * star (W : Lib.SUChart.Mat N)
  have hWW : star (W : Lib.SUChart.Mat N) * (W : Lib.SUChart.Mat N) = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hWW' : (W : Lib.SUChart.Mat N) * star (W : Lib.SUChart.Mat N) = 1 :=
    Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have h1 : skewPart ((W : Lib.SUChart.Mat N) * V * star (W : Lib.SUChart.Mat N)) =
      (W : Lib.SUChart.Mat N) * skewPart V * star (W : Lib.SUChart.Mat N) := by
    simp only [skewPart, star_mul, star_star, mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul]
  have h2 : ((W : Lib.SUChart.Mat N) * skewPart V * star (W : Lib.SUChart.Mat N)).trace = (skewPart V).trace := by
    rw [Matrix.trace_mul_cycle, hWW, one_mul]
  rw [prMat, prMat, h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hWW']

/-! ## The factors of a word -/

/-- The factor of the step `s` in the holonomy of `exp(A)U`, as a matrix. -/
def facM (s : Step) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N)) : Lib.SUChart.Mat N :=
  if s.2 then NormedSpace.exp (A s.1).mat * (U s.1 : Lib.SUChart.Mat N)
  else star (U s.1 : Lib.SUChart.Mat N) * NormedSpace.exp (-(A s.1)).mat

theorem coe_wordHol_expMul (U : Field ℤ (SU N)) (A : Field ℤ (Lie N)) :
    ∀ w : List Step, ((wordHol w (expMul A U) : SU N) : Lib.SUChart.Mat N) = (w.map fun s => facM s U A).prod
  | [] => rfl
  | s :: w => by
    rw [wordHol_cons, List.map_cons, List.prod_cons, ← coe_wordHol_expMul U A w]
    change ((stepVal (expMul A U) s : SU N) : Lib.SUChart.Mat N) * _ = _
    congr 1
    obtain ⟨e, b⟩ := s
    cases b
    · simp only [stepVal, Bool.false_eq_true, if_false, expMul, facM, mul_inv_rev, ← Lib.SUChart.expSU_neg]
      rfl
    · rfl

/-- The coordinate `a ↦ (extendZero X a)_e` as a continuous linear map. -/
def extL (X : Finset (Link ℤ)) (e : Link ℤ) : (X → Lie N) →L[ℝ] Lie N :=
  if h : e ∈ X then ContinuousLinearMap.proj (⟨e, h⟩ : X) else 0

theorem extL_apply (X : Finset (Link ℤ)) (e : Link ℤ) (a : X → Lie N) :
    extL X e a = extendZero X a e := by
  unfold extL extendZero
  split_ifs <;> rfl

theorem norm_extL_le (X : Finset (Link ℤ)) (e : Link ℤ) : ‖(extL X e : (X → Lie N) →L[ℝ] Lie N)‖ ≤ 1 := by
  unfold extL
  split_ifs
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      simpa using norm_le_pi_norm a _
  · rw [ContinuousLinearMap.opNorm_zero]
    exact zero_le_one

/-- The linear part of the factor of a step. -/
def stepT (X : Finset (Link ℤ)) (s : Step) : (X → Lie N) →L[ℝ] Lib.SUChart.Mat N :=
  if s.2 then matL ∘L extL X s.1 else -(matL ∘L extL X s.1)

/-- The multiplication by the constant part of the factor of a step. -/
def stepC (U : Field ℤ (SU N)) (s : Step) : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N :=
  if s.2 then (ContinuousLinearMap.mul ℝ (Lib.SUChart.Mat N)).flip (U s.1 : Lib.SUChart.Mat N)
  else ContinuousLinearMap.mul ℝ (Lib.SUChart.Mat N) (star (U s.1 : Lib.SUChart.Mat N))

/-- The factor of the step `s` as a function of the variables of the chart. -/
def facF (s : Step) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) : (X → Lie N) → Lib.SUChart.Mat N :=
  fun a => facM s U (extendZero X a)

theorem facF_eq (s : Step) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) :
    facF s U X = stepC U s ∘ ((fun A : Lib.SUChart.Mat N => NormedSpace.exp A) ∘ stepT X s) := by
  funext a
  obtain ⟨e, b⟩ := s
  cases b
  · show star (U e : Lib.SUChart.Mat N) * NormedSpace.exp (-(extendZero X a e)).mat =
      star (U e : Lib.SUChart.Mat N) * NormedSpace.exp (-(matL (extL X e a)))
    rw [extL_apply, matL_apply, Lib.SUChart.lie_mat_neg]
  · show NormedSpace.exp (extendZero X a e).mat * (U e : Lib.SUChart.Mat N) =
      NormedSpace.exp (matL (extL X e a)) * (U e : Lib.SUChart.Mat N)
    rw [extL_apply, matL_apply]

theorem contDiff_facF (s : Step) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) :
    ContDiff ℝ ∞ (facF s U X) := by
  rw [facF_eq]
  exact (stepC U s).contDiff.comp (contDiff_exp_mat.comp (stepT X s).contDiff)

theorem norm_stepC_le (U : Field ℤ (SU N)) (s : Step) : ‖stepC U s‖ ≤ 1 := by
  unfold stepC
  split_ifs
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    exact (norm_mul_le _ _).trans (by
      have := norm_SU_le (U s.1)
      nlinarith [norm_nonneg x, norm_nonneg (U s.1 : Lib.SUChart.Mat N)])
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp only [ContinuousLinearMap.mul_apply']
    exact (norm_mul_le _ _).trans (by
      have := norm_star_SU_le (U s.1)
      nlinarith [norm_nonneg x, norm_nonneg (star (U s.1 : Lib.SUChart.Mat N))])

theorem norm_stepT_le (X : Finset (Link ℤ)) (s : Step) :
    ‖(stepT X s : (X → Lie N) →L[ℝ] Lib.SUChart.Mat N)‖ ≤ ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ := by
  have h : ‖matL ∘L (extL X s.1 : (X → Lie N) →L[ℝ] Lie N)‖ ≤ ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_extL_le X s.1))
  unfold stepT
  split_ifs
  · exact h
  · rwa [ContinuousLinearMap.opNorm_neg]

/-- The constant of the bounds of the factors: `1 + Σ_{a ≤ j} ‖D^a exp(0)‖ ‖mat‖^a`. -/
def Kc (N j : ℕ) : ℝ :=
  1 + ∑ a ∈ Finset.range (j + 1),
    ‖iteratedFDeriv ℝ a (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) 0‖ *
      ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ ^ a

theorem one_le_Kc (N j : ℕ) : 1 ≤ Kc N j := by
  unfold Kc
  have : 0 ≤ ∑ a ∈ Finset.range (j + 1),
      ‖iteratedFDeriv ℝ a (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) 0‖ *
        ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ ^ a :=
    Finset.sum_nonneg fun a _ => by positivity
  linarith

theorem norm_iteratedFDeriv_expT {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] Lib.SUChart.Mat N) (a : ℕ) :
    ‖iteratedFDeriv ℝ a ((fun A : Lib.SUChart.Mat N => NormedSpace.exp A) ∘ T) 0‖ ≤
      ‖iteratedFDeriv ℝ a (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) 0‖ * ‖T‖ ^ a := by
  have h2 : iteratedFDeriv ℝ a ((fun A : Lib.SUChart.Mat N => NormedSpace.exp A) ∘ T) 0 =
      (iteratedFDeriv ℝ a (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) (T 0)).compContinuousLinearMap
        fun _ => T :=
    T.iteratedFDeriv_comp_right contDiff_exp_mat 0 (by exact_mod_cast le_top)
  rw [h2, map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_iteratedFDeriv_facF_le (s : Step) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) (a : ℕ) :
    ‖iteratedFDeriv ℝ a (facF s U X) 0‖ ≤
      ‖iteratedFDeriv ℝ a (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) 0‖ *
        ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ ^ a := by
  rw [facF_eq]
  have h1 := (stepC U s).norm_iteratedFDeriv_comp_left (n := a) (x := 0)
    ((contDiff_exp_mat.comp (stepT X s).contDiff).contDiffAt) (by exact_mod_cast le_top)
  refine h1.trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_stepC_le U s)).trans ?_
  refine (norm_iteratedFDeriv_expT (stepT X s) a).trans ?_
  gcongr
  exact norm_stepT_le X s

theorem norm_facF_zero_le (s : Step) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) :
    ‖facF s U X 0‖ ≤ 1 := by
  have h0 : extendZero X (0 : X → Lie N) = 0 := by
    funext e
    simp [extendZero]
  obtain ⟨e, b⟩ := s
  cases b
  · show ‖star (U e : Lib.SUChart.Mat N) * NormedSpace.exp (-(extendZero X (0 : X → Lie N) e : Lie N)).mat‖ ≤ 1
    rw [h0, Pi.zero_apply, neg_zero, Lib.SUChart.mat_zero, NormedSpace.exp_zero, mul_one]
    exact norm_star_SU_le _
  · show ‖NormedSpace.exp (extendZero X (0 : X → Lie N) e : Lie N).mat * (U e : Lib.SUChart.Mat N)‖ ≤ 1
    rw [h0, Pi.zero_apply, Lib.SUChart.mat_zero, NormedSpace.exp_zero, one_mul]
    exact norm_SU_le _

/-- **The bound of the factors**, uniform in the field: `‖D^a facF(0)‖ ≤ K^a` for `a ≤ j`. -/
theorem factor_bound (s : Step) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) (j a : ℕ) (ha : a ≤ j) :
    ‖iteratedFDeriv ℝ a (facF s U X) 0‖ ≤ Kc N j ^ a := by
  have hK := one_le_Kc N j
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero, pow_zero]
    exact norm_facF_zero_le s U X
  · have h5 : ‖iteratedFDeriv ℝ a (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) 0‖ *
        ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ ^ a ≤ Kc N j - 1 := by
      unfold Kc
      rw [add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun a => ‖iteratedFDeriv ℝ a
        (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) 0‖ * ‖(matL : Lie N →L[ℝ] Lib.SUChart.Mat N)‖ ^ a)
        (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
    refine (norm_iteratedFDeriv_facF_le s U X a).trans ?_
    refine (show _ ≤ Kc N j by linarith).trans (le_self_pow₀ hK (by omega))

/-! ## The factors at the flat field -/

theorem facF_one_zero (s : Step) (X : Finset (Link ℤ)) : facF s (1 : Field ℤ (SU N)) X 0 = 1 := by
  obtain ⟨e, b⟩ := s
  cases b <;> simp [facF, facM, extendZero, Lib.SUChart.mat_zero, NormedSpace.exp_zero]

theorem stepC_one (s : Step) : stepC (1 : Field ℤ (SU N)) s = ContinuousLinearMap.id ℝ (Lib.SUChart.Mat N) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨e, b⟩ := s
  cases b <;> simp [stepC]

theorem hasFDerivAt_facF_one (s : Step) (X : Finset (Link ℤ)) :
    HasFDerivAt (facF s (1 : Field ℤ (SU N)) X) (stepT X s) 0 := by
  rw [facF_eq, stepC_one]
  have h1 : HasFDerivAt (fun A : Lib.SUChart.Mat N => NormedSpace.exp A) (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N) (stepT X s 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ)
  have h2 := h1.comp (0 : X → Lie N) (stepT X s).hasFDerivAt
  have h3 : (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N).comp (stepT X s) = stepT X s := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [h3] at h2
  exact h2

end YMFlow.M2.Proofs.Completion
