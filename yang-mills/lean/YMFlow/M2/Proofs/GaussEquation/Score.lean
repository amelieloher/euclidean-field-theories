module

public import YMFlow.M2.Proofs.GaussEquation.Conc
public import YMFlow.M2.Proofs.GaussEquation.Poly
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the score identity of the law of `JB + Z`

Gaussian integration by parts (Fact 2.3(b), `ibp`) in the coordinates `x` of `Z = T x`:
`E[x_{(e,α)} Φ(J0 + Tx)] = Σ_{e'} Γ(e,e') E[DΦ(J0 + Tx)(1_{e'} t_α)]`, and with `M Γ = 1` on the free links,
`E[(Σ_{e'} M(e₀,e')⟨(A - J0)_{e'}, t_α⟩) Φ(A)] = E[⟨∂_{e₀}Φ(A), t_α⟩]` over `A = J0 + Z` (09:137-139: the density
of the law of `JB + Z` is proportional to `exp(-½⟨A-JB, M(A-JB)⟩)` on the fields which vanish on `𝒯`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L : ℕ+} {b : ℕ}

theorem coord_eq (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) (e : Link (Torus L))
    (α : LieIdx N) : inner ℝ (fieldOfCoord x e) (lieBasis N α) = x (e, α) := by
  unfold fieldOfCoord
  rw [sum_inner]
  simp only [inner_smul_left, (lieBasis N).inner_eq_ite]
  simp

theorem PG.both {E V : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup V] {g : E → ℝ}
    {g' : E → V} (hg : PG g) (hg' : PG g') :
    ∃ (C : ℝ) (k : ℕ), ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ k ∧ ‖g' x‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨C, k, hb⟩ := hg
  obtain ⟨C', k', hb'⟩ := hg'
  have hC := PG.nonneg hb
  have hC' := PG.nonneg hb'
  refine ⟨C + C', k + k', fun x => ⟨?_, ?_⟩⟩
  · have h1 := hb x
    rw [Real.norm_eq_abs] at h1
    have h2 : C * (1 + ‖x‖) ^ k ≤ C * (1 + ‖x‖) ^ (k + k') :=
      mul_le_mul_of_nonneg_left (pow_le_pow_add x k k') hC
    have h3 : 0 ≤ C' * (1 + ‖x‖) ^ (k + k') := by positivity
    linarith
  · have h1 := hb' x
    have h2 : C' * (1 + ‖x‖) ^ k' ≤ C' * (1 + ‖x‖) ^ (k + k') :=
      mul_le_mul_of_nonneg_left (by rw [add_comm k]; exact pow_le_pow_add x k' k) hC'
    have h3 : 0 ≤ C * (1 + ‖x‖) ^ (k + k') := by positivity
    linarith

/-- Gaussian integration by parts in the coordinates. -/
theorem score_core {Γ : Link (Torus L) → Link (Torus L) → ℝ} (hS : (covMatT (N := N) Γ).PosSemidef)
    (Φ : Field (Torus L) (Lie N) → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hP0 : PG Φ) (hP1 : PG (fderiv ℝ Φ))
    (J0 : Field (Torus L) (Lie N)) (e : Link (Torus L)) (α : LieIdx N) :
    ∫ x, x (e, α) * Φ (J0 + Lib.Graphs.Tcl N L x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
      ∑ e', Γ e e' * ∫ x, fderiv ℝ Φ (J0 + Lib.Graphs.Tcl N L x) (atLink e' (lieBasis N α))
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  classical
  set T := Lib.Graphs.Tcl N L
  set φ : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → ℝ := fun x => Φ (J0 + T x) with hφ
  have hφc : ContDiff ℝ 1 φ := hΦ.comp (contDiff_const.add T.contDiff)
  have hdφ : ∀ x, fderiv ℝ φ x = (fderiv ℝ Φ (J0 + T x)).comp T := fun x =>
    (((hΦ.differentiable one_ne_zero) (J0 + T x)).hasFDerivAt.comp x (T.hasFDerivAt.const_add J0)).fderiv
  have hP0' : PG φ := hP0.comp_affine J0 T
  have hP1' : PG (fun x => fderiv ℝ φ x) := by
    simp_rw [hdφ]
    exact (hP1.comp_affine J0 T).of_le ‖T‖ (norm_nonneg T) fun x => by
      rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le _ _
  obtain ⟨C, k, hb⟩ := PG.both hP0' hP1'
  have h := Lib.Gaussian.ibp 0 hS φ hφc C k hb (e, α)
  simp only [PiLp.zero_apply, sub_zero] at h
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_eq_single α]
  · simp only [covMatT, if_true]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show fderiv ℝ φ x _ = _
    rw [hdφ, ContinuousLinearMap.comp_apply, Lib.Graphs.Tcl_single]
  · intro a _ ha
    simp [covMatT, Ne.symm ha]
  · simp

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  (hsym : ∀ e e', Γ e e' = Γ e' e) {M : Matrix (FreeT b L) (FreeT b L) ℝ}
  (hMΓ : ∀ e₀ e'' : FreeT b L, ∑ e', M e₀ e' * Γ e'.1 e''.1 = if e₀ = e'' then 1 else 0)
  {J0 : Field (Torus L) (Lie N)} (hJ0 : ∀ e, inTreeT b e → J0 e = 0)

include hS hΓt hsym hMΓ hJ0 in
/-- **The score identity** (09:137-139): for `Φ` with `Φ ∘ zeroTree` of class `C¹`, of polynomial growth with
its derivative, `E[s_{(e₀,α)} Φ] = E[⟨∂_{e₀}Φ, t_α⟩]`, `s_{(e₀,α)}(A) = Σ_{e'} M(e₀,e')⟨(A - J0)_{e'}, t_α⟩`. -/
theorem score (Φ : Field (Torus L) (Lie N) → ℝ) (hΦ : ContDiff ℝ 1 (fun A => Φ (zeroTree b A)))
    (hP0 : PG (fun A => Φ (zeroTree b A))) (hP1 : PG (fderiv ℝ (fun A => Φ (zeroTree b A))))
    (e₀ : FreeT b L) (α : LieIdx N) :
    Integrable (fun x => (∑ e' : FreeT b L, M e₀ e' *
        inner ℝ ((J0 + fieldOfCoord x - J0) e'.1) (lieBasis N α)) * Φ (J0 + fieldOfCoord x))
      (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    Integrable (fun x => inner ℝ (coordGrad Φ (J0 + fieldOfCoord x) e₀.1) (lieBasis N α))
      (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    ∫ x, (∑ e' : FreeT b L, M e₀ e' *
        inner ℝ ((J0 + fieldOfCoord x - J0) e'.1) (lieBasis N α)) * Φ (J0 + fieldOfCoord x)
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
    ∫ x, inner ℝ (coordGrad Φ (J0 + fieldOfCoord x) e₀.1) (lieBasis N α)
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set Φz := fun A => Φ (zeroTree b A)
  have hd : ∀ y, DifferentiableAt ℝ Φz y := fun y => (hΦ.differentiable one_ne_zero) y
  have hcd : Continuous (fderiv ℝ Φz) := hΦ.continuous_fderiv one_ne_zero
  -- the a.e. forms
  have hL : ∀ᵐ x ∂μ, (∑ e' : FreeT b L, M e₀ e' *
      inner ℝ ((J0 + fieldOfCoord x - J0) e'.1) (lieBasis N α)) * Φ (J0 + fieldOfCoord x) =
      ∑ e' : FreeT b L, M e₀ e' * (x (e'.1, α) * Φz (J0 + Lib.Graphs.Tcl N L x)) := by
    filter_upwards [ae_T Γ hS hΓt] with x hx
    have hz : zeroTree b (J0 + Lib.Graphs.Tcl N L x) = J0 + Lib.Graphs.Tcl N L x := Lib.Graphs.zeroTree_eq_self fun e he => by
      simp [hJ0 e he, hx e he]
    simp only [Φz, hz, add_sub_cancel_left, coord_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e' _ => by rw [Lib.Graphs.Tcl_apply]; ring
  have hR : ∀ᵐ x ∂μ, inner ℝ (coordGrad Φ (J0 + fieldOfCoord x) e₀.1) (lieBasis N α) =
      fderiv ℝ Φz (J0 + Lib.Graphs.Tcl N L x) (atLink e₀.1 (lieBasis N α)) := by
    filter_upwards [ae_T Γ hS hΓt] with x hx
    have hv : ∀ e, inTreeT b e → (J0 + Lib.Graphs.Tcl N L x) e = 0 := fun e he => by simp [hJ0 e he, hx e he]
    rw [real_inner_comm, ← Lib.Graphs.Tcl_apply, Lib.Graphs.coordGrad_zeroTree b Φ hv e₀.2, Lib.Taylor.inner_coordGrad' (hd _)]
  -- integrability
  have hIc : ∀ e' : Link (Torus L), Integrable (fun x => x (e', α) * Φz (J0 + Lib.Graphs.Tcl N L x)) μ := by
    intro e'
    refine integrable_of_PG μ ?_ ?_
    · exact ((PiLp.continuous_apply 2 _ (e', α)).mul
        (hΦ.continuous.comp (continuous_const.add (Lib.Graphs.Tcl N L).continuous))).aestronglyMeasurable
    · exact (PG.id'.of_le 1 zero_le_one fun x => by rw [one_mul]; exact PiLp.norm_apply_le x _).mul
        (hP0.comp_affine J0 (Lib.Graphs.Tcl N L))
  have hID : ∀ e' : Link (Torus L), Integrable
      (fun x => fderiv ℝ Φz (J0 + Lib.Graphs.Tcl N L x) (atLink e' (lieBasis N α))) μ := by
    intro e'
    refine integrable_of_PG μ ?_ ((hP1.comp_affine J0 (Lib.Graphs.Tcl N L)).clm_apply _)
    exact ((hcd.comp (continuous_const.add (Lib.Graphs.Tcl N L).continuous)).clm_apply
      continuous_const).aestronglyMeasurable
  have hLi : Integrable (fun x => ∑ e' : FreeT b L, M e₀ e' * (x (e'.1, α) * Φz (J0 + Lib.Graphs.Tcl N L x))) μ :=
    integrable_finsetSum _ fun e' _ => (hIc e'.1).const_mul _
  refine ⟨hLi.congr (hL.mono fun x hx => hx.symm), (hID e₀.1).congr (hR.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hL, integral_congr_ae hR, integral_finsetSum _ fun e' _ => (hIc e'.1).const_mul _]
  have hcore := fun e' : Link (Torus L) => score_core hS Φz hΦ hP0 hP1 J0 e' α
  rw [Finset.sum_congr rfl fun e' _ => by rw [integral_const_mul, hcore e'.1]]
  -- `Σ_{e'} M(e₀,e') Σ_{e''} Γ(e',e'') I(e'') = I(e₀)`
  set I : Link (Torus L) → ℝ := fun e'' => ∫ x, fderiv ℝ Φz (J0 + Lib.Graphs.Tcl N L x)
    (atLink e'' (lieBasis N α)) ∂μ
  have h1 : ∀ e' : FreeT b L, ∑ e'', Γ e'.1 e'' * I e'' = ∑ e'' : FreeT b L, Γ e'.1 e''.1 * I e''.1 :=
    fun e' => Lib.Series.sum_free b (fun e'' => Γ e'.1 e'' * I e'') fun e'' he'' => by
      rw [hsym, hΓt e'' he'', zero_mul]
  have h3 : ∀ e' : FreeT b L, M e₀ e' * ∑ e'', Γ e'.1 e'' * I e'' =
      ∑ e'' : FreeT b L, M e₀ e' * (Γ e'.1 e''.1 * I e''.1) := fun e' => by
    rw [h1 e', Finset.mul_sum]
  rw [Finset.sum_congr rfl fun e' _ => h3 e', Finset.sum_comm]
  have h2 : ∀ e'' : FreeT b L, ∑ e' : FreeT b L, M e₀ e' * (Γ e'.1 e''.1 * I e''.1) =
      (if e₀ = e'' then 1 else 0) * I e''.1 := fun e'' => by
    rw [← hMΓ e₀ e'', Finset.sum_mul]
    exact Finset.sum_congr rfl fun e' _ => by ring
  rw [Finset.sum_congr rfl fun e'' _ => h2 e'']
  rw [Finset.sum_eq_single e₀ (fun e'' _ h => by rw [if_neg (Ne.symm h), zero_mul])
    (fun h => absurd (Finset.mem_univ e₀) h)]
  simp [I]

end YMFlow.M2.Proofs.GaussEquation
