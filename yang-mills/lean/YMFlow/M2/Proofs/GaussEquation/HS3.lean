module

public import YMFlow.M2.Proofs.GaussEquation.HS2
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the integration by parts for a vector field (09:137-139)

`E[G(⟨Γ⁻¹(A-J0), 𝖷⟩ - Σ_e ∂_e·𝖷_e)] = E[Σ_e ⟨∂_eG, 𝖷_e⟩]` over `A = J0 + Z`: the score identity (`score`) with
`Φ = G⟨𝖷_e, t_α⟩`, summed over the free links `e` and the basis `t_α`.
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L : ℕ+} {b : ℕ}

variable {X : Field (Torus L) (Lie N) → Field (Torus L) (Lie N)} {G : Field (Torus L) (Lie N) → ℝ}
  (hXc : ContDiff ℝ 1 (fun A => X (zeroTree b A))) (hGc : ContDiff ℝ 1 (fun A => G (zeroTree b A)))
  (hX0 : PG (fun A => X (zeroTree b A))) (hX1 : PG (fderiv ℝ (fun A => X (zeroTree b A))))
  (hG0 : PG (fun A => G (zeroTree b A))) (hG1 : PG (fderiv ℝ (fun A => G (zeroTree b A))))

include hXc hGc hX0 hX1 hG0 hG1 in
theorem phi_facts (e : Link (Torus L)) (t : Lie N) :
    ContDiff ℝ 1 (fun A => G (zeroTree b A) * inner ℝ (X (zeroTree b A) e) t) ∧
      PG (fun A => G (zeroTree b A) * inner ℝ (X (zeroTree b A) e) t) ∧
      PG (fderiv ℝ (fun A => G (zeroTree b A) * inner ℝ (X (zeroTree b A) e) t)) := by
  set Lc : Field (Torus L) (Lie N) →L[ℝ] ℝ :=
    (innerSL ℝ t).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e)
  have hψ : (fun A => inner ℝ (X (zeroTree b A) e) t) = fun A => Lc (X (zeroTree b A)) :=
    funext fun A => by
      simp only [Lc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]
      rw [real_inner_comm]
  have hψc : ContDiff ℝ 1 (fun A => inner ℝ (X (zeroTree b A) e) t) := by
    rw [hψ]; exact Lc.contDiff.comp hXc
  have hψ0 : PG (fun A => inner ℝ (X (zeroTree b A) e) t) := by
    rw [hψ]; exact hX0.clm Lc
  have hψ1 : PG (fderiv ℝ (fun A => inner ℝ (X (zeroTree b A) e) t)) := by
    rw [hψ]; exact PG_fderiv_clm_comp Lc (hXc.differentiable one_ne_zero) hX1
  exact ⟨hGc.mul hψc, hG0.mul hψ0, PG_fderiv_mul (hGc.differentiable one_ne_zero)
    (hψc.differentiable one_ne_zero) hG0 hψ0 hG1 hψ1⟩

/-- The divergence term with the derivatives of `𝖷 ∘ zeroTree`. -/
def divZ (X : Field (Torus L) (Lie N) → Field (Torus L) (Lie N)) (G : Field (Torus L) (Lie N) → ℝ)
    (A : Field (Torus L) (Lie N)) : ℝ :=
  G (zeroTree b A) * ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
    (fderiv ℝ (fun A => X (zeroTree b A)) A (atLink e.1 (lieBasis N a)) e.1)

include hXc hGc hX1 hG0 in
theorem divZ_facts : Continuous (divZ (b := b) X G) ∧ PG (divZ (b := b) X G) := by
  have hc1 := hXc.continuous_fderiv one_ne_zero
  have hP : ∀ (e : FreeT b L) (a : LieIdx N), PG (fun A => inner ℝ (lieBasis N a)
      (fderiv ℝ (fun A => X (zeroTree b A)) A (atLink e.1 (lieBasis N a)) e.1)) := fun e a =>
    (PG.const _).inner_left ((hX1.clm_apply _).apply_pi e.1)
  have hC : ∀ (e : FreeT b L) (a : LieIdx N), Continuous (fun A => inner ℝ (lieBasis N a)
      (fderiv ℝ (fun A => X (zeroTree b A)) A (atLink e.1 (lieBasis N a)) e.1)) := fun e a =>
    continuous_const.inner ((continuous_apply e.1).comp (hc1.clm_apply continuous_const))
  refine ⟨hGc.continuous.mul (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ => hC e a),
    hG0.mul (PG.sum _ fun e _ => PG.sum _ fun a _ => hP e a)⟩

theorem divZ_eq (hXd : Differentiable ℝ (fun A => X (zeroTree b A))) {A : Field (Torus L) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) :
    G A * ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
      (fderiv ℝ (fun Y : Lie N => X (A + atLink e.1 Y) e.1) 0 (lieBasis N a)) = divZ (b := b) X G A := by
  unfold divZ
  rw [Lib.Graphs.zeroTree_eq_self hA]
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e.1).hasFDerivAt.comp
    (0 : Lie N) (hasFDerivAt_line hXd hA e.2))
  have h2 : fderiv ℝ (fun Y : Lie N => X (A + atLink e.1 Y) e.1) 0 =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e.1).comp
        ((fderiv ℝ (fun A => X (zeroTree b A)) A).comp (Lib.Taylor.alink N L e.1)) := h.fderiv
  rw [h2]
  rfl

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  (hsym : ∀ e e', Γ e e' = Γ e' e) {M : Matrix (FreeT b L) (FreeT b L) ℝ}
  (hMΓ : ∀ e₀ e'' : FreeT b L, ∑ e', M e₀ e' * Γ e'.1 e''.1 = if e₀ = e'' then 1 else 0)
  {J0 : Field (Torus L) (Lie N)} (hJ0 : ∀ e, inTreeT b e → J0 e = 0)

include hS hΓt hsym hMΓ hJ0 hXc hGc hX0 hX1 hG0 hG1 in
/-- **The integration by parts for a vector field** (09:137-139). -/
theorem hs_ibp :
    Integrable (fun x => (fun A => G A *
        ((∑ e : FreeT b L, ∑ e' : FreeT b L, M e e' * inner ℝ ((A - J0) e'.1) (X A e.1)) -
          ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun Y : Lie N => X (A + atLink e.1 Y) e.1) 0 (lieBasis N a))))
        (J0 + fieldOfCoord x)) (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    Integrable (fun x => (fun A => ∑ e : FreeT b L, inner ℝ (coordGrad G A e.1) (X A e.1))
        (J0 + fieldOfCoord x)) (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    ∫ x, (fun A => G A *
        ((∑ e : FreeT b L, ∑ e' : FreeT b L, M e e' * inner ℝ ((A - J0) e'.1) (X A e.1)) -
          ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun Y : Lie N => X (A + atLink e.1 Y) e.1) 0 (lieBasis N a))))
        (J0 + fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
      ∫ x, (fun A => ∑ e : FreeT b L, inner ℝ (coordGrad G A e.1) (X A e.1))
        (J0 + fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  classical
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  have hXd := hXc.differentiable one_ne_zero
  have hGd := hGc.differentiable one_ne_zero
  have hsc := fun (e : FreeT b L) (α : LieIdx N) => score hS hΓt hsym hMΓ hJ0
    (fun A => G A * inner ℝ (X A e.1) (lieBasis N α)) (phi_facts hXc hGc hX0 hX1 hG0 hG1 e.1 _).1
    (phi_facts hXc hGc hX0 hX1 hG0 hG1 e.1 _).2.1 (phi_facts hXc hGc hX0 hX1 hG0 hG1 e.1 _).2.2 e α
  set S1 : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → ℝ := fun x => ∑ e : FreeT b L, ∑ α : LieIdx N,
    (∑ e' : FreeT b L, M e e' * inner ℝ ((J0 + fieldOfCoord x - J0) e'.1) (lieBasis N α)) *
      (G (J0 + fieldOfCoord x) * inner ℝ (X (J0 + fieldOfCoord x) e.1) (lieBasis N α)) with hS1
  set S2 : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → ℝ := fun x => ∑ e : FreeT b L, ∑ α : LieIdx N,
    inner ℝ (coordGrad (fun A => G A * inner ℝ (X A e.1) (lieBasis N α)) (J0 + fieldOfCoord x) e.1)
      (lieBasis N α) with hS2
  set D : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → ℝ := fun x => G (J0 + fieldOfCoord x) *
    ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
      (fderiv ℝ (fun Y : Lie N => X (J0 + fieldOfCoord x + atLink e.1 Y) e.1) 0 (lieBasis N a)) with hD
  have hS1i : Integrable S1 μ :=
    integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => (hsc e α).1
  have hS2i : Integrable S2 μ :=
    integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => (hsc e α).2.1
  have hS12 : ∫ x, S1 x ∂μ = ∫ x, S2 x ∂μ := by
    simp only [hS1, hS2]
    rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => (hsc e α).1,
      integral_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => (hsc e α).2.1]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ fun α _ => (hsc e α).1, integral_finsetSum _ fun α _ => (hsc e α).2.1]
    exact Finset.sum_congr rfl fun α _ => (hsc e α).2.2
  have hvan : ∀ᵐ x ∂μ, ∀ e, inTreeT b e → (J0 + fieldOfCoord x) e = 0 := by
    filter_upwards [ae_T Γ hS hΓt] with x hx
    intro e he
    have := hx e he
    simp only [Pi.add_apply, hJ0 e he, zero_add]
    exact this
  obtain ⟨hDc, hDP⟩ := divZ_facts hXc hGc hX1 hG0
  have hDi : Integrable D μ := by
    have h1 : Integrable (fun x => divZ (b := b) X G (J0 + Lib.Graphs.Tcl N L x)) μ :=
      integrable_of_PG μ ((hDc.comp (continuous_const.add (Lib.Graphs.Tcl N L).continuous)).aestronglyMeasurable)
        (hDP.comp_affine J0 (Lib.Graphs.Tcl N L))
    refine h1.congr (hvan.mono fun x hx => ?_)
    exact (divZ_eq hXd hx).symm
  -- the pointwise identities
  have hP1 : ∀ x, (fun A => G A *
        ((∑ e : FreeT b L, ∑ e' : FreeT b L, M e e' * inner ℝ ((A - J0) e'.1) (X A e.1)) -
          ∑ e : FreeT b L, ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun Y : Lie N => X (A + atLink e.1 Y) e.1) 0 (lieBasis N a))))
        (J0 + fieldOfCoord x) = S1 x - D x := fun x => by
    simp only [hS1, hD]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (sum_score_mul _ (fun e' => M e e') (fun e' => (J0 + fieldOfCoord x - J0) e'.1) _).symm
  have hP2 : ∀ᵐ x ∂μ, S2 x = D x +
      (fun A => ∑ e : FreeT b L, inner ℝ (coordGrad G A e.1) (X A e.1)) (J0 + fieldOfCoord x) := by
    filter_upwards [hvan] with x hx
    simp only [hS2, hD]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_congr rfl fun α _ => inner_coordGrad_mul hXd hGd hx e.2 (lieBasis N α),
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [real_inner_comm]
    rw [← OrthonormalBasis.sum_inner_mul_inner (lieBasis N)]
    exact Finset.sum_congr rfl fun α _ => by congr 1; exact real_inner_comm _ _
  have hRi : Integrable (fun x => (fun A => ∑ e : FreeT b L, inner ℝ (coordGrad G A e.1) (X A e.1))
      (J0 + fieldOfCoord x)) μ := (hS2i.sub hDi).congr (hP2.mono fun x hx => by
    show S2 x - D x = _
    rw [hx]; ring)
  refine ⟨(hS1i.sub hDi).congr (ae_of_all _ fun x => (hP1 x).symm), hRi, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hP1), integral_sub hS1i hDi, hS12,
    ← integral_sub hS2i hDi]
  refine integral_congr_ae (hP2.mono fun x hx => ?_)
  show S2 x - D x = _
  rw [hx]; ring

end YMFlow.M2.Proofs.GaussEquation
