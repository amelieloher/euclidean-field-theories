module

public import YMFlow.M3.Proofs.Graphs.InverseT
public import YMFlow.M3.Proofs.Graphs.Clauses
public import YMFlow.Lib.Graphs.RAA3

/-!
# x.graphs, stage 3g: the kernels of the two gauges have geometric approximations by local functions, uniformly in `U`
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R]

section General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [CommRing R] in
theorem exp_adE (ρ : Rep N V) (e : Link R) (A : AF R N) : NormedSpace.exp (adE ρ e A) = ρ.Ad (expSU (A e)) :=
  ρ.exp_ad _

variable [Nontrivial V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end General

variable [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]
variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

/-! ## The kernel of `𝒟` -/

theorem kM_nonneg (l : ℕ) : 0 ≤ kM N l := by
  have := (repC N).ad.opNorm_nonneg
  unfold kM; positivity

/-- `T ↦ ⟨u_γ, T v⟩`. -/
noncomputable def entL (γ : LieIdx N) (v : CV N) : (CV N →L[ℝ] CV N) →L[ℝ] ℝ :=
  (coC γ).comp (ContinuousLinearMap.apply ℝ (CV N) v)

theorem norm_entL_le (γ : LieIdx N) {v : CV N} (hv : ‖v‖ ≤ 1) : ‖entL γ v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  refine ((coC γ).le_of_opNorm_le (norm_coC_le γ) _).trans ?_
  refine mul_le_mul_of_nonneg_left ((T.le_opNorm v).trans ?_) zero_le_one
  exact mul_le_of_le_one_right T.opNorm_nonneg hv

theorem norm_Ad_bs_le (g : SU N) (β : LieIdx N) : ‖(repC N).Ad g (bs β)‖ ≤ 1 := by
  refine (((repC N).Ad g).le_of_opNorm_le ((repC N).norm_le g) _).trans ?_
  rw [norm_bs, one_mul]

variable [Nontrivial (CV N)]

theorem loc_D (h1 : CoordAbs.cabs (1 : R) ≤ 1) {q : ℝ} (hq : 0 < q) (U : Field R (SU N)) (i : Link R × LieIdx N)
    (τ : Pt R × LieIdx N) :
    Loc q (kM N) i.1.1 τ.1 fun A : AF R N => gaugeDKer (expMul (fun e => A e) U) 0 i τ := by
  obtain ⟨e, γ⟩ := i
  obtain ⟨y, β⟩ := τ
  have hf : ∀ A : AF R N, gaugeDKer (expMul (fun e => A e) U) 0 (e, γ) (y, β) =
      (if e.tgt = y then entL γ ((repC N).Ad (U e) (bs β)) else 0) (NormedSpace.exp (adE (repC N) e A)) +
        -(if e.1 = y ∧ γ = β then 1 else 0) := by
    intro A
    rw [gaugeDKer_zero, sub_eq_add_neg]
    congr 1
    show (if e.tgt = y then _ else _) = _
    split_ifs
    · rw [exp_adE, ← repC_bs]
      show (repC N).Ad (expSU (A e) * U e) (bs β) γ = _
      rw [(repC N).mul]; rfl
    · rfl
  have hL : ‖(if e.tgt = y then entL γ ((repC N).Ad (U e) (bs β)) else 0 : (CV N →L[ℝ] CV N) →L[ℝ] ℝ)‖ ≤ 1 := by
    split_ifs
    · exact norm_entL_le γ (norm_Ad_bs_le _ _)
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by simp
  have hc := contDiff_expcomp (if e.tgt = y then entL γ ((repC N).Ad (U e) (bs β)) else 0) (adE (repC N) e)
  refine Loc.of_local hq ?_ (fun A A' hA => ?_) (fun hxy A => ?_) fun l => ?_
  · simp only [hf]
    exact hc.add contDiff_const
  · simp only [gaugeDKer_zero, expMul, hA e rfl]
  · have hne : e.1 ≠ y := fun h => by
      rw [h, YMFlow.Lib.Poly.pdist_self'] at hxy; omega
    have hnt : e.tgt ≠ y := fun h => by
      have := pdist_add_unit_le h1 e.1 e.2
      rw [← h] at hxy
      exact absurd this (not_le.2 hxy)
    rw [gaugeDKer_zero, if_neg hnt, if_neg fun h => hne h.1, sub_zero]
  · have e1 : (fun A : AF R N => gaugeDKer (expMul (fun e => A e) U) 0 (e, γ) (y, β)) =
        (fun A => (if e.tgt = y then entL γ ((repC N).Ad (U e) (bs β)) else 0) (NormedSpace.exp (adE (repC N) e A))) +
          fun _ => -(if e.1 = y ∧ γ = β then 1 else 0) := funext hf
    rw [e1, iteratedFDeriv_add_apply (hc.of_le le_top).contDiffAt (contDiff_const.of_le le_top).contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add (norm_iter_expcomp_le _ hL _ (norm_adE_le _ _) l) ?_)
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [norm_iteratedFDeriv_zero]
      split_ifs <;> simp
    · rw [iteratedFDeriv_const_of_ne hl.ne']
      simp

/-! ## The inverses -/

end YMFlow.M3.Proofs.Graphs
