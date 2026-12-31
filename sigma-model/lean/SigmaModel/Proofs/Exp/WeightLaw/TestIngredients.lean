module

public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Proofs.Exp.Tests.SelectionTests

/-! Value budgets for the optional factors, L7080–7092. -/

public section

namespace SigmaModel.WeightLaw

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The old signed weights are uniformly bounded by their regular cover cap. -/
theorem old_weight_one (X : StepOn 𝕜 n G G') {K δ κ : ℝ}
    (hR : X.IsRegular 8 K δ κ true) (hp : 0 ≤ X.p) :
    ∀ P J q, ‖X.K P J q‖ ≤ 1 := by
  classical
  obtain ⟨N,hN,hS⟩ := hR.cover.bound
  have hκ : κ ≤ 1 := hR.small'.2.trans (Real.exp_le_one_iff.mpr
    (by have := Real.rpow_nonneg hp (1/4:ℝ); linarith))
  intro P J q
  by_cases hz : X.K P J q = 0
  · simp [hz]
  have ⟨hne,hsub,_,_⟩ := hR.cover.active P J q hz
  obtain ⟨e,he⟩ := hne
  have hx : e.1 ∈ P := hsub (by
    unfold Periods.sites
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
  have h := hS e.1 {(P,J)} (by simpa using hx)
  rw [Finset.sum_singleton] at h
  exact ((hN P J q).trans ((le_mul_of_one_le_left ((norm_nonneg _).trans (hN P J q))
    (Real.one_le_exp (by positivity))).trans h)).trans hκ

/-- The six classes of exponent bounds give individual bounds at most one for a
sufficiently large step. -/
theorem kind_weights_one (X : StepOn 𝕜 n G G') {m : ℕ} {K δ : ℝ}
    (hK : 1 ≤ K) (hb : 1 ≤ X.b) (hbig : 1 ≤ X.big) (hδ : δ ≤ (X.b^2)⁻¹)
    (hsmall : K*X.big^m*X.eps ≤ 1) (hKinds : X.HasKinds 0 1 m K 8 δ) :
    ∃ w : TermKind → G' → Finset G' → ℝ,
      (∀ k, X.KindBound 8 k (w k)) ∧ ∀ k o P, w k o P ≤ 1 := by
  classical
  choose w hw hsite using hKinds
  have he : 0 < X.eps := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hb))
  have he₁ : X.eps ≤ 1 := by
    unfold StepData.eps
    simpa using inv_anti₀ zero_lt_one (Real.one_le_sqrt.mpr hb)
  have hδ' : δ ≤ X.eps^4 := by
    refine hδ.trans_eq ?_
    unfold StepData.eps
    rw [inv_pow,show √X.b^4 = X.b^2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans hb)]]
  have hsize (k : TermKind) : kindSize K (X.big^m) X.eps δ 1 k ≤ 1 := by
    refine le_trans ?_ hsmall
    have hp : ∀ j : ℕ, j ≠ 0 → X.eps^j ≤ X.eps :=
      fun j hj => pow_le_of_le_one he.le he₁ hj
    have hB : 1 ≤ X.big^m := one_le_pow₀ hbig
    have h : K*X.eps ≤ K*X.big^m*X.eps := by
      gcongr
      exact le_mul_of_one_le_right (zero_le_one.trans hK) hB
    cases k with
    | res => simpa [kindSize] using h
    | tail => simpa [kindSize] using h
    | smooth => exact mul_le_mul_of_nonneg_left (hδ'.trans (hp _ (by norm_num))) (by positivity)
    | loc => exact mul_le_mul_of_nonneg_left (hp _ (by norm_num)) (by positivity)
    | mat j => exact mul_le_mul_of_nonneg_left (hp _ (by omega)) (by positivity)
    | poly j => exact mul_le_mul_of_nonneg_left (hp _ (by omega)) (by positivity)
  refine ⟨w,hw,fun k o P => ?_⟩
  exact (SiteLe.apply_le (hsite k) le_rfl (fun p => (hw k).nonneg p.1 p.2) (o,P)
    ((SelectionTests.proof 𝕜 n G G' X).1 _)).trans (hsize k)

end SigmaModel.WeightLaw
