module

public import SigmaModel.Proofs.Lift.FlatCost.Jets

/-! Finite and anchored sums of remainders for LiftFlatCost and LiftFlatPoly (L3892–L3900). -/

public section

open Set Filter Function
open scoped Topology

namespace SigmaModel.LiftFlat

theorem jet_sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (T : Finset I) (f : I → E → ℝ) (M : I → ℝ)
    (hf : ∀ i ∈ T, ∀ p ∈ S, ContDiffAt ℝ 5 (f i) p)
    (hM : ∀ i ∈ T, ∀ j ≤ 5, ∀ p ∈ S, ‖iteratedFDeriv ℝ j (f i) p‖ ≤ M i) :
    (∀ p ∈ S, ContDiffAt ℝ 5 (fun y => ∑ i ∈ T, f i y) p) ∧
    LiftJetLe 5 S (∑ i ∈ T, M i) (fun y => ∑ i ∈ T, f i y) := by
  have hd : ∀ p ∈ S, ContDiffAt ℝ 5 (fun y => ∑ i ∈ T, f i y) p := fun p hp =>
    ContDiffAt.sum fun i hi => hf i hi p hp
  refine ⟨hd, fun p hp => (hd p hp).contDiffWithinAt, fun j hj p hp => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (hf i hi p hp).of_le hj')]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hM i hi j hj p hp)

theorem jet_anchored {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (L : E →L[ℝ] E) (hL : ‖L‖ ≤ 1) (hS : MapsTo L S S)
    (f : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ p ∈ S, ContDiffAt ℝ 5 f p) (hb : LiftJetLe 5 S C f) :
    (∀ p ∈ S, ContDiffAt ℝ 5 (fun y => f y - f (L y)) p) ∧
    LiftJetLe 5 S (2 * C) (fun y => f y - f (L y)) := by
  have hcomp (p : E) (hp : p ∈ S) :
    ContDiffAt ℝ 5 (fun y => f (L y)) p := (hf (L p) (hS hp)).comp p L.contDiff.contDiffAt
  have hd : ∀ p ∈ S, ContDiffAt ℝ 5 (fun y => f y - f (L y)) p :=
    fun p hp => (hf p hp).sub (hcomp p hp)
  refine ⟨hd, fun p hp => (hd p hp).contDiffWithinAt, fun j hj p hp => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hj
  have h := jet_affine L 0 f p j (by simpa using (hf (L p) (hS hp)).of_le hj')
  simp only [zero_add] at h
  have hpow : ‖L‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
  have hc : ‖iteratedFDeriv ℝ j (fun y => f (L y)) p‖ ≤ C :=
    h.trans ((mul_le_mul (hb.2 j hj (L p) (hS hp)) hpow (by positivity) hC).trans_eq
      (mul_one C))
  change ‖iteratedFDeriv ℝ j (f - fun y => f (L y)) p‖ ≤ 2 * C
  rw [iteratedFDeriv_sub_apply ((hf p hp).of_le hj') ((hcomp p hp).of_le hj')]
  exact (norm_sub_le _ _).trans ((add_le_add (hb.2 j hj p hp) hc).trans_eq (two_mul C).symm)

theorem jet_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} {C : ℝ} (he : ∀ p ∈ S, f =ᶠ[𝓝 p] g)
    (hf : ∀ p ∈ S, ContDiffAt ℝ 5 f p) (hb : LiftJetLe 5 S C f) :
    (∀ p ∈ S, ContDiffAt ℝ 5 g p) ∧ LiftJetLe 5 S C g := by
  have hd p hp := (hf p hp).congr_of_eventuallyEq (he p hp).symm
  exact ⟨hd, fun p hp => (hd p hp).contDiffWithinAt, fun j hj p hp => by
    rw [← ((he p hp).iteratedFDeriv ℝ j).eq_of_nhds]
    exact hb.2 j hj p hp⟩

end SigmaModel.LiftFlat
