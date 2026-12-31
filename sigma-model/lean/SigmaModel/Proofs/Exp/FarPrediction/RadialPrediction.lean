module

public import SigmaModel.Proofs.Exp.FarPrediction.ConstantPrediction
public import SigmaModel.Proofs.Exp.FarPrediction.FieldRows
public import SigmaModel.Proofs.Exp.FarPrediction.ProjectionJets
public import SigmaModel.Defs.Obs.Tangent

/-! The normal component of the full predictor is quadratic (L1395). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof ObsFold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {I J : Type}

private theorem act_tang {A : I → J → ℝ} (hA : AbsBound A) {v : J → Amb n} {B : ℝ}
    (hv : ∀ y, ‖v y‖ ≤ B) (e : Amb n) (x : I) :
    tang e (act A v x) = act A (fun y => tang e (v y)) x := by
  have he (v : Amb n) : tangL e v = tang e v := by
    simp [tangL, tang]
  rw [← he]
  unfold act
  rw [(tangL e).map_tsum (act_summable hA hv x).of_norm]
  simp_rw [← he]
  simp only [map_smul]

theorem radial_predictor_error {A : I → J → ℝ} (x : I) {R δ : ℝ}
    (hA : AbsBound A) (hrow : RowBudget A R) (hm : ∀ i, (∑' j, A i j) = 1)
    (hR : 0 ≤ R) (_hδ : 0 ≤ δ) (v : J → E → Sph n) (e : E → Sph n)
    (he : ∀ z, PointJets 8 z 1 (fun z => (e z : Amb n)))
    (hd : FieldJets (fun j z => (v j z : Amb n) - e z) 2 δ) :
    PointJets 8 0 (R * (32768 * δ ^ 2))
      (fun z => ((e z : Amb n) - act A (fun j => (v j z : Amb n)) x) -
        tang (e z : Amb n) ((e z : Amb n) - act A (fun j => (v j z : Amb n)) x)) := by
  let r (j : J) (z : E) := ((v j z : Amb n) - e z) -
    tang (e z : Amb n) ((v j z : Amb n) - e z)
  have hr : FieldJets r (32768 * 1 * (2 : ℝ) ^ 2) (32768 * 1 * δ ^ 2) :=
    ⟨fun j z => jet_radial (he z) (hd.global j z),
      fun j => jet_radial (he 0) (hd.atZero j), by positivity⟩
  have h := (hr.rowMap (by positivity) hR hrow).atZero x
  have h' := h.smul (-1)
  have heq (z : E) : (-1 : ℝ) • act A (fun j => r j z) x =
      ((e z : Amb n) - act A (fun j => (v j z : Amb n)) x) -
        tang (e z : Amb n) ((e z : Amb n) - act A (fun j => (v j z : Amb n)) x) := by
    let f (j : J) := (v j z : Amb n) - e z
    have hf (j : J) : ‖f j‖ ≤ 2 := by
      dsimp [f]
      simpa [one_add_one_eq_two] using norm_sub_le (v j z : Amb n) (e z : Amb n)
    have hg (j : J) : ‖tang (e z : Amb n) (f j)‖ ≤ 4 := by
      have hinner := norm_inner_le_norm (𝕜 := ℝ) (e z : Amb n) (f j)
      have he' : ‖(e z : Amb n)‖ = 1 := by simp
      unfold tang
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, he', mul_one]
      rw [he', one_mul] at hinner
      linarith [hf j]
    have hs := congrFun (act_sub hA hf hg) x
    change act A (fun j => r j z) x = act A f x - act A (fun j => tang (e z : Amb n) (f j)) x at hs
    rw [hs, ← act_tang hA hf]
    have hsub := congrFun (act_sub hA
      (show ∀ j : J, ‖(v j z : Amb n)‖ ≤ 1 by intro; simp)
      (show ∀ _ : J, ‖(e z : Amb n)‖ ≤ 1 by intro; simp)) x
    have he_const := congrFun (act_constant hrow hm (e z : Amb n)) x
    have hf' : act A f x = act A (fun j => (v j z : Amb n)) x - e z := by
      change act A f x = act A (fun j => (v j z : Amb n)) x -
        act A (fun _ => (e z : Amb n)) x at hsub
      rw [he_const] at hsub
      exact hsub
    rw [hf']
    simp only [neg_smul, one_smul, tang, inner_sub_right, sub_smul]
    abel
  simp only [abs_neg, abs_one, one_mul, mul_one] at h'
  have heq' := funext heq
  rwa [heq'] at h'

end SigmaModel.FarPrediction
