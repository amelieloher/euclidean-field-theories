module

public import SigmaModel.Proofs.Step.Orbit.PredictionAction
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! The finite low-order predictor array jets, with the Taylor remainder estimate
(L1833–L1839). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore

/-- A bound for a weighted finite row is also a bound for its action on a weighted jet. -/
theorem weighted_sum_jet {D E I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) (S : Finset I)
    (a w : I → ℝ) (v : I → D → E) (x : D) {A B : ℝ}
    (hB : 0 ≤ B) (ha : ∑ i ∈ S, w i * |a i| ≤ A)
    (hv : ∀ i ∈ S, LiftFlatScore.JetAt r (v i) x (B * w i)) :
    LiftFlatScore.JetAt r (fun t => ∑ i ∈ S, a i • v i t) x (A * B) := by
  have h := LiftFlatScore.JetAt.sum S (fun i hi => (hv i hi).smul (a i))
  refine h.mono ?_
  simp only [Real.norm_eq_abs]
  calc
    _ = (∑ i ∈ S, w i * |a i|) * B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hB

/-- Linear and homogeneous quadratic displacement arrays and their remainder retain their
respective inverse-side powers through all derivatives of the vector field. -/
theorem pred_array_jets (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup E] [NormedSpace ℝ E] (g : StepGrid), g.IsLawful →
      ∀ (P : Lattice → Lattice → ℝ),
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      ∀ (o d : Lattice) (r : ℕ) (S : Finset Lattice) (v : Lattice → D → E)
        (x : D) (A : ℝ),
      0 ≤ A →
      (∀ z ∈ S, LiftFlatScore.JetAt r (v z) x (A * (1 + euclNorm z) ^ 8)) →
      let a := predLinear g P o d
      let b := predQuadratic g P o d
      let e := fun z => predArray g P o d z - a z - b z
      LiftFlatScore.JetAt r (fun t => ∑ z ∈ S, a z • v z t) x (K * (euclNorm d / g.side) * A) ∧
      LiftFlatScore.JetAt r (fun t => ∑ z ∈ S, b z • v z t) x
        (K * (euclNorm d / g.side) ^ 2 * A) ∧
      LiftFlatScore.JetAt r (fun t => ∑ z ∈ S, e z • v z t) x
        (K * (1 + euclNorm d) ^ 8 / (g.side : ℝ) ^ 3 * A) := by
  obtain ⟨σ, K, _, hK, h⟩ := PredictionArray.proof c B hc hB
  refine ⟨K, hK, ?_⟩
  intro D E _ _ _ _ g hg P hP o d r S v x A hA hv a b e
  let w := fun z => (1 + euclNorm z) ^ 8
  have hr := h g hg P hP w (Or.inl rfl) o d S
  exact ⟨weighted_sum_jet r S a w v x hA hr.1 hv,
    weighted_sum_jet r S b w v x hA hr.2.1 hv,
    weighted_sum_jet r S e w v x hA hr.2.2 hv⟩

end SigmaModel.Orbit
