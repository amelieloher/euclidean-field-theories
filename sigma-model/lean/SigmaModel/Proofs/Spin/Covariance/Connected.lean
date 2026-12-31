module

public import SigmaModel.Proofs.Spin.Source.AnchorTransport
public import SigmaModel.Proofs.Spin.Pairings.Connected
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian

/-!
# Connected pairings with fixed output coordinates

L3693–L3698. Both test polynomials depend on the fine coordinates.
The action insertion can also use fixed coarse coordinates.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinSource

/-- Adjoining deterministic coordinates preserves the centered polynomial moment. -/
theorem wickMoment_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (T : X → Y) (hT : Measurable T)
    (f g h : Y → ℝ) (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hh : StronglyMeasurable h) :
    spinWickMoment μ (f ∘ T) (g ∘ T) (some (h ∘ T)) =
      spinWickMoment (μ.map T) f g (some h) := by
  unfold spinWickMoment
  dsimp only
  rw [integral_map hT.aemeasurable hf.aestronglyMeasurable,
    integral_map hT.aemeasurable hg.aestronglyMeasurable,
    integral_map hT.aemeasurable hh.aestronglyMeasurable]
  exact (integral_map hT.aemeasurable
    (((hf.sub stronglyMeasurable_const).mul (hg.sub stronglyMeasurable_const)).mul
      (hh.sub stronglyMeasurable_const)).aestronglyMeasurable).symm

/-- Connected triple moments retain the decay between the two test centres
when the action is a joint polynomial of fine and coarse variables. -/
theorem joint_connected_triple (m₁ m₂ m₃ k : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (dist : I ⊕ J → I ⊕ J → ℝ),
      (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
      (∀ i, dist i i = 0) → (∀ i j t, dist i t ≤ dist i j + dist j t) →
      ∀ (o o' : I) (P : Matrix I I ℝ) (u : I → ℝ) (w : J → ℝ) (M : ℝ),
      P.PosSemidef → 1 ≤ M →
      (∀ i, ∑ j, Real.exp (η * dist (Sum.inl i) (Sum.inl j)) * |P i j| ≤ K) →
      (∀ i, |Sum.elim u w i| ≤ M * (1 + dist (Sum.inl o) i) ^ k) →
      ∀ (A : (Fin m₁ → I) → ℝ) (B : (Fin m₂ → I) → ℝ)
        (D : (Fin m₃ → I ⊕ J) → ℝ) (N : ℝ), 0 ≤ N →
      (∀ i, spinWickIncident dist η i D ≤ N) →
      let μ := gaussianCoords u P
      let a := fun z => spinWickEval D (Sum.elim z w)
      let d := fun i j => dist (Sum.inl i) (Sum.inl j)
      |spinWickMoment μ (spinWickEval A) (spinWickEval B) (some a)| ≤
        C * spinWickAnchor d η o A * spinWickAnchor d η o' B * N *
          M ^ (m₁ + m₂ + m₃) * Real.exp (-c * d o o') := by
  obtain ⟨c, C, hc, hC, H⟩ := SpinConnectedPairings.proof m₁ m₂ m₃ k η K hη hK
  refine ⟨c, C, hc, hC, ?_⟩
  intro I J _ _ _ _ dist hd hself htri o o' P u w M hP hM hrow hmean A B D N hN hD
    μ a d
  let Q : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks P 0 0 0
  let R := fun z : I → ℝ => Sum.elim z w
  let ν := gaussianCoords (Sum.elim u w) Q
  obtain ⟨hQ, hmap⟩ := gaussianCoords_append_deterministic u w P hP
  have hmap' : μ.map R = ν := hmap
  have hrow' (i : I ⊕ J) : ∑ j, Real.exp (η * dist i j) * |Q i j| ≤ K := by
    cases i
    · rw [Fintype.sum_sum_type]
      simpa [Q, Matrix.fromBlocks] using hrow _
    · simp [Q, Matrix.fromBlocks, hK.le]
  obtain ⟨A', hA', hAb⟩ := anchor_transport_le
    Sum.inl A d dist o (Sum.inl o) η (fun _ => rfl)
  obtain ⟨B', hB', hBb⟩ := anchor_transport_le
    Sum.inl B d dist o' (Sum.inl o') η (fun _ => rfl)
  have hAeq : spinWickEval A = spinWickEval A' ∘ R := by
    funext z
    exact (hA' (R z)).symm
  have hBeq : spinWickEval B = spinWickEval B' ∘ R := by
    funext z
    exact (hB' (R z)).symm
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    cases i <;> simp [R]
    fun_prop
  have hsm {s : ℕ} (D' : (Fin s → I ⊕ J) → ℝ) : StronglyMeasurable (spinWickEval D') := by
    apply Continuous.stronglyMeasurable
    unfold spinWickEval
    fun_prop
  have hmoment := wickMoment_map μ R hR (spinWickEval A') (spinWickEval B')
    (spinWickEval D) (hsm A') (hsm B') (hsm D)
  rw [← hAeq, ← hBeq, hmap'] at hmoment
  change spinWickMoment μ (spinWickEval A) (spinWickEval B) (some a) = _ at hmoment
  rw [hmoment]
  refine (H dist hd hself htri (Sum.inl o) (Sum.inl o') Q (Sum.elim u w) M
    hQ hM hrow' hmean A' B' D N hN hD).2.1.trans ?_
  have hnonneg (s : ℕ) (E : (Fin s → I ⊕ J) → ℝ) (v : I ⊕ J) :
      0 ≤ spinWickAnchor dist η v E :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have ha₀ : 0 ≤ spinWickAnchor d η o A := le_trans (hnonneg _ _ _) hAb
  gcongr
  exact hnonneg _ _ _

end SigmaModel.SpinCovarianceProof
