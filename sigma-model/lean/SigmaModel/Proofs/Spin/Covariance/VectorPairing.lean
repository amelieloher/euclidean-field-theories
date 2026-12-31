module

public import SigmaModel.Proofs.Spin.Covariance.Connected
public import SigmaModel.Proofs.Spin.SameAncestor.WickCovariance

/-! L3693–L3698. Component contraction of the connected pairing
estimate with different test centres and a joint action insertion. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory Bg SpinSource SpinSameAncestor
open scoped RealInnerProductSpace

/-- The full component covariance retains the distance factor of each scalar
connected pairing. -/
theorem mixed_vector_pairing (m s r : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
      (d : I → I → ℝ), (∀ i j, 0 ≤ d i j ∧ d i j = d j i) →
      (∀ i, d i i = 0) → (∀ i j t, d i t ≤ d i j+d j t) →
      ∀ (o o' : I) (P : Matrix I I ℝ) (u : I → ℝ) (M : ℝ),
      P.PosSemidef → 1 ≤ M →
      (∀ i, ∑ j, Real.exp (η*d i j)*|P i j| ≤ K) →
      (∀ i, |u i| ≤ M*(1+d o i)^r) →
      ∀ (A : J → (Fin m → I) → ℝ) (B : J → (Fin s → I) → ℝ)
        (N : ℝ), 0 ≤ N →
      (∀ j, spinWickAnchor d η o (A j) ≤ N) →
      (∀ j, spinWickAnchor d η o' (B j) ≤ N) →
      let μ := gaussianCoords u P
      let F := fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J)
      let G := fun z => (WithLp.toLp 2 fun j => spinWickEval (B j) z : EuclideanSpace ℝ J)
      |spinContractedCovariance μ F G| ≤
        C * (Fintype.card J : ℝ) * N^2 * M^(m+s) * Real.exp (-c*d o o') := by
  obtain ⟨c,C,hc,hC,H⟩ := SpinConnectedPairings.proof m s 0 r η K hη hK
  refine ⟨c,C,hc,hC,?_⟩
  intro I J _ _ _ d hd hself htri o o' P u M hP hM hrow hmean A B N hN hA hB μ F G
  rw [vector_covariance_eq A B P u]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, C*N^2*M^(m+s)*Real.exp (-c*d o o') := by
      apply Finset.sum_le_sum
      intro j _
      have hj := (H d hd hself htri o o' P u M hP hM hrow hmean
        (A j) (B j) (fun _ => 0) 0 le_rfl (fun i => by simp [spinWickIncident])).1
      refine hj.trans ?_
      have ha : 0 ≤ spinWickAnchor d η o (A j) := by unfold spinWickAnchor; positivity
      have hb : 0 ≤ spinWickAnchor d η o' (B j) := by unfold spinWickAnchor; positivity
      calc
        _ = C*(spinWickAnchor d η o (A j)*spinWickAnchor d η o' (B j))*M^(m+s)*
            Real.exp (-c*d o o') := by ring
        _ ≤ _ := by
          rw [pow_two]
          gcongr
          · exact hA j
          · exact hB j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- The two vector tests are supported on the fine array, while the
inserted action polynomial can contain deterministic output legs. -/
theorem mixed_vector_joint_triple (m s k r : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype U]
      (dist : I ⊕ J → I ⊕ J → ℝ),
      (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
      (∀ i, dist i i = 0) → (∀ i j t, dist i t ≤ dist i j+dist j t) →
      ∀ (o o' : I) (P : Matrix I I ℝ) (u : I → ℝ) (w : J → ℝ) (M : ℝ),
      P.PosSemidef → 1 ≤ M →
      (∀ i, ∑ j, Real.exp (η*dist (Sum.inl i) (Sum.inl j))*|P i j| ≤ K) →
      (∀ i, |Sum.elim u w i| ≤ M*(1+dist (Sum.inl o) i)^r) →
      ∀ (A : U → (Fin m → I) → ℝ) (B : U → (Fin s → I) → ℝ)
        (D : (Fin k → I ⊕ J) → ℝ) (N Q : ℝ), 0 ≤ N → 0 ≤ Q →
      (∀ j, spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o (A j) ≤ N) →
      (∀ j, spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o' (B j) ≤ N) →
      (∀ i, spinWickIncident dist η i D ≤ Q) →
      let μ := gaussianCoords u P
      let F := fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ U)
      let G := fun z => (WithLp.toLp 2 fun j => spinWickEval (B j) z : EuclideanSpace ℝ U)
      |spinContractedTriple μ F G (fun z => spinWickEval D (Sum.elim z w))| ≤
        C * (Fintype.card U : ℝ) * N^2 * Q * M^(m+s+k) *
          Real.exp (-c*dist (Sum.inl o) (Sum.inl o')) := by
  obtain ⟨c,C,hc,hC,H⟩ := joint_connected_triple m s k r η K hη hK
  refine ⟨c,C,hc,hC,?_⟩
  intro I J U _ _ _ _ _ dist hd hself htri o o' P u w M hP hM hrow hmean A B D N Q
    hN hQ hA hB hD μ F G
  classical
  let P' : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks P 0 0 0
  let R := fun z : I → ℝ => Sum.elim z w
  let ν := gaussianCoords (Sum.elim u w) P'
  obtain ⟨_,hmap⟩ := gaussianCoords_append_deterministic u w P hP
  have hmap' : μ.map R = ν := hmap
  let d := fun i j : I => dist (Sum.inl i) (Sum.inl j)
  have hAc (j : U) := anchor_transport_le Sum.inl (A j) d dist o (Sum.inl o) η (fun _ => rfl)
  have hBc (j : U) := anchor_transport_le Sum.inl (B j) d dist o' (Sum.inl o') η (fun _ => rfl)
  choose A' hA' _ using hAc
  choose B' hB' _ using hBc
  let F' := fun z => (WithLp.toLp 2 fun j => spinWickEval (A' j) z : EuclideanSpace ℝ U)
  let G' := fun z => (WithLp.toLp 2 fun j => spinWickEval (B' j) z : EuclideanSpace ℝ U)
  have hF : F = F' ∘ R := by
    funext z
    ext j
    exact (hA' j (R z)).symm
  have hG : G = G' ∘ R := by
    funext z
    ext j
    exact (hB' j (R z)).symm
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    cases i <;> simp [R]
    fun_prop
  have hF'm : StronglyMeasurable F' := by
    apply Continuous.stronglyMeasurable
    unfold F' spinWickEval
    fun_prop
  have hG'm : StronglyMeasurable G' := by
    apply Continuous.stronglyMeasurable
    unfold G' spinWickEval
    fun_prop
  have hDm : StronglyMeasurable (spinWickEval D) := by
    apply Continuous.stronglyMeasurable
    unfold spinWickEval
    fun_prop
  have he : spinContractedTriple μ F G (fun z => spinWickEval D (R z)) =
      spinContractedTriple ν F' G' (spinWickEval D) := by
    rw [hF,hG,← hmap']
    unfold spinContractedTriple
    rw [integral_map hR.aemeasurable hF'm.aestronglyMeasurable,
      integral_map hR.aemeasurable hG'm.aestronglyMeasurable,
      integral_map hR.aemeasurable hDm.aestronglyMeasurable]
    exact (integral_map hR.aemeasurable
      (((hF'm.sub stronglyMeasurable_const).inner (hG'm.sub stronglyMeasurable_const)).mul
        (hDm.sub stronglyMeasurable_const)).aestronglyMeasurable).symm
  change |spinContractedTriple μ F G (fun z => spinWickEval D (R z))| ≤ _
  rw [he,vector_triple_eq A' B' D P' (Sum.elim u w)]
  have hj (j : U) :
      spinWickMoment ν (spinWickEval (A' j)) (spinWickEval (B' j)) (some (spinWickEval D)) =
        spinWickMoment μ (spinWickEval (A j)) (spinWickEval (B j))
          (some (fun z => spinWickEval D (R z))) := by
    rw [← hmap',← wickMoment_map μ R hR _ _ _
      (by unfold spinWickEval; exact Continuous.stronglyMeasurable (by fun_prop))
      (by unfold spinWickEval; exact Continuous.stronglyMeasurable (by fun_prop)) hDm]
    have ha : spinWickEval (A' j) ∘ R = spinWickEval (A j) :=
      funext fun z => hA' j (R z)
    have hb : spinWickEval (B' j) ∘ R = spinWickEval (B j) :=
      funext fun z => hB' j (R z)
    rw [ha,hb]
    rfl
  change |∑ j, spinWickMoment ν (spinWickEval (A' j)) (spinWickEval (B' j))
    (some (spinWickEval D))| ≤ _
  simp_rw [hj]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : U, C*N^2*Q*M^(m+s+k)*Real.exp (-c*dist (Sum.inl o) (Sum.inl o')) := by
      apply Finset.sum_le_sum
      intro j _
      have h := H dist hd hself htri o o' P u w M hP hM hrow hmean
        (A j) (B j) D Q hQ hD
      refine h.trans ?_
      have ha : 0 ≤ spinWickAnchor d η o (A j) := by unfold spinWickAnchor; positivity
      have hb : 0 ≤ spinWickAnchor d η o' (B j) := by unfold spinWickAnchor; positivity
      calc
        _ = C*(spinWickAnchor d η o (A j)*spinWickAnchor d η o' (B j))*Q*
            M^(m+s+k)*Real.exp (-c*dist (Sum.inl o) (Sum.inl o')) := by ring
        _ ≤ _ := by
          rw [pow_two]
          gcongr
          · exact hA j
          · exact hB j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end SigmaModel.SpinCovarianceProof
