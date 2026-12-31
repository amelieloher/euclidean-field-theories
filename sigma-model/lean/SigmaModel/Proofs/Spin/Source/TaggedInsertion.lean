module

public import SigmaModel.Proofs.Spin.Source.PolynomialSlots
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian
public import SigmaModel.Proofs.Spin.Source.Insertion

/-!
# Connected bounds with prescribed directional legs
L3489. The monomial factors representing a differentiated mean are
deterministic. Their zero-covariance tags leave the two coefficient
budgets and the connected pairing estimate unchanged.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- A covariance bound for any choice of random and deterministic slots. -/
theorem tagged_insertion_covariance (m s k : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (dist : I → I → ℝ),
        (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
        (∀ i, dist i i = 0) → (∀ i j t, dist i t ≤ dist i j + dist j t) →
        ∀ (o : I) (P : Matrix I I ℝ) (u h : I → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η * dist i j) * |P i j| ≤ K) →
        (∀ i, |u i| ≤ M * (1 + dist o i) ^ k) →
        (∀ i, |h i| ≤ M * (1 + dist o i) ^ k) →
        ∀ (A : (Fin m → I) → ℝ) (D : (Fin s → I) → ℝ) (N : ℝ), 0 ≤ N →
        (∀ i, spinWickIncident dist η i D ≤ N) →
        ∀ (tagA : Fin m → Bool) (tagD : Fin s → Bool),
        let μ := gaussianCoords u P
        let f := fun z : I → ℝ => ∑ v, A v * ∏ i, if tagA i then h (v i) else z (v i)
        let g := fun z : I → ℝ => ∑ v, D v * ∏ i, if tagD i then h (v i) else z (v i)
        |∫ z, (g z - ∫ y, g y ∂μ) * f z ∂μ| ≤
          C * spinWickAnchor dist η o A * N * M ^ (m + s) := by
  obtain ⟨C, hC, H⟩ := inserted_polynomial_covariance m s k η K hη hK
  refine ⟨C, hC, ?_⟩
  intro I _ _ dist hd hself htri o P u h M hP hM hrow hmean hvel A D N hN hD tagA tagD μ f g
  let C' : Matrix (I × Bool) (I × Bool) ℝ := fun i j =>
    if i.2 = false ∧ j.2 = false then P i.1 j.1 else 0
  let u' : I × Bool → ℝ := fun i => if i.2 then h i.1 else u i.1
  let R := fun z : I → ℝ => fun i : I × Bool => if i.2 then h i.1 else z i.1
  let ν := gaussianCoords u' C'
  obtain ⟨hP', hmap⟩ := gaussianCoords_tagged_deterministic u h P hP
  have hmap' : μ.map R = ν := hmap
  have hrow' (i : I × Bool) :
      ∑ j, Real.exp (η * dist i.1 j.1) * |C' i j| ≤ K := by
    obtain ⟨i,t⟩ := i
    cases t
    · rw [Fintype.sum_prod_type]
      simpa [C', Fintype.sum_bool] using hrow i
    · simpa [C'] using hK.le
  have hu' (i : I × Bool) : |u' i| ≤ M * (1 + dist o i.1) ^ k := by
    obtain ⟨i,t⟩ := i
    cases t <;> simp [u', hmean i, hvel i]
  obtain ⟨A', heA, hA', _⟩ := wickEval_tagged A tagA dist η
  obtain ⟨D', heD, _, hD'⟩ := wickEval_tagged D tagD dist η
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    rintro ⟨i, t⟩
    cases t <;> simp [R]
    fun_prop
  have hf : f = spinWickEval A' ∘ R := by
    funext z
    exact (heA (R z)).symm
  have hg : g = spinWickEval D' ∘ R := by
    funext z
    exact (heD (R z)).symm
  have hgmeas : StronglyMeasurable (spinWickEval D') := by
    unfold spinWickEval
    fun_prop
  have hAmeas : StronglyMeasurable (spinWickEval A') := by
    unfold spinWickEval
    fun_prop
  have hgmean : (∫ y, g y ∂μ) = ∫ y, spinWickEval D' y ∂ν := by
    rw [hg, ← hmap', integral_map hR.aemeasurable hgmeas.aestronglyMeasurable]
    rfl
  have he : (∫ z, (g z - ∫ y, g y ∂μ) * f z ∂μ) =
      ∫ z, (spinWickEval D' z - ∫ y, spinWickEval D' y ∂ν) * spinWickEval A' z ∂ν := by
    rw [hgmean, hf, hg, ← hmap']
    have hmeas : StronglyMeasurable (fun z =>
        (spinWickEval D' z - ∫ y, spinWickEval D' y ∂Measure.map R μ) * spinWickEval A' z) :=
      (hgmeas.sub stronglyMeasurable_const).mul hAmeas
    rw [integral_map hR.aemeasurable hmeas.aestronglyMeasurable]
    rfl
  rw [he]
  have hcov := H (fun i j : I × Bool => dist i.1 j.1) (fun i j => hd i.1 j.1)
    (fun i => hself i.1) (fun i j t => htri i.1 j.1 t.1) (o,false) C' u' M hP' hM
    hrow' hu' A' D' N hN (fun i => (hD' i).trans (hD i.1))
  exact hcov.trans_eq (by rw [hA'])

end SigmaModel.SpinSource
