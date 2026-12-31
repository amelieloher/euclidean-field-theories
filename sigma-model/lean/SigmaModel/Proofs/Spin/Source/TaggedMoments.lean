module

public import SigmaModel.Proofs.Spin.Source.GaussianPolynomial
public import SigmaModel.Proofs.Spin.Source.TaggedInsertion

/-!
# Weighted moments with derivative slots
L3489. The affine chart directions can occupy any deterministic slots
of the ordered monomials. Their moment bounds use the same exponential
coefficient budgets as the original polynomials.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- Weighted absolute moments of ordered polynomials with an arbitrary
selection of deterministic legs. -/
theorem tagged_polynomial_moment (m k : ℕ) (hm : 0 < m)
    (η K : ℝ) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u h : I → ℝ)
        (_hP : P.PosSemidef) (_hdiag : ∀ i, P i i ≤ K)
        (dist : I → I → ℝ) (o : I) (_hd : ∀ i, 0 ≤ dist o i)
        (M : ℝ) (_hM : 1 ≤ M) (_hmean : ∀ i, |u i| ≤ M * (1 + dist o i) ^ k)
        (_hvel : ∀ i, |h i| ≤ M * (1 + dist o i) ^ k)
        (A : (Fin m → I) → ℝ) (tag : Fin m → Bool),
        let f := fun z : I → ℝ => ∑ v, A v * ∏ i, if tag i then h (v i) else z (v i)
        Integrable f (gaussianCoords u P) ∧
          (∫ z, |f z| ∂gaussianCoords u P) ≤ C * spinWickAnchor dist η o A * M ^ m := by
  obtain ⟨C, hC, H⟩ := gaussian_anchored_polynomial_moment m k hm η K hη hK
  refine ⟨C, hC, ?_⟩
  intro I _ _ P u h hP hdiag dist o hd M hM hmean hvel A tag f
  let C' : Matrix (I × Bool) (I × Bool) ℝ := fun i j =>
    if i.2 = false ∧ j.2 = false then P i.1 j.1 else 0
  let u' : I × Bool → ℝ := fun i => if i.2 then h i.1 else u i.1
  let R : (I → ℝ) → I × Bool → ℝ := fun z i => if i.2 then h i.1 else z i.1
  let ν := gaussianCoords u' C'
  let μ := gaussianCoords u P
  obtain ⟨hP', hmap⟩ := gaussianCoords_tagged_deterministic u h P hP
  have hmap' : Measure.map R μ = ν := hmap
  have hdiag' (i : I × Bool) : C' i i ≤ K := by
    obtain ⟨i,t⟩ := i
    cases t <;> simp [C', hdiag i, hK]
  have hmean' (i : I × Bool) : |u' i| ≤ M * (1 + dist o i.1) ^ k := by
    obtain ⟨i,t⟩ := i
    cases t <;> simp [u', hmean i, hvel i]
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    rintro ⟨i,t⟩
    cases t <;> simp [R]
    fun_prop
  obtain ⟨A', hA', hanchor, _⟩ := wickEval_tagged A tag dist η
  have he : f = spinWickEval A' ∘ R := by
    funext z
    exact (hA' (R z)).symm
  have hFi : Integrable (spinWickEval A') ν := wickEval_integrable A' C' u'
  rw [← hmap'] at hFi
  have hfi : Integrable f μ := by
    rw [he]
    exact (integrable_map_measure hFi.aestronglyMeasurable hR.aemeasurable).mp hFi
  have hcont : Continuous (spinWickEval A') := by
    unfold spinWickEval
    fun_prop
  refine ⟨hfi, ?_⟩
  change (∫ z, |f z| ∂μ) ≤ _
  have hEq : (∫ z, |f z| ∂μ) = ∫ z, |spinWickEval A' z| ∂ν := by
    rw [he, ← hmap', integral_map hR.aemeasurable hcont.abs.aestronglyMeasurable]
    rfl
  rw [hEq]
  have hbound := H C' u' hP' hdiag' (fun i j : I × Bool => dist i.1 j.1)
    (o,false) (fun i => hd i.1) M hM hmean' A'
  exact hbound.trans_eq (by rw [hanchor])

/-- Products of two tagged polynomials are integrable in the free chart law. -/
theorem tagged_polynomial_product_integrable {I : Type} [Fintype I] [DecidableEq I]
    {m s : ℕ} (P : Matrix I I ℝ) (u h : I → ℝ) (hP : P.PosSemidef)
    (A : (Fin m → I) → ℝ) (D : (Fin s → I) → ℝ)
    (tagA : Fin m → Bool) (tagD : Fin s → Bool) :
    let f := fun z : I → ℝ => ∑ v, A v * ∏ i, if tagA i then h (v i) else z (v i)
    let g := fun z : I → ℝ => ∑ v, D v * ∏ i, if tagD i then h (v i) else z (v i)
    Integrable (fun z => f z * g z) (gaussianCoords u P) := by
  intro f g
  let C' : Matrix (I × Bool) (I × Bool) ℝ := fun i j =>
    if i.2 = false ∧ j.2 = false then P i.1 j.1 else 0
  let u' : I × Bool → ℝ := fun i => if i.2 then h i.1 else u i.1
  let R : (I → ℝ) → I × Bool → ℝ := fun z i => if i.2 then h i.1 else z i.1
  let ν := gaussianCoords u' C'
  let μ := gaussianCoords u P
  obtain ⟨_, hmap⟩ := gaussianCoords_tagged_deterministic u h P hP
  have hmap' : Measure.map R μ = ν := hmap
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    rintro ⟨i,t⟩
    cases t <;> simp [R]
    fun_prop
  obtain ⟨A', hA', _, _⟩ := wickEval_tagged A tagA (fun _ _ => 0) 0
  obtain ⟨D', hD', _, _⟩ := wickEval_tagged D tagD (fun _ _ => 0) 0
  have he : (fun z => f z * g z) = (fun z => spinWickEval A' z * spinWickEval D' z) ∘ R := by
    funext z
    exact congrArg₂ (· * ·) (hA' (R z)).symm (hD' (R z)).symm
  have hi := wickEval_mul_integrable A' D' C' u'
  change Integrable (fun z => spinWickEval A' z * spinWickEval D' z) ν at hi
  rw [← hmap'] at hi
  rw [he]
  exact (integrable_map_measure hi.aestronglyMeasurable hR.aemeasurable).mp hi

end SigmaModel.SpinSource

