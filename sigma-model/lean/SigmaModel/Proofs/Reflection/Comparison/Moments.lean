module

public import SigmaModel.Proofs.Reflection.Comparison.Comparison
public import SigmaModel.Proofs.Reflection.Comparison.PolynomialTransport
public import SigmaModel.Proofs.Reflection.Comparison.Correlations
public import SigmaModel.Proofs.Reflection.Comparison.MomentPositivity
public import SigmaModel.Statements.Reflection.Edge

/-!
# PlanePolynomialMoments (L6612–L6615)

The reflected and translated supports are disjoint and separated by at least
the translation length. Polynomial comparison and the axial correlation bound
then give one constant for all positive translation lengths. The proof adapts
this repository's `SigmaModel/Proofs/Reflection/Rayleigh/Polynomial.lean`.
-/

public section

open MeasureTheory MvPolynomial

namespace SigmaModel
namespace ReflectionComparison

local notation "Ω" => Config (Site 0 0)
variable {n : ℕ}

private theorem halfPolynomial_local {F : Ω n → ℝ} (hF : IsHalfPolynomial F) : IsHalfLocal F := by
  obtain ⟨A, p, hA, rfl⟩ := hF
  have hc := Bg.PolyDense.continuous_spinPolynomial A p
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable, ⟨C, fun q => hC q (Set.mem_univ q)⟩, A, hA, ?_⟩
  intro q r h
  unfold Bg.spinPolynomial
  apply congrArg (fun f => p.eval f)
  funext i
  rw [h i.1 (Finset.mem_coe.mpr i.1.2)]

private theorem separated_images (A : Finset (Site 0 0)) (hA : ∀ x ∈ A, 0 ≤ coordInt x.1)
    (t : ℕ) {x y : Site 0 0} (hx : x ∈ A.image (fun z => (-z.1, z.2)))
    (hy : y ∈ A.image (fun z => (z.1 + (t : ZMod 0), z.2))) :
    (t : ℤ) ≤ coordInt y.1 - coordInt x.1 := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hu₀ := hA u hu
  have hv₀ := hA v hv
  change (t : ℤ) ≤ (coordInt v.1 + (t : ℤ)) - (-coordInt u.1)
  omega

private theorem polynomial_moment_comparison {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hn : 3 ≤ n) (hβ : 0 < β) (hμ : IsDyadicPlaneLimit (by omega : 0 < n) β μ)
    (A : Finset (Site 0 0)) (hA : ∀ x ∈ A, 0 ≤ coordInt x.1)
    (p : MvPolynomial (A × Fin n) ℝ) (hmean : (∫ q, Bg.spinPolynomial A p q ∂μ.1) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      reflForm μ.1 (Bg.spinPolynomial A p) (Bg.spinPolynomial A p ∘ shiftOne^[t]) ≤
        C * axialCorr μ.1 t := by
  classical
  obtain ⟨K, hK, hcompare⟩ := PlanePolynomialComparison.proof p.totalDegree
  let D := K / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm p
  have hD : 0 ≤ D := by unfold D rotorCoeffNorm; positivity
  refine ⟨D * ((A.card : ℝ) * A.card), by positivity, ?_⟩
  intro t ht
  let f (x : Site 0 0) : Site 0 0 := (-x.1, x.2)
  let g (x : Site 0 0) : Site 0 0 := (x.1 + (t : ZMod 0), x.2)
  have hf : Function.Injective f := by
    intro x y h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (neg_injective (congrArg Prod.fst h)) h₂
  have hg : Function.Injective g := by
    intro x y h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) h₂
  obtain ⟨p₁, hd₁, hn₁, hp₁⟩ := spinPolynomial_transport A p hf.injOn
  obtain ⟨p₂, hd₂, hn₂, hp₂⟩ := spinPolynomial_transport A p hg.injOn
  have hAB : Disjoint (A.image f) (A.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h := separated_images A hA t hx hy
    rw [sub_self] at h
    exact (not_le_of_gt (show 0 < (t : ℤ) by exact_mod_cast ht)) h
  have hc := hcompare n hn β hβ.le μ hμ _ _ hAB p₁ p₂ hd₁ hd₂
  have hleft (q : Ω n) : Bg.spinPolynomial (A.image f) p₁ q =
      Bg.spinPolynomial A p (reflect q) := hp₁ q
  have hright (q : Ω n) : Bg.spinPolynomial (A.image g) p₂ q =
      Bg.spinPolynomial A p (shiftOne^[t] q) := by
    rw [hp₂]
    congr 1
    funext x
    exact (ReflectionRayleigh.iterate_site t q x).symm
  have hpres : MeasurePreserving (reflect (n := n)) μ.1 μ.1 := by
    change MeasurePreserving (fun q x => q (-x.1, x.2)) μ.1 μ.1
    simpa [sqMap] using DyadicPlaneSpatialSymmetry.proof n (by omega) β μ hμ
      0 (false, true, false)
  have hmean_reflected := ReflectionRayleigh.integral_preserving hpres
    (Bg.PolyDense.continuous_spinPolynomial A p).measurable
  have hz := hmean_reflected.trans hmean
  simp only [hleft, hright, hz, zero_mul, sub_zero, hn₁, hn₂] at hc
  have hsum : (∑ x ∈ A.image f, ∑ y ∈ A.image g,
      ∫ q, inner ℝ (q x : Amb n) (q y) ∂μ.1) ≤
      ((A.card : ℝ) * A.card) * axialCorr μ.1 t := by
    calc
      _ ≤ ∑ x ∈ A.image f, ∑ _y ∈ A.image g, axialCorr μ.1 t := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        exact correlation_of_separation hn hβ hμ ht (separated_images A hA t hx hy)
      _ = _ := by simp [Finset.card_image_of_injective, hf, hg, mul_assoc]
  calc
    _ ≤ |reflForm μ.1 (Bg.spinPolynomial A p) (Bg.spinPolynomial A p ∘ shiftOne^[t])| :=
      le_abs_self _
    _ ≤ _ := hc
    _ ≤ D * (((A.card : ℝ) * A.card) * axialCorr μ.1 t) := mul_le_mul_of_nonneg_left hsum hD
    _ = _ := (mul_assoc _ _ _).symm

end ReflectionComparison

open ReflectionComparison in
theorem PlanePolynomialMoments.proof : PlanePolynomialMoments.Stmt := by
  intro n hn β hβ μ hμ F hF hmean
  have hlocal := halfPolynomial_local hF
  obtain ⟨A, p, hA, rfl⟩ := hF
  obtain ⟨C, hC, hbound⟩ := polynomial_moment_comparison hn hβ hμ A hA p hmean
  exact ⟨C, hC, fun t ht => ⟨moment_nonneg hβ.le hμ hlocal t, hbound t ht⟩⟩

end SigmaModel
