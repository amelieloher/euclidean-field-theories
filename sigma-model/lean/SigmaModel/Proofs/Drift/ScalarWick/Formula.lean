module

public import SigmaModel.Proofs.Drift.ScalarWick.Cumulants
public import SigmaModel.Proofs.Drift.ScalarWick.Vertices
public import SigmaModel.Proofs.Drift.ScalarWick.FiniteData

/-!
# Finite scalar Wick formula, L2257–2263.
After subtracting the determinant, the two coefficients consist of five
expectations and four centered pairs.
-/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.DriftScalarWick
open DriftMapFold DriftVertices Bg DriftFiniteConditionalAux

noncomputable section

theorem scalar_time_formula {d L s : ℕ} [NeZero L] [NeZero s] (hd : 0 < d)
    (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ) {r B : ℝ} (hr : 0 ≤ r)
    (V : CoefficientVertices d (ordinaryGrid φ L) r B)
    (D : Data d (Site (L*s) (L*s)) (Site s s))
    (hC : D.C 0 = Matrix.of (foldKernel (Periods.square (L*s) (L*s)).lift
      (Periods.square (L*s) (L*s)).proj C))
    (hV : ∀ (u : Site (L*s) (L*s) → Amb d),
      let g := ordinaryGrid φ L
      let P := Periods.square (L*s) (L*s)
      let Q := Periods.square s s
      let W j := driftFiniteCoeff j (fun t => driftFiniteJointAction D.Q (D.T t) t u 0)
      W 1 = familySum g P Q V.p₂ u 0 + familySum g P Q V.p₄ u 0 ∧
      W 2 = familySum g P Q V.q₂ u 0 + familySum g P Q V.q₄ u 0 + familySum g P Q V.q₆ u 0) :
    let f := fun t => driftFiniteEffectiveAction D.Q (D.T t) t 0
    let M {n : ℕ} (b : (Fin n → DriftVertexSlot d) → ℝ) := scalarMoment (L := L) φ C b s
    let R {n l : ℕ} (b : (Fin n → DriftVertexSlot d) → ℝ)
        (b' : (Fin l → DriftVertexSlot d) → ℝ) := scalarPair (L := L) φ C b b' s
    driftFiniteCoeff 1 f = M V.p₂ + M V.p₄ - driftFiniteCoeff 1 D.f ∧
    driftFiniteCoeff 2 f = M V.q₂ + M V.q₄ + M V.q₆ -
      (R V.p₂ V.p₂ + R V.p₄ V.p₂ + (R V.p₂ V.p₄ + R V.p₄ V.p₄))/2 -
      driftFiniteCoeff 2 D.f := by
  intro f M R
  let g := ordinaryGrid φ L
  let P := Periods.square (L*s) (L*s)
  let Q := Periods.square s s
  let S : Matrix (Site (L*s) (L*s) × Fin d) (Site (L*s) (L*s) × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0
  have hμ : D.ν 0 = gaussianCoords 0 S := by
    unfold Data.ν
    rw [D.cov_eq_noise, hC]
    rfl
  have h := conditional_scalar_coefficients D
  rw [hμ] at h
  let hW (j : ℕ) (z : Site (L*s) (L*s) × Fin d → ℝ) :=
    driftFiniteCoeff j (fun t => driftFiniteJointAction D.Q (D.T t) t (field z) 0)
  let p {n : ℕ} (b : (Fin n → DriftVertexSlot d) → ℝ) (z : Site (L*s) (L*s) × Fin d → ℝ) :=
    familySum g P Q b (field z) 0
  have h₁ (z) : hW 1 z = p V.p₂ z + p V.p₄ z := (hV (field z)).1
  have h₂ (z) : hW 2 z = p V.q₂ z + p V.q₄ z + p V.q₆ z := (hV (field z)).2
  change driftFiniteCoeff 1 f = (∫ z, hW 1 z ∂gaussianCoords 0 S) - _ ∧
    driftFiniteCoeff 2 f = (∫ z, hW 2 z ∂gaussianCoords 0 S) -
      ((∫ z, hW 1 z ^ 2 ∂gaussianCoords 0 S) - (∫ z, hW 1 z ∂gaussianCoords 0 S)^2)/2 - _ at h
  simp_rw [h₁, h₂] at h
  have hM {n : ℕ} (b : (Fin n → DriftVertexSlot d) → ℝ) (hb : CoarseVertexBound g r B b) :
      Integrable (p b) (gaussianCoords 0 S) ∧
        (∫ z, p b z ∂gaussianCoords 0 S) = M b :=
    scalarMoment_integral (L := L) (s := s) hd φ C b (coarse_abs_summable hr hb)
  obtain ⟨hp₂, he₂⟩ := hM V.p₂ V.hp₂
  obtain ⟨hp₄, he₄⟩ := hM V.p₄ V.hp₄
  obtain ⟨hq₂, heq₂⟩ := hM V.q₂ V.hq₂
  obtain ⟨hq₄, heq₄⟩ := hM V.q₄ V.hq₄
  obtain ⟨hq₆, heq₆⟩ := hM V.q₆ V.hq₆
  have hvar := scalarPair_variance (L := L) (s := s) hd φ C V.p₂ V.p₄
    (coarse_abs_summable hr V.hp₂) (coarse_abs_summable hr V.hp₄)
  change (∫ z, (p V.p₂ z + p V.p₄ z)^2 ∂gaussianCoords 0 S) -
      (∫ z, p V.p₂ z + p V.p₄ z ∂gaussianCoords 0 S)^2 =
      R V.p₂ V.p₂ + R V.p₄ V.p₂ + (R V.p₂ V.p₄ + R V.p₄ V.p₄) at hvar
  rw [hvar] at h
  have hm₁ : (∫ z, p V.p₂ z + p V.p₄ z ∂gaussianCoords 0 S) = M V.p₂ + M V.p₄ := by
    rw [integral_add hp₂ hp₄, he₂, he₄]
  have hm₂ : (∫ z, p V.q₂ z + p V.q₄ z + p V.q₆ z ∂gaussianCoords 0 S) =
      M V.q₂ + M V.q₄ + M V.q₆ := by
    have hq : Integrable (fun z => p V.q₂ z + p V.q₄ z) (gaussianCoords 0 S) :=
      hq₂.add hq₄
    rw [integral_add hq hq₆, integral_add hq₂ hq₄, heq₂, heq₄, heq₆]
  rw [hm₁, hm₂] at h
  exact h

end
end SigmaModel.DriftScalarWick
