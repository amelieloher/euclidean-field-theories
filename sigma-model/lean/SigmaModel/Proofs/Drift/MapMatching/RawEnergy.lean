module

public import SigmaModel.Proofs.Drift.MapMatching.VertexLocality
import all SigmaModel.Proofs.Drift.MapMatching.VertexLocality
import all SigmaModel.Proofs.Drift.MapMatching.LocalVertex
public import SigmaModel.Proofs.Drift.MapMatching.ChartVertices
public import SigmaModel.Proofs.Drift.MapMatching.EnergyLabels
import SigmaModel.Proofs.Drift.PlaneMap.TensorLimit
import SigmaModel.Proofs.Drift.FiniteSide.PolyResponse
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Localized unmasked energy coefficient tensors, L2181–L2192

Construct the spatial derivatives of the chart energy from each local
kinetic or polynomial term and its affine compensation.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

@[expose] def rawKinetic {d m : ℕ} (κ : Lattice → ℝ) : DriftTensor d Lattice (m+1) :=
  vertexFamilyTensor κ kineticLabels (driftDerivative kineticVertex)

@[expose] def rawPoly {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (g : Bool × Bool × Bool) : DriftTensor d Lattice (m+1) :=
  vertexFamilyTensor (a p.1 p.2) (polyLabels g) (driftDerivative polyVertex)

@[expose] def affineSubtractionCoeff (a : PolyCoef) (p : ℕ × ℕ) : ℝ :=
  ∑' r, a p.1 p.2 r * (if p.2 = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0)

@[expose] def rawCompensation {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ) :
    DriftTensor d Lattice (m+1) :=
  vertexFamilyTensor (fun _ : Unit => affineSubtractionCoeff a p)
    (fun _ => compensationLabels) (driftDerivative compensatingVertex)

@[expose] def rawPolynomialFamily {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ) :
    DriftTensor d Lattice (m+1) :=
  (1/8 : ℝ) • (∑ g : Bool × Bool × Bool, rawPoly a p g) + (-1 : ℝ) • rawCompensation a p

@[expose] def rawEnergyTensor {d m : ℕ} (κ : Lattice → ℝ) (a : PolyCoef) (j : ℕ) :
    DriftTensor d Lattice (m+1) :=
  (if j = 0 then rawKinetic κ else 0) +
    ∑ p ∈ polyOrders.filter (fun p => 1 + p.1 - p.2 = j), rawPolynomialFamily a p

theorem rawKinetic_local {d m : ℕ} {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ F.rate) :
    IsDriftTensor h (rawKinetic (d := d) (m := m) κ) := by
  apply vertex_family_local _ _ _ hh
  · have hdiam (z : Lattice) : vertexDiameter (kineticLabels z) ≤ euclNorm z := by
      apply ciSup_le
      intro i
      apply ciSup_le
      intro j
      fin_cases i <;> fin_cases j
      · simp [kineticLabels, euclNorm]
      · simp [kineticLabels]
      · simp [kineticLabels, ObsTorus.euclNorm_neg]
      · simp [kineticLabels, euclNorm]
    refine summable_of_sum_le (c := F.upper) (fun _ => by positivity) fun s => ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay s)
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hdiam z) hh).trans
      (mul_le_mul_of_nonneg_right hr (ObsTorus.euclNorm_nonneg z)))
  · exact DriftPlaneMap.derivative_multilinear kineticVertex

theorem rawPoly_local {d m : ℕ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {h : ℝ} (hh : 0 ≤ h) (hr : 2*h ≤ σ p.1 p.2) (g : Bool × Bool × Bool) :
    IsDriftTensor h (rawPoly (d := d) (m := m) a p g) := by
  apply vertex_family_local _ _ _ hh
  · refine (coefficient_length_summable ha hp hr).of_nonneg_of_le (fun _ => by positivity)
      fun r => ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hd : vertexDiameter (polyLabels g r) ≤ 2 * totalLength r :=
      ciSup_le fun i => ciSup_le fun j => polyLabels_distance g r i j
    exact (mul_le_mul_of_nonneg_left hd hh).trans_eq (by ring)
  · exact DriftPlaneMap.derivative_multilinear polyVertex

theorem rawCompensation_local {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    {h : ℝ} (hh : 0 ≤ h) : IsDriftTensor h (rawCompensation (d := d) (m := m) a p) := by
  apply vertex_family_local _ _ _ hh Summable.of_finite
  exact DriftPlaneMap.derivative_multilinear compensatingVertex

private theorem vertex_family_iso {d m : ℕ} {R J : Type} [Fintype J]
    (a : R → ℝ) (η : R → J → Lattice) (D : DriftTensor d J (m+1))
    (hD : IsDriftIsotropic D) : IsDriftIsotropic (vertexFamilyTensor a η D) := by
  intro R I w
  unfold vertexFamilyTensor
  apply tsum_congr
  intro r
  congr 1
  unfold localVertexTensor
  exact Finset.sum_congr rfl fun U _ => by rw [hD R U w]

theorem rawKinetic_iso {d m : ℕ} (κ : Lattice → ℝ) :
    IsDriftIsotropic (rawKinetic (d := d) (m := m) κ) := by
  apply vertex_family_iso
  apply vertex_jet_iso
  intro R u
  simp [kineticVertex, vertexGram_iso]

theorem rawPoly_iso {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ) (g : Bool × Bool × Bool) :
    IsDriftIsotropic (rawPoly (d := d) (m := m) a p g) := by
  apply vertex_family_iso
  apply vertex_jet_iso
  intro R u
  simp [polyVertex, vertexTang_iso]

theorem rawCompensation_iso {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ) :
    IsDriftIsotropic (rawCompensation (d := d) (m := m) a p) := by
  apply vertex_family_iso
  apply vertex_jet_iso
  intro R u
  simp [compensatingVertex, vertexTang_iso]

end
end SigmaModel.DriftMapMatching
