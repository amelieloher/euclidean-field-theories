module

public import Phi44.Proofs.S8b.Fixed.FlowFitReadout
import Phi44.Proofs.S8b.Fixed.CloseFit
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef

/-! The close-stop comparison on the physical flow, paper line 2444. -/

open Filter Set
open scoped Matrix Topology

namespace Phi44.Proofs.Fixed

variable {b Q m : ℕ} [NeZero b] [NeZero Q]

/-- At the two fitted points, the projected input comparison yields
a modulus for the three coordinates of the physical flow. -/
public theorem close_flow_comparison (hAvg : FlowGaussianAverages.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q) {g : ℝ} (hg : 0 < g)
    {ρ E B : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hB : 0 ≤ B) :
    ∃ ω : ℝ → ℝ, (∀ h ≥ 0, 0 ≤ ω h) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0) ∧
    ∀ (M : ℕ), m ≤ M → ∀ {U U' : Set ℝ}, IsOpen U → IsOpen U' →
    ∀ {l l' t t' θ : ℝ}, l ∈ U → l' ∈ U' → t ∈ Ioc (0 : ℝ) 1 → t' ∈ Ioc (0 : ℝ) 1 →
    ∀ {ν r γ ν' r' γ' : ℝ → ℝ},
    (∀ a ∈ U, IsCoords b m (levelSide Q b M m) θ t (flowEnergy b Q M a g m) (ν a) (r a) (γ a)) →
    (∀ a ∈ U', IsCoords b m (levelSide Q b M m) θ t' (flowEnergy b Q M a g m) (ν' a) (r' a) (γ' a)) →
    ν l ∈ Ioo (1 / 2 : ℝ) 2 → ν' l' ∈ Ioo (1 / 2 : ℝ) 2 →
    DifferentiableAt ℝ ν l → DifferentiableAt ℝ r l →
    DifferentiableAt ℝ ν' l' → DifferentiableAt ℝ r' l' →
    DerivBound ρ 4 (flowEnergy b Q M l g m) E → DerivBound ρ 4 (flowEnergy b Q M l' g m) E →
    (∃ D : ℝ → ℝ, ∀ v ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b m (levelSide Q b M m) t (flowEnergy b Q M l g m))
        (D v) (Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v) →
    (∃ D : ℝ → ℝ, ∀ v ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b m (levelSide Q b M m) t' (flowEnergy b Q M l' g m))
        (D v) (Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v) →
    (∀ v v', v ∈ Ioo (1 / 2 : ℝ) 2 → v' ∈ Ioo (1 / 2 : ℝ) 2 →
      ∀ h, |l' - l| + |v' - v| + |t' - t| ≤ h →
      FitScalarsBound (comparisonScale h) B
        (evaluateFit b m (levelSide Q b M m) (fun u => flowEnergy b Q M u g m) l v t)
        (evaluateFit b m (levelSide Q b M m) (fun u => flowEnergy b Q M u g m) l' v' t')) →
    |ν l - ν' l'| + |γ l - γ' l'| + |zCoord b m ν r l - zCoord b m ν' r' l'| ≤
      ω (|l - l'| + |t - t'|) := by
  let scale := ((b : ℝ) ^ m)⁻¹ ^ 2
  obtain ⟨ω, hω, hlim, hclose⟩ := close_fit_comparison hB (sq_nonneg ((b : ℝ) ^ m)⁻¹)
  refine ⟨ω, hω, hlim, ?_⟩
  intro M hm U U' hU hU' l l' t t' θ hl hl' ht ht' ν r γ ν' r' γ' hC hC' hv hv' hν hr hν' hr' h4 h4' hD hD' hp
  let N := levelSide Q b M m
  let F (u : ℝ) := flowEnergy b Q M u g m
  let a (v : ℝ) := evaluateFit b m N F l v t
  let a' (v : ℝ) := evaluateFit b m N F l' v t'
  have hEval := flow_fit_readout hAvg hb ho hQ hg hm ht hU hl hν hr hC hv hρ hE h4 hD
  have hEval' := flow_fit_readout hAvg hb ho hQ hg hm ht' hU' hl' hν' hr' hC' hv' hρ hE h4' hD'
  obtain ⟨_, _, _, _, hRef⟩ := referenceTotalsPartRef
  have hN : Even N := hQ.mul_right _
  have he {u w : ℝ} (v : ℝ) (hv : v ∈ Icc (1 / 2 : ℝ) 2) (hw : w ∈ Ioc (0 : ℝ) 1)
      (hs : 1 ≤ w * (N : ℝ) ^ 2) :
      (evaluateFit b m N F u v w).psi = coordPsi b m N w (F u) v :=
    evaluateFit_psi (hRef b hb ho N hN m v hv w hw hs).2.2.2.2.1
  have he₁ (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) : (a u).psi = coordPsi b m N t (F l) u :=
    he u hu ht (hC l hl).1.2.1
  have he₂ (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) : (a' u).psi = coordPsi b m N t' (F l') u :=
    he u hu ht' (hC' l' hl').1.2.1
  have hzero : (a (ν l)).psi = 0 := (he₁ _ (Ioo_subset_Icc_self hv)).trans (hC l hl).2.2.2.2.1
  have hzero' : (a' (ν' l')).psi = 0 := (he₂ _ (Ioo_subset_Icc_self hv')).trans (hC' l' hl').2.2.2.2.1
  obtain ⟨D, hD⟩ := hD
  have hD₁ (v : ℝ) (hv : v ∈ Icc (1 / 2 : ℝ) 2) :
      HasDerivWithinAt (fun u => (a u).psi) (D v) (Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v :=
    ⟨(hD v hv).1.congr he₁ (he₁ v hv), (hD v hv).2⟩
  have h₀ : 0 ≤ |l - l'| + |t - t'| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have heq₁ : γ l = (a (ν l)).coupling := hEval.2.1
  have heq₂ : γ' l' = (a' (ν' l')).coupling := hEval'.2.1
  have hz₁ : zCoord b m ν r l = scale * (a (ν l)).scaledZ := hEval.2.2
  have hz₂ : zCoord b m ν' r' l' = scale * (a' (ν' l')).scaledZ := hEval'.2.2
  rw [heq₁, heq₂, hz₁, hz₂]
  exact hclose h₀ hv hv' rfl rfl hzero hzero' hD₁ hEval.1 hEval'.1 (fun v v' hv hv' h hh =>
    hp v v' hv hv' h (by linarith only [hh, abs_sub_comm l l', abs_sub_comm t t']))

end Phi44.Proofs.Fixed
