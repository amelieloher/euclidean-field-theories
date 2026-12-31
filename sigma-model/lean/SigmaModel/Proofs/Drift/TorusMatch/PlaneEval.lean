module

public import SigmaModel.Statements.Drift.FormalJets
import SigmaModel.Proofs.Step.Exact.Match
import SigmaModel.Proofs.Step.Taylor.EnergyEval
import SigmaModel.Proofs.Step.Taylor.PolyEval
import SigmaModel.Proofs.Step.LowKernels.Orders
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Step.Exact.EnergyRows
import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# DriftFormalTorusMatch, L2231–L2243

Evaluation of the plane matching identities on an arbitrary bounded readout.
The evaluation argument adapts Step/Taylor/MatchedEval.lean in sigma-model.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux ModelTaylorAux LowKernelEstimates

private theorem match_second_eval {n : ℕ} {I : FormalInput Lattice Lattice}
    {F : FormalOutput} {φ : Leg Lattice Lattice → Amb n}
    (hmatch : I.second 0 = MvPowerSeries.C F.d₂ + F.α • I.energyCoef 2 +
      polySeries I.sym (F.poly 1 1) + polySeries I.sym (F.poly 1 2))
    (hE₂ : (I.energyCoef 2).HasEval φ)
    (h₁₁ : (polySeries I.sym (F.poly 1 1)).HasEval φ)
    (h₁₂ : (polySeries I.sym (F.poly 1 2)).HasEval φ) :
    (I.second 0).eval φ = F.d₂ + F.α * (I.energyCoef 2).eval φ +
      (polySeries I.sym (F.poly 1 1)).eval φ +
      (polySeries I.sym (F.poly 1 2)).eval φ := by
  have hα := hasEval_smul F.α hE₂
  have h₁ := hasEval_add (hasEval_C (φ := φ) F.d₂).1 hα.1
  have h₂ := hasEval_add h₁.1 h₁₁
  have h₃ := hasEval_add h₂.1 h₁₂
  rw [hmatch, h₃.2, h₂.2, h₁.2, hα.2, (hasEval_C (φ := φ) F.d₂).2]

private theorem match_fourth_eval {n : ℕ} {I : FormalInput Lattice Lattice}
    {F : FormalOutput} {φ : Leg Lattice Lattice → Amb n}
    (hmatch : I.fourth 0 = MvPowerSeries.C F.d₄ + F.ζ • I.energyCoef 2 +
      F.α • I.energyCoef 4 + polySeries I.sym (F.poly 2 1) +
      polySeries I.sym (F.poly 2 2) + F.α • polySeries I.sym (F.poly 1 2) +
      polySeries I.sym (F.poly 2 3))
    (hE₂ : (I.energyCoef 2).HasEval φ) (hE₄ : (I.energyCoef 4).HasEval φ)
    (h₁₂ : (polySeries I.sym (F.poly 1 2)).HasEval φ)
    (h₂₁ : (polySeries I.sym (F.poly 2 1)).HasEval φ)
    (h₂₂ : (polySeries I.sym (F.poly 2 2)).HasEval φ)
    (h₂₃ : (polySeries I.sym (F.poly 2 3)).HasEval φ) :
    (I.fourth 0).eval φ = F.d₄ + F.ζ * (I.energyCoef 2).eval φ +
      F.α * (I.energyCoef 4).eval φ + (polySeries I.sym (F.poly 2 1)).eval φ +
      (polySeries I.sym (F.poly 2 2)).eval φ +
      F.α * (polySeries I.sym (F.poly 1 2)).eval φ +
      (polySeries I.sym (F.poly 2 3)).eval φ := by
  have hζ := hasEval_smul F.ζ hE₂
  have hα₄ := hasEval_smul F.α hE₄
  have hαP := hasEval_smul F.α h₁₂
  have h₁ := hasEval_add (hasEval_C (φ := φ) F.d₄).1 hζ.1
  have h₂ := hasEval_add h₁.1 hα₄.1
  have h₃ := hasEval_add h₂.1 h₂₁
  have h₄ := hasEval_add h₃.1 h₂₂
  have h₅ := hasEval_add h₄.1 hαP.1
  have h₆ := hasEval_add h₅.1 h₂₃
  rw [hmatch, h₆.2, h₅.2, h₄.2, h₃.2, h₂.2, h₁.2, hζ.2, hα₄.2,
    hαP.2, (hasEval_C (φ := φ) F.d₄).2]

private theorem energy_hasEval_of_rows {n : ℕ} (I : FormalInput Lattice Lattice)
    {c₀ : ℝ} {A : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hA : ObsFold.AbsBound A) (hr : I.rows' = rowKer unitStep c₀ A)
    (φ : Leg Lattice Lattice → Amb n) {R : ℝ} (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) :
    (I.energyCoef 2).HasEval φ ∧ (I.energyCoef 4).HasEval φ := by
  have hm (r : RowOf Lattice) : ∑' x, I.rows' r x = 0 := by
    rw [hr]
    exact ExactMatch.row_mass hA r
  have habs (r : RowOf Lattice) : Summable fun x => |I.rows' r x| := by
    rw [hr]
    simpa only [Real.norm_eq_abs] using (ObsTorus.row_abs c₀ hA).row r
  obtain ⟨hE₂, _, hE₄, _⟩ := energy_eval φ hR hφ I habs hm
  exact ⟨hE₂, hE₄⟩

private theorem energy_hasEval {n : ℕ}
    {𝒞 : StepClass} {𝒯 : FormalTower} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (i : ℕ)
    (φ : Leg Lattice Lattice → Amb n) {R : ℝ} (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) :
    let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
    (I.energyCoef 2).HasEval φ ∧ (I.energyCoef 4).HasEval φ := by
  let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
  change (I.energyCoef 2).HasEval φ ∧ (I.energyCoef 4).HasEval φ
  obtain ⟨q, b, hq, hb⟩ := StepSymmetry.regular_small (hreg.adapted i)
  have hA : ObsFold.AbsBound (𝒯.ops i).root' := ObsFold.AbsBound.of_weighted hq.le
    (fun e f => ObsEnergy.dist_nonneg Periods.plane e.1 f.1) hb.root'
  have hr : I.rows' = rowKer unitStep 𝒯.c₀ (𝒯.ops i).root' := by
    change rowKer unitStep 𝒯.c₀ ((𝒯.ops i).fold Periods.plane Periods.plane).root' = _
    rw [StepOps.fold_plane]
  exact energy_hasEval_of_rows I hA hr φ hR hφ

/-- The two Step matching identities may be evaluated at any bounded field
of external tangent legs, without introducing a scale or a spatial cutoff. -/
theorem plane_match_eval {n : ℕ}
    {𝒞 : StepClass} {𝒯 : FormalTower} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (i : ℕ)
    {σ : ℕ → ℕ → ℝ} {K R : ℝ} (ha : ∀ i, CoefBound (𝒯.poly i) σ K)
    (φ : Leg Lattice Lattice → Amb n) (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) :
    let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
    let E := fun m => (I.energyCoef m).eval φ
    let P := fun j h => (polySeries I.sym (𝒯.poly (i+1) j h)).eval φ
    (I.second 0).eval φ = (𝒯.out i).d₂ + 𝒯.α i * E 2 + P 1 1 + P 1 2 ∧
      (I.fourth 0).eval φ = (𝒯.out i).d₄ + 𝒯.ζ i * E 2 + 𝒯.α i * E 4 +
        P 2 1 + P 2 2 + 𝒯.α i * P 1 2 + P 2 3 := by
  let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
  let F := 𝒯.out i
  have he := FormalMatch.proof 𝒞 (𝒯.grid i) (𝒯.ops i) 𝒯.sym (κ i) (C i)
    (ε i) (ε (i+1)) (hreg.adapted i) 𝒯.n (𝒯.poly i) (positiveRates σ) K
    (positiveRates_pos σ) (coef_inBox (ha i))
  rw [← hreg.c₀_eq] at he
  have hmatch₂ : I.second 0 = MvPowerSeries.C F.d₂ + F.α • I.energyCoef 2 +
      polySeries I.sym (F.poly 1 1) + polySeries I.sym (F.poly 1 2) := he.1
  have hmatch₄ : I.fourth 0 = MvPowerSeries.C F.d₄ + F.ζ • I.energyCoef 2 +
      F.α • I.energyCoef 4 + polySeries I.sym (F.poly 2 1) +
      polySeries I.sym (F.poly 2 2) + F.α • polySeries I.sym (F.poly 1 2) +
      polySeries I.sym (F.poly 2 3) := he.2.1
  obtain ⟨hE₂, hE₄⟩ := energy_hasEval hreg i φ hR hφ
  have hbox := coef_inBox (ha (i+1))
  have hP (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      (polySeries I.sym (F.poly p.1 p.2)).HasEval φ :=
    (polySeries_eval_sum I.sym _ (positiveRates_pos σ p).le (hbox p hp) hR φ hφ).1
  exact ⟨match_second_eval hmatch₂ hE₂ (hP (1,1) (by decide)) (hP (1,2) (by decide)),
    match_fourth_eval hmatch₄ hE₂ hE₄ (hP (1,2) (by decide))
      (hP (2,1) (by decide)) (hP (2,2) (by decide)) (hP (2,3) (by decide))⟩

end SigmaModel.DriftTorusMatch
