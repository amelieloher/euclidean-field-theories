module

public import SigmaModel.Proofs.Drift.TorusMatch.MatchedReadout
public import SigmaModel.Proofs.Drift.TorusMatch.EnergyReadout
public import SigmaModel.Proofs.Drift.TorusMatch.ScaledReadout
import all SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.RotatedJets
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import SigmaModel.Proofs.Step.Exact.Match
import SigmaModel.Proofs.Step.Symmetry.Symmetry
import SigmaModel.Proofs.Step.Taylor.EvalMove

/-!
# The regular kinetic energy has vanishing odd chart coefficients and
a smooth moving readout, L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter LowKernelEstimates FormalContraction ObsTorus
open ObsTorus.PeriodQuotient LowExpansionAux
open scoped Topology

variable {d L s : ℕ} [NeZero L] [NeZero s]
variable {φ : ℝ → ℝ} {𝒞 : StepClass} {𝒯 : FormalTower}
variable {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
variable {σ : ℕ → ℕ → ℝ} {K : ℝ}

theorem tower_energy_odd (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hn : 𝒯.n = d+1)
    (hg : 𝒯.grid = fun _ => ordinaryGrid φ L) (hs : 𝒯.sym = Finset.univ)
    (ha : ∀ i, CoefBound (𝒯.poly i) σ K)
    (i : ℕ) (o : Site s s) (ψ : Leg (Site (L*s) (L*s)) (Site s s) → Amb (d+1))
    (he : inner ℝ (ψ Leg.pole) (ψ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (ψ Leg.pole) (ψ (.out y)) = 0)
    (hψ : ∀ a, ‖ψ a‖ ≤ 1) :
    let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)
    ∀ j ∈ ({0,1,3} : Finset ℕ), (PowerSeries.coeff j (J.energyAt o)).eval ψ = 0 := by
  let P := Periods.square s s
  let T := Periods.square (L*s) (L*s)
  let y := P.lift o
  let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
  let J := 𝒯.input i (𝒯.poly i) T P
  have hO := hreg.adapted i
  have hM := FormalMatch.proof 𝒞 (𝒯.grid i) (𝒯.ops i) 𝒯.sym (κ i) (C i) (ε i)
    (ε (i+1)) hO 𝒯.n (𝒯.poly i) (positiveRates σ) K (positiveRates_pos σ) (coef_inBox (ha i))
  have hS := FormalSymmetry.proof 𝒞 (𝒯.grid i) (𝒯.ops i) 𝒯.sym (κ i) (C i) (ε i)
    (ε (i+1)) hO 𝒯.n (𝒯.poly i) (positiveRates σ) K (positiveRates_pos σ) (coef_inBox (ha i))
  rw [← hreg.c₀_eq] at hM hS
  have hmove := hS.1 Lattice Lattice Periods.plane Periods.plane
    (plane_coarse (𝒯.grid i)) 0 y
  rw [hg,hs] at hO
  let ξ := pullLegs (fineSites T P hO.regular.grid.lawful (ObsFold.square_coarse φ L s))
    (coarseSites P) ψ
  dsimp only
  intro j hj
  have hj' : j ∈ ({0,1,3,5} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢
    tauto
  have hj₆ : j ≤ 6 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  have hfold := regular_energy_fold hO Finset.univ_nonempty T P
    (ObsFold.square_coarse φ L s) (d+1) ψ he ht hψ y j hj₆
  have hfold' : (PowerSeries.coeff j (I.energyAt y)).eval ξ =
      (PowerSeries.coeff j (J.energyAt o)).eval ψ := by
    simp only [I,J,FormalTower.input,hn,hg,hs,hreg.c₀_eq]
    dsimp only at hfold
    rw [P.proj_lift] at hfold
    exact hfold
  have hEq : (⇑(Equiv.addRight y) : Lattice → Lattice) = (·+y) := by
    funext x
    rfl
  have h := Gram.IsMoved.eval_eq (Equiv.addRight y)
    (by simpa only [zero_add,hEq] using hmove.2.2 j) ξ
  change (PowerSeries.coeff j (I.energyAt y)).eval ξ =
    (I.energyCoef j).eval (ξ ∘ Leg.mapOut (·+y)) at h
  have hz : I.energyCoef j = 0 := hM.2.2.2.2.1 j hj'
  change (PowerSeries.coeff j (J.energyAt o)).eval ψ = 0
  rw [← hfold',h,hz]
  simp [Gram.eval]

theorem relative_path_small (v : Site s s → Amb d) (o : Site s s) (hv : ‖v‖ ≤ 1/4) :
    ∀ᶠ g : ℝ in 𝓝 0, ‖relativePath v o (g^2)‖ ≤ 1 := by
  have hc : ContinuousAt (fun g : ℝ => relativePath v o (g^2)) 0 := by
    have h₁ := (relativePath_smooth v o).continuousAt
    have h₂ : ContinuousAt (relativePath v o) ((0:ℝ)^2) := by simpa using h₁
    exact ContinuousAt.comp (f := fun g : ℝ => g^2) h₂ (by fun_prop)
  have h0 : ‖relativePath v o ((0:ℝ)^2)‖ < 1 := by
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),relativePath_zero]
    exact (relative_field_budget v o hv).1.trans_lt (by norm_num)
  exact (hc.norm.eventually_lt_const h0).mono fun _ h => h.le

omit [NeZero L] in
/-- All legs of the moving common-chart frame lie in the unit budget
near alignment for the fields used in the spatial estimate. -/
theorem moving_readout_small (v : Site s s → Amb d) (o : Site s s) (hv : ‖v‖ ≤ 1/4) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ a : Leg (Site (L*s) (L*s)) (Site s s),
      ‖movingLegs (commonPole d) (pad ∘ v) 0 o g a‖ ≤ 1 := by
  have he : inner ℝ (commonPole d) (commonPole d) = 1 := by
    rw [real_inner_self_eq_norm_sq,commonPole_norm]; norm_num
  have ho (x : Site s s) :
      ∀ᶠ g : ℝ in 𝓝 0, ‖anchorField (commonPole d) (pad (v o)) (pad (v x)) g‖ ≤ 1 := by
    have h := (anchorField_smooth (commonPole d) (pad (v o)) (pad (v x)) 0).continuousAt.norm
    have h0 : ‖anchorField (commonPole d) (pad (v o)) (pad (v x)) 0‖ < 1 := by
      rw [anchorField_zero]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [pad_norm_eq,pad_norm_eq]
      linarith [(norm_le_pi_norm v o).trans hv,(norm_le_pi_norm v x).trans hv]
    exact (h.eventually_lt_const h0).mono fun _ h => h.le
  filter_upwards [Filter.eventually_all.mpr ho,
    moving_legs_tangent (commonPole d) he (pad ∘ v) (fun _ => pad_tangent_eq _)
      (0 : Site (L*s) (L*s) → Amb (d+1)) o] with g hg ht a
  cases a with
  | pole =>
    have h := ht.1
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg
      (movingLegs (X := Site (L*s) (L*s)) (commonPole d) (pad ∘ v) 0 o g Leg.pole)]
  | out x => exact hg x
  | noise x => simp [movingLegs,legValue]

end SigmaModel.DriftTorusMatch

