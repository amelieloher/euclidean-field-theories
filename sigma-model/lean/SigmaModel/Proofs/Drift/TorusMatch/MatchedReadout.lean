module

public import SigmaModel.Proofs.Drift.TorusMatch.MatchedPoly
public import SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
public import SigmaModel.Proofs.Drift.TorusMatch.EnergyFold
import SigmaModel.Proofs.Step.Symmetry.Symmetry
import SigmaModel.Proofs.Step.Taylor.EvalMove
import SigmaModel.Proofs.Step.LowKernels.Orders
import all SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Plane matching read in the finite output chart, L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ModelTaylorAux LowKernelEstimates FormalContraction
open ObsTorus ObsTorus.PeriodQuotient

/-- Periodic evaluation of the matched plane identities, at an arbitrary
origin, using the exact finite kinetic coefficients. -/
theorem matched_readout {d L s : ℕ} [NeZero L] [NeZero s]
    (φ : ℝ → ℝ) {𝒞 : StepClass} {𝒯 : FormalTower} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hn : 𝒯.n = d+1)
    (hg : 𝒯.grid = fun _ => ordinaryGrid φ L) (hs : 𝒯.sym = Finset.univ)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : ∀ i, CoefBound (𝒯.poly i) σ K)
    (i : ℕ) (y : Lattice) (v : Site s s → Amb d) (hv : ‖v‖ ≤ 1) :
    let P := Periods.square s s
    let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
    let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
    let o := P.proj y
    let E (j : ℕ) := driftEvalFormalOuter (PowerSeries.coeff j (J.energyAt o)) v
    let A (j h : ℕ) := DriftTorus.anchorPoly P Finset.univ (𝒯.poly (i+1)) (j,h) o
      (fun x y => inner ℝ (v x) (v y))
    driftEvalFormalOuter (I.second y) (v ∘ P.proj) =
      (𝒯.out i).d₂ + 𝒯.α i * E 2 + A 1 1 + A 1 2 ∧
    driftEvalFormalOuter (I.fourth y) (v ∘ P.proj) =
      (𝒯.out i).d₄ + 𝒯.ζ i * E 2 + 𝒯.α i * E 4 +
        A 2 1 + A 2 2 + 𝒯.α i * A 1 2 + A 2 3 := by
  let P := Periods.square s s
  let T := Periods.square (L*s) (L*s)
  let o := P.proj y
  let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
  let J := 𝒯.input i (𝒯.poly i) T P
  let ψ : Leg (Site (L*s) (L*s)) (Site s s) → Amb (d+1) :=
    legValue (commonPole d) (pad ∘ v) 0
  let ξ : Leg Lattice Lattice → Amb (d+1) :=
    legValue (commonPole d) (fun x => pad (v (P.proj x))) 0
  let ξ' := ξ ∘ Leg.mapOut (· + y)
  have hφ : ∀ a, ‖ψ a‖ ≤ 1 := by
    intro a
    cases a with
    | pole => simpa [ψ,legValue] using (commonPole_norm d).le
    | out z => exact (pad_norm_eq _).le.trans ((norm_le_pi_norm v z).trans hv)
    | noise z => simp [ψ,legValue]
  have hξ (a : Leg Lattice Lattice) : ‖ξ' a‖ ≤ 1 := by
    cases a with
    | pole => exact (commonPole_norm d).le
    | out x => exact (pad_norm_eq _).le.trans ((norm_le_pi_norm v _).trans hv)
    | noise x => simp [ξ',ξ,Leg.mapOut,legValue]
  have hO := hreg.adapted i
  have hOrd := FormalSymmetry.proof 𝒞 (𝒯.grid i) (𝒯.ops i) 𝒯.sym (κ i)
    (C i) (ε i) (ε (i+1)) hO 𝒯.n (𝒯.poly i) (positiveRates σ) K
    (positiveRates_pos σ) (coef_inBox (ha i))
  rw [← hreg.c₀_eq] at hOrd
  have hm := hOrd.1 Lattice Lattice Periods.plane Periods.plane
    (FormalContraction.plane_coarse (𝒯.grid i)) 0 y
  have hequiv : (⇑(Equiv.addRight y) : Lattice → Lattice) = (· + y) := by
    funext x
    rfl
  have h₂ := Gram.IsMoved.eval_eq (Equiv.addRight y) (by simpa only [zero_add,hequiv] using hm.1) ξ
  have h₄ := Gram.IsMoved.eval_eq (Equiv.addRight y)
    (by simpa only [zero_add,hequiv] using hm.2.1) ξ
  have hmE (j : ℕ) := Gram.IsMoved.eval_eq (Equiv.addRight y)
    (by simpa only [zero_add,hequiv] using hm.2.2 j) ξ
  change (I.second y).eval ξ = (I.second 0).eval ξ' at h₂
  change (I.fourth y).eval ξ = (I.fourth 0).eval ξ' at h₄
  have hmatch := plane_match_eval hreg i ha ξ' le_rfl hξ
  dsimp only at hmatch
  have hE (j : ℕ) (hj : j ≤ 6) : (I.energyCoef j).eval ξ' =
      (PowerSeries.coeff j (J.energyAt o)).eval ψ := by
    change (PowerSeries.coeff j (I.energyAt 0)).eval ξ' = _
    have hE' := hmE j
    change (PowerSeries.coeff j (I.energyAt y)).eval ξ =
      (PowerSeries.coeff j (I.energyAt 0)).eval ξ' at hE'
    rw [← hE']
    rw [hg,hs] at hO
    have he : inner ℝ (ψ Leg.pole) (ψ Leg.pole) = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp [ψ,legValue,commonPole_norm]
    have hfold := regular_energy_fold hO Finset.univ_nonempty T P
      (ObsFold.square_coarse φ L s) (d+1) ψ he (fun z => pad_tangent_eq (v z)) hφ y j hj
    dsimp only at hfold
    have hpull : pullLegs (fineSites T P hO.regular.grid.lawful (ObsFold.square_coarse φ L s))
        (coarseSites P) ψ = ξ := by
      funext a
      cases a <;> rfl
    rw [hpull] at hfold
    simp only [I,J,FormalTower.input,hn,hg,hs,hreg.c₀_eq,o]
    exact hfold
  have hP (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      (polySeries I.sym (𝒯.poly (i+1) p.1 p.2)).eval ξ' =
        DriftTorus.anchorPoly P Finset.univ (𝒯.poly (i+1)) p o
          (fun x y => inner ℝ (v x) (v y)) := by
    have h := projected_poly_eval P Finset.univ (𝒯.poly (i+1)) (ha (i+1)) p hp o
      (commonPole d) (pad ∘ v)
    simp only [Function.comp_apply,pad_inner] at h
    have heq : ξ' = legValue (commonPole d) (fun x => pad (v (o+P.proj x))) 0 := by
      funext a
      cases a <;> simp [ξ',ξ,Leg.mapOut,legValue,o,map_add,add_comm]
    rw [heq]
    simpa [I,FormalTower.input,formalInput,hs] using h
  dsimp only
  unfold driftEvalFormalOuter
  change (I.second y).eval ξ = _ ∧ (I.fourth y).eval ξ = _
  rw [h₂,h₄,hmatch.1,hmatch.2]
  rw [hE 2 (by decide),hE 4 (by decide)]
  rw [hP (1,1) (by decide),hP (1,2) (by decide),hP (2,1) (by decide),
    hP (2,2) (by decide),hP (2,3) (by decide)]
  simp [ψ,pad,commonPole,o,J,P,T,Function.comp_def]

end SigmaModel.DriftTorusMatch


