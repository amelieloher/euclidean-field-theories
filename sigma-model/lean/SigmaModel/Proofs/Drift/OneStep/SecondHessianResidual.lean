module

public import SigmaModel.Proofs.Drift.OneStep.SecondHessianCoefficient
public import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit

/-!
# Residual of the order-two Hessian equation

L2406–L2408. Matching and convergence of the finite time jets
identify the residual after subtracting the sharp directional
Schur term. The residual is even and localized because the
matched scalar coefficients and the sharp term are localized.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard

@[expose] noncomputable def squareSecondResidual {d L : ℕ} [NeZero L] {h : ℝ}
    (hd : 0 < d) (φ : ℝ → ℝ) (s : ℕ) (T : DriftSeries d Lattice)
    (hT : IsDriftJetLocal h T) (hA₁ : driftAffine (T.K 1 0) = 0)
    (x : Site (s+3) (s+3)) : ℝ :=
  let e : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
  let W := localized_series_direction T hT 1 hA₁ (T.F 1) (hT.2.1 1)
  squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 2 x / 2 +
    squareCorrectionDerivative (L := L) φ s (T.eval 0) W 2 0 ![0,x] (fun _ => e) +
    squareCorrections φ L s (T.eval 0) 2 1 ![0,x] (fun _ => e)

theorem second_hessian_residual_limit {d L : ℕ} [NeZero L] (hd : 0 < d)
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-a * euclNorm (y-x)))
    (T T' : DriftSeries d Lattice) (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T')
    (hForm : IsForm F (T.K 0 0)) (hA₁ : driftAffine (T.K 1 0) = 0)
    (hA₂ : driftAffine (T.K 2 0) = 0)
    (M : ℝ → DriftTensors d Lattice) {α ζ E c : ℝ} (hE : 0 ≤ E) (hc : 0 < c)
    (hMatch : DriftMapMatches M T' α ζ) (hJet : DriftMapJetBound φ L T M E c)
    (D : Lattice → ℝ)
    (hD : ∀ x, Tendsto (fun s => squareSchurDirection φ L s (T.K 0 0) (T.K 2 0) 1
      ((squarePeriods s).proj x)) atTop (𝓝 (D x))) :
    let Z := T'.K 2 0 + ζ • T'.K 0 0-D
    ∀ x, Tendsto (fun s => squareSecondResidual (L := L) hd φ s T hT hA₁ ((squarePeriods s).proj x))
      atTop (𝓝 (Z x)) := by
  intro Z x
  let e : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
  have h := scalar_finite_jet_limit hd hE hc hT' hMatch hJet 2 0 x
  simp only [driftMapTimeJet, matching_scalar_entry hd hMatch] at h
  norm_num at h
  have h' := (h.div_const 2).sub (hD x)
  have hz : (2*(T'.K 2 0 x+ζ*T'.K 0 0 x))/2-D x = Z x := by
    simp [Z]
  rw [hz] at h'
  refine h'.congr fun s => ?_
  have hI : (squarePeriods s).proj ∘ (![0,x] : Fin 2 → Lattice) =
      ![0,(squarePeriods s).proj x] := by
    funext j
    fin_cases j <;> simp
  have hEq := square_second_hessian_coefficient hd hg hh hε ha hR hsetup T hT hForm hA₁ hA₂
    s ((squarePeriods s).proj x)
  rw [hI,hEq]
  simp only [squareSecondResidual]
  ring

end SigmaModel.DriftMapOneStepBounds

