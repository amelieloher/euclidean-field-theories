module

public import SigmaModel.Statements.Stiff.ClockSupply
import SigmaModel.Proofs.Drift.MapContraction.Closed.DriftMapContraction
import SigmaModel.Proofs.Drift.MapMatching.Closed.DriftFormalMap
import SigmaModel.Proofs.Drift.OrdinaryTower.Closed.OrdinaryTower
import SigmaModel.Proofs.Drift.Rate.Closed.DriftRate
import SigmaModel.Proofs.Step.BoxComparison.Closed.FormalBox
import SigmaModel.Proofs.Stiff.ClockTrajectory.ZeroLevel

/-!
# `ClockTrajectory`: the trajectory of Paper 1 with the bounds which the clock uses
P2:L2978–2991. The class is that of `OrdinaryTower`, so it precedes the width; `FormalBox` bounds
the polynomials, `α` and `ζ`; `DriftFormalMap` gives the plane jets and the trajectory,
`DriftMapContraction` the bound of the jets, `DriftRate` the rate. The width depends on the class
only.
-/

public section

open SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel

theorem ClockTrajectory.proof : ClockTrajectory.Stmt := by
  intro d hd φ hφ
  obtain ⟨𝒞, Bt, L₁, tower⟩ := OrdinaryTower.proof (d+1) (by omega) φ hφ
  have hF : IsForm 𝒞.F laplaceForm := by
    have : NeZero (2 ^ (L₁ + 1)) := ⟨by positivity⟩
    obtain ⟨𝒯, κ, C, ε, -, -, -, hT, -⟩ := tower (2 ^ (L₁ + 1))
      ((Nat.lt_succ_self L₁).le.trans (Nat.lt_two_pow_self).le) ⟨L₁ + 1, rfl⟩
    exact hT.base ▸ (hT.adapted 0).regular.form
  obtain ⟨h₁, hh₁, formal⟩ := DriftFormalMap.proof d hd φ hφ 𝒞
  obtain ⟨h₂, hh₂, contraction⟩ := DriftMapContraction.proof d hd φ hφ 𝒞.F
  refine ⟨𝒞.F, hF, min h₁ h₂, lt_min hh₁ hh₂, fun h hh hle => ?_⟩
  obtain ⟨L₂, formal⟩ := formal h hh (hle.trans (min_le_left _ _))
  obtain ⟨L₃, contraction⟩ := contraction h hh (hle.trans (min_le_right _ _))
  obtain ⟨L₄, -, rate⟩ := DriftRate.proof d hd φ hφ 𝒞
  obtain ⟨ℓ₀, box⟩ := polyBounds FormalBox.proof 𝒞 (d+1)
  refine ⟨max 2 (max L₁ (max ℓ₀ (max L₂ (max L₃ L₄)))), le_max_left _ _, fun L _ hL hdy => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨-, hL1, hℓ, hL2, hL3, hL4⟩ := hL
  obtain ⟨𝒯, κ, C, ε, hn, hg, hsym, hT, -⟩ := tower L hL1 hdy
  obtain ⟨σ, 𝒜, K, hσ, hK, box⟩ := box L
  have hside : ∀ i, (𝒯.grid i).side = L := fun i => by rw [hg]; rfl
  have box := box 𝒯 κ C ε hn hT (fun i => by rw [hside i]; exact ⟨hℓ, le_rfl⟩)
  -- one bound for the polynomials and the two scalar coefficients
  let U := max K (∑ p ∈ polyOrders, |𝒜 p|)
  have hcoef : ∀ i, CoefBound (𝒯.poly i) (fun j m => σ (j, m)) U := fun i p hp =>
    ⟨(hσ p).1, fun S =>
      (((box i).1.coefBound (fun p => (hσ p).1) p hp).2 S).trans (le_max_right _ _)⟩
  have hαζ : ∀ i, |𝒯.α i| + |𝒯.ζ i| ≤ U := fun i => by
    refine le_trans ?_ (le_max_left _ _)
    have := (box i).2
    have := abs_nonneg (𝒯.out i).d₂
    have := abs_nonneg (𝒯.out i).d₄
    linarith
  obtain ⟨T, M, hloc, -, traj⟩ := formal L hL2 hdy 𝒯 κ C ε _ U hn hg hsym hT hcoef
  obtain ⟨CJ, ρJ, hCJ, -, -, contraction⟩ := contraction L hL3 hdy
  obtain ⟨Cr, ρ, rate⟩ := rate L hL4 hdy
  obtain ⟨-, hρ, hρ1, rate⟩ := rate 𝒯 κ C ε _ U hn hg hsym hT hcoef hαζ
  have hform : ∀ i, IsForm 𝒞.F (κ i) := fun i => (hT.adapted i).regular.form
  have htower : IsFreeTower (fun _ => ordinaryGrid φ L) κ C := hg ▸ hT.tower
  have jets := contraction κ C 𝒯.poly T M 𝒯.α 𝒯.ζ hT.base 𝒯.poly_zero hform htower traj hloc
  let B := max 1 (max CJ (max U Cr))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBJ : CJ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBU : U ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hBr : Cr ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨hjet, hK0, -⟩ := traj 0
  rw [hT.base, 𝒯.poly_zero] at hjet
  rw [hT.base] at hK0
  have hzero : ZeroLevel (T 0) := ClockTrajectory.zeroLevel_of_energyJet (by omega) hh (hloc 0)
    (hsym ▸ hjet) hK0
  have hjets : ∀ i, IsDriftJetLocal h (T i) ∧
      driftSeriesNorm h (T i) ⟨0,0,0⟩ ≤ ENNReal.ofReal B ∧ |𝒯.α i| + |𝒯.ζ i| ≤ B := fun i =>
    ⟨hloc i, (jets i).1.trans (ENNReal.ofReal_le_ofReal hBJ), (hαζ i).trans hBU⟩
  have hrate : ∀ i, |𝒯.α i + stiffGamma (d+1) L| +
      |𝒯.ζ i + stiffGamma (d+1) L / (2*Real.pi)| ≤ B*ρ^i := fun i =>
    (rate i).trans (mul_le_mul_of_nonneg_right hBr (pow_nonneg hρ.le i))
  -- the fields of `IsReferenceTrajectory` in their order
  exact ⟨κ, C, 𝒯.poly, T, M, 𝒯.α, 𝒯.ζ, B, ρ, htower,
    ⟨hT.base, hform, traj, hzero, ⟨hB1, hρ, hρ1⟩, hjets, hrate⟩⟩

end SigmaModel
