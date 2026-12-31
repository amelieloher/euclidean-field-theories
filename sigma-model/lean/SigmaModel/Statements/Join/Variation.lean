module

public import SigmaModel.Defs.Join.Variation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Lemma A (A1–A4) and B Taylor bounds
Replacement for P2:L4162–4171. A1 and A2 are split at the bond calculation;
A3 is the one-spin potential estimate. The uniform step estimate includes the
third-order error and speed on the actual normalized curves.
-/

@[expose] public section

namespace SigmaModel

open scoped ContDiff

/-- Lemma A1. Derivatives of the normalized explicit variations. -/
def JoinVariation.Stmt : Prop :=
  ∀ c w : Sph 3, ∀ a : Fin 3,
    inner ℝ (w : Amb 3) (joinVector c w a) = 0 ∧
    inner ℝ (w : Amb 3) (joinDrift c w) = 0 ∧
    (∀ χ τ : ℝ, joinRaw c w a χ τ ≠ 0 ∧ ‖joinCurve c w a χ τ‖ = 1) ∧
    (∀ χ : ℝ, ContDiff ℝ ∞ (joinCurve c w a χ) ∧
      joinCurve c w a χ 0 = w ∧
      deriv (joinCurve c w a χ) 0 = χ • joinVector c w a ∧
      deriv (deriv (joinCurve c w a χ)) 0 =
        χ ^ 2 • (joinDrift c w - ‖joinVector c w a‖ ^ 2 • (w : Amb 3))) ∧
    (∀ χ τ, joinCurve c c a χ τ = c ∧ joinCurve c w a 0 τ = w) ∧
    (∀ z : Sph 3,
      let u := joinDefect c w
      let v := joinDefect c z
      let s := joinBond w z
      ∑ j : Fin 3, inner ℝ (joinVector c w j) (joinVector c z j) =
        u * v + (u + v - s) * (1 - s)) ∧
    ∀ χ : ℝ,
      ∑ j : Fin 3, deriv (deriv (joinCurve c w j χ)) 0 =
        χ ^ 2 • ((-(1 + 2 * joinDefect c w)) • (w : Amb 3) +
          (1 + joinDefect c w) • (c : Amb 3))

/-- Lemma A2 and A4. The last equality treats a fixed boundary spin with
arbitrary spatial cutoff at that site. -/
def JoinBondVariation.Stmt : Prop :=
  ∀ c w z : Sph 3, ∀ X Y : ℝ, X ∈ Set.Icc 0 1 → Y ∈ Set.Icc 0 1 →
    let s := joinBond w z
    let u := joinDefect c w
    let v := joinDefect c z
    let D := joinSecond (fun a τ => joinBond (joinCurve c w a X τ)
      (joinCurve c z a Y τ))
    D = -(X ^ 2 + Y ^ 2) * s ^ 2 - (X ^ 2 - Y ^ 2) * s * (u - v) +
      (X - Y) ^ 2 * (u * v + (u + v - s) * (1 - s)) ∧
    D ≤ -(X ^ 2 + Y ^ 2) * s ^ 2 / 2 + 6 * (X - Y) ^ 2 * (u + v) ∧
    (z = c → D = -2 * X ^ 2 * s ^ 2)

/-- Lemma A3. Regularization is strictly positive before any derivative is read. -/
def JoinDefectVariation.Stmt : Prop :=
  ∀ c w : Sph 3, ∀ χ : ℝ, χ ∈ Set.Icc 0 1 →
    let σ := joinDefect c w
    let f := fun a τ => joinDefect c (joinCurve c w a χ τ)
    0 ≤ σ ∧ σ ≤ 2 ∧
    joinSecond f = -2 * χ ^ 2 * σ ^ 2 ∧
    (∑ a : Fin 3, (deriv (f a) 0) ^ 2) = χ ^ 2 * σ ^ 2 * (4 - 2 * σ) ∧
    ∀ η : ℝ, 0 < η →
      joinSecond (fun a τ => Real.sqrt (f a τ + η)) ≤
        -χ ^ 2 * Real.sqrt (σ + η) + 2 * χ ^ 2 * Real.sqrt η

/-- Lemma B, Taylor estimates for the functions used in L2 and L3.
The bond constant and speed are independent of η; the defect error may depend on η.
All normalizations in the angle inequality are nonzero by JoinVariation. -/
def JoinStepTaylor.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ c w z : Sph 3, ∀ X Y : ℝ, X ∈ Set.Icc 0 1 → Y ∈ Set.Icc 0 1 →
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        let f := fun a τ => joinBond (joinCurve c w a X τ) (joinCurve c z a Y τ)
        |joinMean f ε - joinBond w z - ε ^ 2 / 6 * joinSecond f| ≤ C * ε ^ 3) ∧
    (∀ c w : Sph 3, ∀ a : Fin 3, ∀ X ∈ Set.Icc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        InnerProductGeometry.angle (joinCurve c w a X s) (joinCurve c w a X t) ≤
          C * |s - t|) ∧
    ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 < Cη ∧
      ∀ c w : Sph 3, ∀ X ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        let f := fun a τ => Real.sqrt (joinDefect c (joinCurve c w a X τ) + η)
        |joinMean f ε - Real.sqrt (joinDefect c w + η) -
          ε ^ 2 / 6 * joinSecond f| ≤ Cη * ε ^ 3

end SigmaModel
