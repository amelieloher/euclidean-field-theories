module

public import Mathlib.Data.Finset.Max
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# b.wick

`x.s67.algebra` evaluates moments (L1904–1932). `e.step.pair` and
`l.step.restore/kernels` keep joining pairings and use reflection (L1925–1934,
L2050–2066). `u.s67.moments` uses the variance bound (L2463–2470).
`u.s67.micro-moments` and `u.s67.circle` need moments and covariances through
degrees six and eight (L2526–2535, L2571–2576). `e.drift.colour` uses the
cross-only rule for Wick-ordered moments (L2537–2569).
`l.spin.contraction/ii` and `u.s89.cov-expansion` centre factors at the conditional
mean and use connected pairings (L3483–3500, L3673–3698).
-/

@[expose] public section

open MeasureTheory Finset

namespace SigmaModel.Bg

noncomputable section

/-- Pairings use the occurrences of coordinates, so indices may repeat. -/
def IsPairing {ι : Type*} [DecidableEq ι] {s : Finset ι} (π : Finpartition s) : Prop :=
  ∀ b ∈ π.parts, b.card = 2

/-- Each two-element block contributes its one covariance entry. -/
def pairingWeight {ι κ : Type*} [DecidableEq ι] [LinearOrder ι]
    (S : Matrix κ κ ℝ) (a : ι → κ) {s : Finset ι} (π : Finpartition s) : ℝ :=
  ∏ b ∈ π.parts, if h : b.Nonempty then S (a (b.min' h)) (a (b.max' h)) else 1

/-- The Wick-ordered monomial is the signed sum of internal partial contractions. -/
def wickMonomial {ι κ : Type*} [DecidableEq ι] [LinearOrder ι]
    (S : Matrix κ κ ℝ) (a : ι → κ) (s : Finset ι) (x : κ → ℝ) : ℝ :=
  open Classical in
  ∑ t ∈ s.powerset,
    (-1 : ℝ) ^ (t.card / 2) *
      (∑ π ∈ (univ : Finset (Finpartition t)).filter IsPairing, pairingWeight S a π) *
      ∏ i ∈ s \ t, x (a i)

/-- Moments, reflection, and an absolute moment bound via the even moments. K is a
common variance bound, supplied by L2465 or the Gaussian covariance bounds.
Use the product index `site × Fin d` and the block covariance for independent copies.
Reference for the cumulant proof: the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/`,
`Gaussian.lean:gaussianCumulants` and `LeonovShiryaev.lean:leonovShiryaev`.
-/
def Wick.Stmt : Prop :=
  open Classical in
  ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ), S.PosSemidef →
    ∀ (m : ℕ) (a : Fin m → κ),
      let μ := gaussianCoords 0 S
      let f := fun x : κ → ℝ => ∏ i, x (a i)
      let P := fun (r : ℕ) =>
        (univ : Finset (Finpartition (univ : Finset (Fin r)))).filter IsPairing
      Integrable f μ ∧
      (∫ x, f x ∂μ) = (∑ π ∈ P m, pairingWeight S a π) ∧
      (Odd m → (∫ x, f x ∂μ) = 0) ∧
      ∀ K : ℝ, 0 ≤ K → (∀ i, S i i ≤ K) →
        (∫ x, |f x| ∂μ) ≤ Real.sqrt ((P (2 * m)).card : ℝ) * Real.sqrt (K ^ m)

/-- Two or three centred products keep exactly the pairings connecting their groups.
The formula handles repeated labels and internal contractions. L2050, L3489 and L3693
use the joining edge before estimating the absolute coefficient sum. -/
def WickConnected.Stmt : Prop :=
  open Classical in
  ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ), S.PosSemidef →
    ∀ (m k : ℕ) (a : Fin m → κ) (group : Fin m → Fin k), (k = 2 ∨ k = 3) →
      let μ := gaussianCoords 0 S
      let F := fun j (x : κ → ℝ) => ∏ i ∈ univ.filter (fun i => group i = j), x (a i)
      let H := fun x => ∏ j, (F j x - ∫ y, F j y ∂μ)
      (∀ j, Integrable (F j) μ) ∧ Integrable H μ ∧
      (∫ x, H x ∂μ) =
        ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin m)))).filter
          (fun π => IsPairing π ∧ ConnectsGroups group π), pairingWeight S a π

/-- Wick ordering forbids pairs within any factor. In particular, two factors of
different degrees are orthogonal, and four legs in each factor give the 24 labelled
crossings counted at L2548. -/
def WickOrdered.Stmt : Prop :=
  open Classical in
  ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ), S.PosSemidef →
    ∀ (m k : ℕ) (a : Fin m → κ) (group : Fin m → Fin k),
      let μ := gaussianCoords 0 S
      let F := fun j => wickMonomial S a (univ.filter (fun i => group i = j))
      let H := fun x => ∏ j, F j x
      (∀ j, Integrable (F j) μ) ∧ Integrable H μ ∧
      (∫ x, H x ∂μ) =
        ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin m)))).filter
          (fun π => IsPairing π ∧
            ∀ b ∈ π.parts, ∀ i ∈ b, ∀ j ∈ b, i ≠ j → group i ≠ group j),
          pairingWeight S a π

end

/-- One step of Wick's formula, for any covariance `S ≥ 0`, singular ones included (L2513, L2571). Repeated
use gives every moment of fixed degree as an explicit polynomial in the entries of `S`, without a count of
pairings (L2528-2534, L2545-2548, L2573). -/
def WickStep.Stmt : Prop :=
  ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (i : κ) (p : MvPolynomial κ ℝ),
    S.PosSemidef →
    let μ := gaussianCoords 0 S
    Integrable (fun x : κ → ℝ => p.eval x) μ ∧
    (∫ x, x i * p.eval x ∂μ) = ∑ j, S i j * ∫ x, (MvPolynomial.pderiv j p).eval x ∂μ

end SigmaModel.Bg
