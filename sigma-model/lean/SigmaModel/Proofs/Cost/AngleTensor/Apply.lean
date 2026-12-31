module

public import SigmaModel.Proofs.Cost.AngleTensor.Core
public import SigmaModel.Proofs.Cost.AngleTensor.Rectangles

/-!
# Angle tensor on a regular rectangular prefix

The assembly of the prediction data and the short terminal chord in L5020–L5032.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostAngleTensor

noncomputable section

/-- Reindex the upper endpoint of a parent chord. -/
theorem chord_reindex {n J i r j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {μ : Measure (X.LocHistory J n)} {p R : ℝ≥0∞} (hij : i + r = j) (hj : j ≤ J)
    (x : X.Grp i) (y : X.Grp j) (hy : HEq (X.liftAncestor g i r x) y)
    (h : eLpNorm (fun q => (q ⟨i, by omega⟩ x : Amb n) -
      q ⟨i + r, by omega⟩ (X.liftAncestor g i r x)) p μ ≤ R) :
    eLpNorm (fun q => (q ⟨i, by omega⟩ x : Amb n) - q ⟨j, by omega⟩ y) p μ ≤ R := by
  subst j
  have hy' := eq_of_heq hy
  simpa only [hy'] using h

/-- The ancestor of a projected intermediate ancestor is the final ancestor. -/
theorem terminal_ancestor {L l h m : ℕ} {X : TorusChain} {φ : ℝ → ℝ}
    (g : ℕ → StepGrid) (hg : g = fun _ => ordinaryGrid φ L)
    (hL : 0 < L) (hX : X.IsCompatible g (l + h)) (hm : m ≤ h) (x : Lattice)
    (y : X.Grp (l + h)) (hy : (X.per (l + h)).proj (ancestor g l x h) = y) :
    HEq (X.liftAncestor g (l + m) (h - m)
      ((X.per (l + m)).proj (ancestor g l x m))) y := by
  subst g
  rw [LiftBandFine.ancestor_project hL hX (l + m) (h - m) (by omega),
    ← LiftBandFine.ancestor_add, Nat.add_sub_of_le hm]
  have key (a b : ℕ) (hab : a = b) (z : Lattice) :
      HEq ((X.per a).proj z) ((X.per b).proj z) := by subst b; rfl
  exact (key _ _ (by omega) _).trans (heq_of_eq hy)

variable {n L l h : ℕ} {X : TorusChain} {φ : ℝ → ℝ}
  {β : ℝ} {b B : ℕ → ℝ} {p : ℝ≥0}
  {C : ℕ → Lattice → Lattice → ℝ} {K : ℝ} {d : ℕ}

/-- Assembling the fixed-grid tensor estimate with a grid supplied by the setup. -/
theorem apply_tensor (g : ℕ → StepGrid) (hg : g = fun _ => ordinaryGrid φ L)
    (D : SpinPredictionData n 2 g b l) (hn : 3 ≤ n) (hL : 3 ≤ L) (hp : 2 ≤ p)
    (hK : 1 ≤ K) (hX : X.IsCompatible g (l + h))
    (hreg : ∃ Ag : ℕ → ℝ, ∀ i < l + h, (g i).IsRegular Ag ∧ 0 < b i)
    (hB : ∀ i ≤ l + h, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hb : 1 ≤ B (l + h) ∧ ∀ i ≤ l + h, B (l + h) / 2 ≤ b i)
    (hh : (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ))
    (hgamma : stiffGamma n L ≤ K) (hlogL : 1 + (Real.log L)⁻¹ ≤ K)
    (ht : SpinPredictionTests C B (l + h) K d D)
    (hmom : SpinPredictionMoments C B (l + h) β p 5 K X D)
    (hmom2 : SpinPredictionMoments C B (l + h) β (2 * p) 5 K X D)
    (hgroup : ∀ (m : ℕ) (hm : m < h), ∀ c : Lattice →₀ ℝ,
      SpinLpLe (X.locHistoryLaw g b β (l + h)) p
        (fun q => c.sum fun x a =>
          a • D.defect X m x (q ⟨l + m, by omega⟩) (q ⟨l + m + 1, by omega⟩))
        (K * (spinNoise (b (l + m)) *
          Real.sqrt (∑ y, spinAncestorMass (X.per (l + m)) g l m c y ^ 2) +
          (b (l + m)) ^ (-5 : ℝ) * c.sum (fun _ t => |t|))))
    (hchord : ∀ (m : ℕ) (hm : m ≤ h), ∀ x : Lattice, ∀ y : X.Grp (l + h),
      (X.per (l + h)).proj (ancestor g l x h) = y →
      SpinLpLe (X.locHistoryLaw (n := n) g b β (l + h)) (2 * p) (fun q =>
        (q ⟨l + m, by omega⟩ ((X.per (l + m)).proj (ancestor g l x m)) : Amb n) -
        q ⟨l + h, by omega⟩ y) (K * Real.sqrt (((h - m : ℕ) : ℝ) / B (l + h))))
    (c : ℝ) (hc : 0 < c)
    (hmat : ∀ v : Sph n, tensorMatrix (harmonic 2 (v : Amb n)) =
      c • (Matrix.vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1))
    (hproj : ∀ (e z v : Sph n) (a : ℝ), 0 ≤ a → a ≤ 1 →
      let G := a • harmonic 2 (v : Amb n)
      ‖tangentMatrix e * tensorMatrix G * tangentMatrix e + (c / n) • tangentMatrix e‖ ≤
        K * (‖G - harmonic 2 (e : Amb n)‖ ^ 2 + |inner ℝ G (harmonic 2 (z : Amb n)) - 1|))
    (hLip : ∀ e v : Sph n,
      ‖harmonic 2 (e : Amb n) - harmonic 2 (v : Amb n)‖ ≤ K * ‖(e : Amb n) - v‖) :
    let W := 10 * K + K ^ 2 * (K + 1)
    let A := ‖tensorMatrixCLM n‖ * (8 * K) + K * (W ^ 2 + 10 * K)
    let Q := c⁻¹ * (‖tensorMatrixCLM n‖ * (132 * K ^ 2) + 2 * K * A +
      c * (K + 6 * K ^ 2))
    let α := B (l + h) / B l
    ∀ y : X.Grp (l + h),
      eLpNorm (tensorTest (n := n) (l := l) (h := h) X g le_rfl
        ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) y) p
        (X.locHistoryLaw g b β (l + h)) ≤
        ENNReal.ofReal (Q * (1 + Real.log (B (l + h))) ^ 2 / B (l + h)) := by
  subst g
  let I : TensorInputs (h := h) (L := L) (φ := φ) (X := X) (β := β) (B := B)
      (C := C) (K := K) (d := d) (p := p) D :=
    ⟨hn, hL, hp, hK, hX, hreg, hB, hb, hh, hgamma, hlogL, ht, hmom, hmom2, hgroup, hchord⟩
  intro W A Q α y
  exact (tensor_at_prefix I c hc hmat hproj hLip y).2

end

end SigmaModel.CostAngleTensor

