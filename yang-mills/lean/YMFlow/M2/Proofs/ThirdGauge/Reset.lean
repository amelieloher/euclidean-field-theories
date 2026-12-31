module

public import YMFlow.M2.Proofs.ThirdGauge.ResetAux
public import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.thirdgauge: (e.reset) for large `β_m` (10:296-306)

Off the three bad events (`Z̃` large on `Y_{m'}(f)`; Growth at `k = 0`; l.localisation `Tail` for
`X̃ = ΠJB + Z̃`) the good-event bound holds; on them l.localisation `Bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- **(e.reset)** for `log β_{m'} ≥ 2`, given the decomposition and the bounds of the events. -/
theorem reset_large {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {β' D D' Ccov : ℝ} (R : WeaklyLocal N β') (f : Link ℤ) (X0 : Ω₀ → Field ℤ (Lie N))
    (hL2 : 2 ≤ Real.log β') (hCcov : Ccov ≤ Real.log β') (hD : 3 ≤ D) (hDD : D + 2 ≤ D')
    (A : Field ℤ (Lie N)) (Zt : Ω₀ → Field ℤ (Lie N))
    {Γt : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (hA : ∀ g, ‖A g‖ ≤ Real.log β' ^ D / 2) (hZt : IsCentredGaussianField P Zt Γt)
    (hΓ : ∀ g a, Γt (g, a) (g, a) ≤ Ccov)
    (hae : ∀ᵐ ω ∂P, ∃ φ : Pt ℤ → Lie N, X0 ω = A + Zt ω + grad φ)
    {Bnd a2 a3 p1 p2 p3 : ℝ≥0∞} (hBnd : ∀ ω, wlRowNorm R 2 (X0 ω) f 0 ≤ Bnd)
    (hE1 : P {ω | ∃ g ∈ Lib.Graphs.nearFin ⌊Real.log β' ^ 4⌋₊ f, Real.log β' ^ 2 < ‖Zt ω g‖} ≤ p1)
    (hE2 : P {ω | ENNReal.ofReal (Real.log β' ^ D') < weightedSup (X0 ω) f D'} ≤ p2)
    (hE3 : weightedSup A f D ≤ ENNReal.ofReal (Real.log β' ^ D) →
      IsCentredGaussianField P Zt Γt → (∀ g a, Γt (g, a) (g, a) ≤ Real.log β' ^ (2 * D)) →
      P {ω | ENNReal.ofReal (Real.log β' ^ (D + 2)) < weightedSup (A + Zt ω) f (D + 2)} ≤ p3)
    (hLc : ∀ Y Y' : Field ℤ (Lie N), (∀ g ∈ nearLinks β' f, Y g = Y' g) →
      coefRowNorm (l' := 2) (fun es Xs => R.deriv Y es Xs - R.deriv Y' es Xs) f 1 ≤ a2)
    (hGg : ∀ ψ : Pt ℤ → Lie N,
      (∀ y, ‖ψ y‖ ≤ Real.log β' ^ (D' + 3) * (1 + (pdist f.1 y : ℝ)) ^ (D' + 3)) →
      ∀ Y : Field ℤ (Lie N), weightedSup Y f (D' + 3) ≤ ENNReal.ofReal (Real.log β' ^ (D' + 3)) →
        coefRowNorm (l' := 2) (fun es Xs => R.deriv (Y + grad ψ) es Xs - R.deriv Y es Xs) f
          (D' + 3) ≤ a3) :
    ∫⁻ ω, wlRowNorm R 2 (X0 ω) f 0 ∂P ≤ starNorm R D + (a2 + a3) + Bnd * (p1 + p2 + p3) := by
  have hL1 : 1 ≤ Real.log β' := by linarith
  have hLD : Real.log β' ^ D / 2 ≤ Real.log β' ^ D := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log β') D; linarith
  have h3 := hE3 (Lib.Resolvent.weightedSup_le_of_bdd (fun g => (hA g).trans hLD) f (by linarith)) hZt
    fun g a => (hΓ g a).trans (hCcov.trans (by
      have := rpow_mono_exp hL1 (by linarith : (1 : ℝ) ≤ 2 * D); rwa [Real.rpow_one] at this))
  refine (lint_split (S := starNorm R D + (a2 + a3))
    (({ω | ∃ g ∈ Lib.Graphs.nearFin ⌊Real.log β' ^ 4⌋₊ f, Real.log β' ^ 2 < ‖Zt ω g‖} ∪
    {ω | ENNReal.ofReal (Real.log β' ^ D') < weightedSup (X0 ω) f D'}) ∪
    {ω | ENNReal.ofReal (Real.log β' ^ (D + 2)) < weightedSup (A + Zt ω) f (D + 2)}) hBnd ?_).trans ?_
  · filter_upwards [hae] with ω hω hbad
    obtain ⟨φ, hφ⟩ := hω
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and, not_lt] at hbad
    obtain ⟨⟨h1, h2⟩, h3⟩ := hbad
    rw [← add_assoc]
    exact good_case R f hL2 hD hDD (X0 ω) A (Zt ω) φ hφ hA (fun g hg => h1 g (Lib.Graphs.mem_nearFin hg)) h2 h3
      hLc hGg
  · gcongr
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hE1 hE2)) h3)

end YMFlow.M2.Proofs.ThirdGauge
