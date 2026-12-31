module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.HistoryCongr
public import SigmaModel.Statements.FieldLimit.Observed

/-! Transfer the observed averages and scores to the given comparison period, L7981–L8049. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

theorem score_transfer {n k : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (T T' : ℕ → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (T' i)]
    (h : ∀ i ≤ k, T i = T' i) (K : Lattice → ℝ) (S C p : ℝ) (z : Lattice)
    (hscore : let X := rectChain T T
      eLpNorm (fun q => X.fieldScore g b β k ((X.per k).proj z) q -
        S • ∑' v, K v • (q ((X.per k).proj (z+v)) : Amb n))
        (ENNReal.ofReal p) (X.locMarginal g b β k) ≤ ENNReal.ofReal C) :
    let X := rectChain T' T'
    eLpNorm (fun q => X.fieldScore g b β k ((X.per k).proj z) q -
      S • ∑' v, K v • (q ((X.per k).proj (z+v)) : Amb n))
      (ENNReal.ofReal p) (X.locMarginal g b β k) ≤ ENNReal.ofReal C := by
  let P (a c : ℕ) [NeZero a] [NeZero c] (Z : ℝ) (f : Config (Site a c) n → ℝ) : Prop :=
    let x := (Periods.square a c).proj z
    let U := fun q => -Real.log (f q / Z)
    eLpNorm (fun q : Config (Site a c) n =>
      (WithLp.toLp 2 fun j => ((n : ℝ)-1) * (q x : Amb n) j +
        locWordDeriv [(x, Bg.spinGenerator (q x) (EuclideanSpace.single j 1))] U q) -
      S • ∑' v, K v • (q ((Periods.square a c).proj (z+v)) : Amb n))
      (ENNReal.ofReal p) ((productUnif (Site a c) n).withDensity
        (fun q => ENNReal.ofReal (f q / Z))) ≤ ENNReal.ofReal C
  exact rectChain_level_congr g b β k T T T' T'
    (fun i hi => ⟨h i hi, h i hi⟩) P hscore

theorem observed_transfer {n L k : ℕ} [NeZero L] (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (T T' : ℕ → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (T' i)]
    (h : ∀ i ≤ k, T i = T' i) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (p C : ℝ)
    (K : Lattice → ℝ) (o : Lattice) (w : Lattice →₀ ℝ)
    (hobs : let X := rectChain T T
      let V := X.fieldObserved (Fin.last k) o
      let y := fun q : X.LocHistory k n => ∑ z ∈ w.support,
        w z • mobDirection (L := L) ρ c S k
          (ambient (mobCellSpins (s := L^k) (fieldCorner (T 0) (T 0) (L^k) (o+z)) (q 0)))
      eLpNorm (fun q => Real.sqrt (S k) • (y q -
        ∑ z ∈ w.support, w z • ∑' v, K v • V q (z+v)))
        (ENNReal.ofReal p) (X.locHistoryLaw g b β k) ≤ ENNReal.ofReal C) :
    let X := rectChain T' T'
    let V := X.fieldObserved (Fin.last k) o
    let y := fun q : X.LocHistory k n => ∑ z ∈ w.support,
      w z • mobDirection (L := L) ρ c S k
        (ambient (mobCellSpins (s := L^k) (fieldCorner (T' 0) (T' 0) (L^k) (o+z)) (q 0)))
    eLpNorm (fun q => Real.sqrt (S k) • (y q -
      ∑ z ∈ w.support, w z • ∑' v, K v • V q (z+v)))
      (ENNReal.ofReal p) (X.locHistoryLaw g b β k) ≤ ENNReal.ofReal C := by
  let P (τ : Fin (k+1) → ℕ) [∀ i, NeZero (τ i)]
      (ν : Measure (∀ i, Config (Site (τ i) (τ i)) n)) : Prop :=
    let V := fun (q : ∀ i, Config (Site (τ i) (τ i)) n) z =>
      (q (Fin.last k) ((Periods.square (τ (Fin.last k)) (τ (Fin.last k))).proj (o+z)) : Amb n)
    let y := fun (q : ∀ i, Config (Site (τ i) (τ i)) n) => ∑ z ∈ w.support,
      w z • mobDirection (L := L) ρ c S k (ambient (mobCellSpins (s := L^k)
        (fieldCorner (τ 0) (τ 0) (L^k) (o+z)) (q 0)))
    eLpNorm (fun q => Real.sqrt (S k) • (y q -
      ∑ z ∈ w.support, w z • ∑' v, K v • V q (z+v))) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal C
  exact rectChain_history_congr g b β k T T' h P hobs

end SigmaModel.FieldDyadicDrift
