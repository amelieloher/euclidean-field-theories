module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Proofs.Point.Axial.HarmonicIntegral
public import SigmaModel.Proofs.Point.Axial.RowCorrelation
public import SigmaModel.Proofs.Point.Axial.SpectralMonotonicity
public import SigmaModel.Proofs.Model.Literal.PartitionPositive

/-! # PointAxialMonotone (L7834, L7838–L7841)

Every real tensor component has a self-adjoint row insertion. Pairing the
spectral weights shows monotonicity for positive integer separations;
the coincident-point value is one.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open Bg ExcessHilbertSchmidt MassOneRows PointAxial

namespace PointAxial

variable {n t w : ℕ} [NeZero t] [NeZero w] {β : ℝ}

private theorem component_trace (hn : 3 ≤ n) (hβ : 0 < β) (ht : 3 ≤ t) (hw : 3 ≤ w)
    [IsProbabilityMeasure (RowMeasure n w)] (D : CountSpectrum n β w)
    (l : ℕ) (i : Fin l → Fin n) (s : ℕ) (hs : 1 ≤ s) (hst : s < t)
    {M : OperatorL2 (RowMeasure n w) →L[ℂ] OperatorL2 (RowMeasure n w)}
    (hM : ∀ g, M g =ᵐ[RowMeasure n w] fun x =>
      (harmonic l (x 0 : Amb n) i : ℂ) * g x) :
    partitionFn β t w n * (∫ q, harmonic l (q (0 : Site t w) : Amb n) i *
      harmonic l (q ((s : ZMod t), 0) : Amb n) i ∂torusLaw β t w n) =
      (traceInBasis D.basis (D.operator ^ (t - s) * M * D.operator ^ s * M)).re := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
  rw [Nat.add_sub_cancel_left]
  let f (q : Row n w) : ℝ := harmonic l (q 0 : Amb n) i
  have hf : Continuous f := (PiLp.continuous_apply 2 _ i).comp
    ((harmonic_sphere (l := l) (by omega : 2 ≤ n)).1.comp (continuous_apply 0))
  have h := row_insertion hn hβ hw D s b ht hs (by omega) hf hM
  simpa only [f, countStripRestrict, Fin.val_zero, Nat.cast_zero, Fin.val_last,
    show ((0 : ZMod (s + b)), (0 : ZMod w)) = 0 from rfl] using h

private theorem component_mono (hn : 3 ≤ n) (hβ : 0 < β) (ht : 3 ≤ t) (hw : 3 ≤ w)
    [IsProbabilityMeasure (RowMeasure n w)] (D : CountSpectrum n β w)
    (l : ℕ) (i : Fin l → Fin n) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : 2 * v ≤ t) :
    (∫ q, harmonic l (q (0 : Site t w) : Amb n) i *
      harmonic l (q ((v : ZMod t), 0) : Amb n) i ∂torusLaw β t w n) ≤
    ∫ q, harmonic l (q (0 : Site t w) : Amb n) i *
      harmonic l (q ((u : ZMod t), 0) : Amb n) i ∂torusLaw β t w n := by
  let f (q : Row n w) : ℝ := harmonic l (q 0 : Amb n) i
  have hf : Continuous f := (PiLp.continuous_apply 2 _ i).comp
    ((harmonic_sphere (l := l) (by omega : 2 ≤ n)).1.comp (continuous_apply 0))
  have hb (q : Row n w) : ‖f q‖ ≤ 1 :=
    (PiLp.norm_apply_le _ i).trans (norm_harmonic_le l (q 0 : Amb n))
  obtain ⟨M, hself, hM⟩ := exists_real_multiplier (RowMeasure n w) hf.measurable hb
  have htu := component_trace hn hβ ht hw D l i u hu (by omega) hM
  have htv := component_trace hn hβ ht hw D l i v (by omega) (by omega) hM
  have hmono := trace_twoInsertion_mono D.operator M D.basis D.eigenvalue
    D.isEigenbasis D.summable_sq hself (by omega) huv hv
  rw [← htu, ← htv] at hmono
  have hZ := (PartitionPositive.proof n (by omega) β t w).2
  exact le_of_mul_le_mul_left hmono hZ

end PointAxial

theorem PointAxialMonotone.proof : PointAxialMonotone.Stmt := by
  intro n hn l hl β hβ t w _ _ ht hw u v huv hv
  dsimp only
  have : IsProbabilityMeasure (torusLaw β t w n) :=
    isProbabilityMeasure_torusLaw (by omega) β t w
  by_cases hu : u = 0
  · subst u
    rw [Nat.cast_zero, show ((0 : ZMod t), (0 : ZMod w)) = 0 from rfl,
      corrHarmonic_zero_self (n := n) (by omega)]
    exact corrHarmonic_zero_le_one _ _ _ _
  have : IsProbabilityMeasure (RowMeasure n w) := isProbabilityMeasure_rows (by omega) w
  obtain ⟨⟨K, hK, _⟩, hrow⟩ := RowTrace.proof n hn β hβ w hw
  obtain ⟨ι, e, ev, he⟩ := (hrow K hK).2.2.1
  obtain ⟨D, _⟩ := exists_spectrum hn hβ hw hK e ev he
  unfold corrHarmonic
  apply Finset.sum_le_sum
  intro i _
  simp only [harmonic_inner_zero]
  exact component_mono hn hβ ht hw D l i (by omega) huv hv

end SigmaModel
