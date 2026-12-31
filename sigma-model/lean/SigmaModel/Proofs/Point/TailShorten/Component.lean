module

public import SigmaModel.Proofs.Point.TailShorten.Spectral
public import SigmaModel.Proofs.Point.TailShorten.Rows
public import SigmaModel.Proofs.Point.TailShorten.Ground
public import SigmaModel.Proofs.Model.Literal.PartitionPositive

/-! Componentwise shortening of the row transfer trace, PointTailShorten (L7815–L7833). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointTailShorten

open Bg ExcessHilbertSchmidt MassOneRows PointAxial

variable {n w t : ℕ} {β : ℝ}

private theorem component_trace (hn : 3 ≤ n) (hβ : 0 < β) [NeZero t] [NeZero w]
    (ht : 3 ≤ t) (hw : 3 ≤ w) [IsProbabilityMeasure (RowMeasure n w)]
    (D : CountSpectrum n β w) (l : ℕ) (i : Fin l → Fin n) (j j' : Fin w)
    (s : ℕ) (hs : 1 ≤ s) (hst : s < t)
    {M N : OperatorL2 (RowMeasure n w) →L[ℂ] OperatorL2 (RowMeasure n w)}
    (hM : ∀ g, M g =ᵐ[RowMeasure n w] fun q => (harmonic l (q j : Amb n) i : ℂ) * g q)
    (hN : ∀ g, N g =ᵐ[RowMeasure n w] fun q => (harmonic l (q j' : Amb n) i : ℂ) * g q) :
    partitionFn β t w n * (∫ q, harmonic l (q (0, (j.val : ZMod w)) : Amb n) i *
      harmonic l (q ((s : ZMod t), (j'.val : ZMod w)) : Amb n) i ∂torusLaw β t w n) =
      (traceInBasis D.basis (D.operator ^ (t - s) * M * D.operator ^ s * N)).re := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
  rw [Nat.add_sub_cancel_left]
  have hc : Continuous (fun q : Sph n => harmonic l (q : Amb n) i) :=
    (PiLp.continuous_apply 2 _ i).comp (harmonic_sphere (by omega : 2 ≤ n)).1
  have h := row_insertion_mixed hn hβ hw D s b ht hs (by omega)
    (hc.comp (continuous_apply j)) (hc.comp (continuous_apply j')) hM hN
  simpa only [Function.comp_apply, countStripRestrict, Fin.val_zero, Nat.cast_zero,
    Fin.val_last] using h

private theorem diagonal_trace_nonneg (D : CountSpectrum n β w)
    (M : OperatorL2 (RowMeasure n w) →L[ℂ] OperatorL2 (RowMeasure n w))
    (hM : M.adjoint = M) (a b : ℕ) (hab : 2 ≤ a + b) :
    0 ≤ (traceInBasis D.basis (D.operator ^ a * M * D.operator ^ b * M)).re := by
  rw [(insertion_expansion D.operator M M D.basis D.eigenvalue
    D.isEigenbasis D.summable_sq hM a b hab).2]
  apply tsum_nonneg
  intro ij
  have h (z : ℂ) : 0 ≤ (star z * z).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact mul_nonneg (mul_nonneg (pow_nonneg (D.isEigenbasis ij.1).1.1 _)
    (pow_nonneg (D.isEigenbasis ij.2).1.1 _)) (h _)

/-- A bound for the removed powers and a partition-trace ratio imply the
pointwise shortening inequality at positive axial separation. -/
theorem component_shorten {R t : ℕ} [NeZero R] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (hβ : 0 < β) (hR : 3 ≤ R) (ht : 3 ≤ t) (hw : 3 ≤ w)
    (D : CountSpectrum n β w) (l : ℕ) (hl : 1 ≤ l) (i : Fin l → Fin n)
    (k m : ℕ) (hk : 1 ≤ k) (hm : m < k) (hhalf : 2 * k ≤ R) (ht' : t = R - 2 * m)
    (j : Fin w) (B C : ℝ) (hB : 0 ≤ B)
    (hcap : ∀ p q, p ≠ D.top ∨ q ≠ D.top →
      D.eigenvalue p ^ m * D.eigenvalue q ^ m ≤ ‖D.operator‖ ^ (2 * m) * B)
    (hratio : ‖D.operator‖ ^ (2 * m) * partitionFn β t w n ≤ C * partitionFn β R w n) :
    (∫ q, harmonic l (q (0 : Site R w) : Amb n) i *
      harmonic l (q ((k : ZMod R), (j.val : ZMod w)) : Amb n) i ∂torusLaw β R w n) ≤
      C * B * (∫ q, harmonic l (q (0 : Site t w) : Amb n) i *
        harmonic l (q ((↑(k - m) : ZMod t), 0) : Amb n) i ∂torusLaw β t w n) := by
  let := isProbabilityMeasure_rows (by omega : 0 < n) w
  let f (q : Sph n) : ℝ := harmonic l (q : Amb n) i
  have hf : Continuous f :=
    (PiLp.continuous_apply 2 _ i).comp (harmonic_sphere (by omega : 2 ≤ n)).1
  have hb (q : Sph n) : ‖f q‖ ≤ 1 :=
    (PiLp.norm_apply_le _ i).trans (norm_harmonic_le l (q : Amb n))
  obtain ⟨M, hMs, hM⟩ := exists_real_multiplier (RowMeasure n w)
    (hf.comp (continuous_apply 0)).measurable (fun q : Row n w => hb (q 0))
  obtain ⟨N, hNs, hN⟩ := exists_real_multiplier (RowMeasure n w)
    (hf.comp (continuous_apply j)).measurable (fun q : Row n w => hb (q j))
  have hz := harmonic_top_zero hn hβ hw D l hl i 0 M hM
  have htr := insertion_shorten D.operator M N D.basis D.eigenvalue
    D.isEigenbasis D.summable_sq hMs hNs D.top hz (R-k) k m
    (by omega) (by omega) (by omega) (‖D.operator‖ ^ (2*m) * B)
    (mul_nonneg (pow_nonneg D.norm_pos.le _) hB) hcap
  have hta : R - k - m = t - (k - m) := by omega
  rw [hta] at htr
  let v := k - m
  have hv : 1 ≤ v := by dsimp [v]; omega
  have hvt : v < t := by dsimp [v]; omega
  have hRtr := component_trace hn hβ hR hw D l i 0 j k hk (by omega) hM hN
  have hMtr := component_trace hn hβ ht hw D l i 0 0 v hv hvt hM hM
  have hNtr := component_trace hn hβ ht hw D l i j j v hv hvt hN hN
  have htranslate := pair_translate (by omega : 0 < n) β f hf
    (0 : Site t w) ((v : ZMod t), 0) (0, (j.val : ZMod w))
  simp only [Prod.mk_add_mk, add_zero, zero_add, f] at htranslate
  have htranslate' : (∫ q, harmonic l (q (0, (j.val : ZMod w)) : Amb n) i *
      harmonic l (q ((v : ZMod t), (j.val : ZMod w)) : Amb n) i ∂torusLaw β t w n) =
      ∫ q, harmonic l (q (0 : Site t w) : Amb n) i *
        harmonic l (q ((v : ZMod t), 0) : Amb n) i ∂torusLaw β t w n := htranslate
  simp only [Fin.val_zero, Nat.cast_zero] at hRtr hMtr
  rw [← hRtr, ← hMtr, ← hNtr, htranslate'] at htr
  let E := ∫ q, harmonic l (q (0 : Site t w) : Amb n) i *
      harmonic l (q ((v : ZMod t), 0) : Amb n) i ∂torusLaw β t w n
  have hZt := (PartitionPositive.proof n (by omega) β t w).2
  have hZR := (PartitionPositive.proof n (by omega) β R w).2
  have hnon := diagonal_trace_nonneg D M hMs (t-v) v (by omega)
  rw [← hMtr] at hnon
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right hnon hZt
  apply le_of_mul_le_mul_left _ hZR
  change _ ≤ partitionFn β R w n * (C * B * E)
  calc
    _ ≤ ‖D.operator‖ ^ (2*m) * B *
        (partitionFn β t w n * E + partitionFn β t w n * E) / 2 := htr
    _ = (‖D.operator‖ ^ (2*m) * partitionFn β t w n) * (B * E) := by ring
    _ ≤ (C * partitionFn β R w n) * (B * E) :=
      mul_le_mul_of_nonneg_right hratio (mul_nonneg hB hE)
    _ = _ := by ring

end SigmaModel.PointTailShorten
