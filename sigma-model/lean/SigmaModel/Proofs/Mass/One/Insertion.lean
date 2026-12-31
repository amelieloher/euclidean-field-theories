module

public import SigmaModel.Proofs.Mass.One.OperatorInsertion
public import SigmaModel.Proofs.Mass.One.StripMoments

/-! # MassOneInsertion, L6225–L6232
Trace and Hilbert–Schmidt identities for the retained strip. The endpoint
pullbacks include the one-row case, where the two endpoints coincide. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open Bg ExcessHilbertSchmidt MassOneRows MassOneOperator

private theorem insertion_norm_trace {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {K : E →L[ℂ] E}
    (e : HilbertBasis ι ℂ E) {ev : ι → ℝ} (he : TraceClass.IsEigenbasis K e ev)
    {P : ℝ → E →L[ℂ] E} (hp : TraceClass.IsPowers e ev P)
    (hs : Summable (fun i => ev i ^ 2)) (B : E →L[ℂ] E) (m : ℕ) (hm : 1 ≤ m) :
    (hsNormSq e (P (1 / 2) * B * P ((m : ℝ) / 2)) : ℂ) =
      traceInBasis e (K ^ m * B.adjoint * K * B) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := (TraceInsertionPairing.proof E K ι e ev P he hp hs (m : ℝ) 1 B B
    (by positivity) (by norm_num) (by linarith)).2.2.2.1
  change traceInBasis e (P m * B.adjoint * P 1 * B) =
    hsPair e (P (1 / 2) * B * P ((m : ℝ) / 2)) (P (1 / 2) * B * P ((m : ℝ) / 2)) at h
  have hpow := (TracePowerLaws.proof E K ι e ev P he hp).1
  have hp1 : P 1 = K := by simpa only [Nat.cast_one, pow_one] using hpow 1
  rw [hpow m, hp1] at h
  let Q := P (1 / 2) * B * P ((m : ℝ) / 2)
  have hnorm : hsPair e Q Q = (hsNormSq e Q : ℂ) := by
    rw [hsPair, hsNormSq, Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  exact hnorm.symm.trans h.symm

theorem MassOneInsertion.proof : MassOneInsertion.Stmt := by
  intro n hn β hβ t t' u w k _ _ _ _ ht ht' hu hw hk hkt hkt' hsum a V hV h₀ hbound
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = r + (j + 1) := ⟨t - r - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t' = (r + 1 + r) + m := ⟨t' - (r + 1 + r), by omega⟩
  intro μ E K hK ι e ev P he hp
  let : IsProbabilityMeasure (RowMeasure n w) := isProbabilityMeasure_rows (by omega) w
  let ν := Measure.pi fun _ : Fin (r + 1) => RowMeasure n w
  let l (q : Fin (r + 1) → Row n w) := q 0
  let s (q : Fin (r + 1) → Row n w) := q (Fin.last r)
  let W := weight β V
  have hl : MeasurePreserving l ν (RowMeasure n w) := measurePreserving_eval _ _
  have hr : MeasurePreserving s ν (RowMeasure n w) := measurePreserving_eval _ _
  have hW : Measurable W := MassOneRows.measurable_weight hV
  have hWb : ∃ C : ℝ, ∀ y, ‖W y‖ ≤ C := bounded_weight hβ.le h₀ hbound
  obtain ⟨S⟩ := exists_reads hl hr hW hWb
  obtain ⟨D, _⟩ := exists_spectrum hn hβ hw hK e ev he
  have hTrace := (RowTrace.proof n hn β hβ w hw).2 K hK
  have hself : IsSelfAdjoint K := hTrace.1.isSelfAdjoint
  have hs := (hTrace.2.2.2 ι e ev he).1
  have hj : 1 ≤ j := by omega
  have hm : 1 ≤ m := by omega
  have hpow := (TracePowerLaws.proof E K ι e ev P he hp).1
  refine ⟨S.insertion, ?_, ?_⟩
  · have hb : ((r + (j + 1) : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) + 1 =
        ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hb, hpow (j + 1)]
    rw [trace_single S hK hself e he j hj hl hr hW hWb]
    exact congrArg Complex.ofReal
      (single_moment hn hβ hw D (j + 1) ht (by omega) a hV).symm
  · have hm' : ((r + 1 + r + m : ℕ) : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + 1 =
        (m : ℝ) := by push_cast; ring
    rw [hm']
    apply Complex.ofReal_injective
    rw [insertion_norm_trace e he hp hs S.insertion m hm,
      trace_double S hK hself e hl hr hW hWb m hm]
    exact congrArg Complex.ofReal (reflected_moment hn hβ hw D m ht' hm a hV).symm

end SigmaModel
