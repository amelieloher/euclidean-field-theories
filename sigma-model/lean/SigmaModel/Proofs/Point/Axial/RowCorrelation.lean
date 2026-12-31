module

public import SigmaModel.Proofs.Point.Axial.PathIntegral
public import SigmaModel.Proofs.Mass.One.RowMarginal
public import SigmaModel.Proofs.Mass.One.Pullback
public import SigmaModel.Proofs.Bg.Oper.Powers.KernelTraces

/-! # Two-row insertion formula (L7815–L7818)

Use the retained strip density, integrate the intermediate rows and identify
the result with the trace of two multiplication operators and two powers.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointAxial

open Bg ExcessHilbertSchmidt MassOneRows

variable {n w : ℕ} {β : ℝ}

private theorem rowPower_step (j : ℕ) (p : Row n w × Row n w) :
    (∫ z, rowPower β (j + 1) (p.1, z) * rowPower β 1 (z, p.2) ∂RowMeasure n w) =
      rowPower β (j + 2) p := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, rowPower_real]
  simp only [Complex.ofReal_mul, rowPower_real]
  rfl

private theorem continuous_rowPower (D : CountSpectrum n β w)
    [IsProbabilityMeasure (RowMeasure n w)] (j : ℕ) :
    Continuous (rowPower β (j + 1) : Row n w × Row n w → ℝ) := by
  exact Complex.continuous_re.comp
    (TraceIteratedKernel.proof (Row n w) (RowMeasure n w) _ (continuous_rowKernel β)
      D.operator D.represents (j + 1) (by omega)).1

/-- A real bounded measurable multiplier on scalar L² has a self-adjoint operator. -/
theorem exists_real_multiplier {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∃ M : OperatorL2 μ →L[ℂ] OperatorL2 μ, M.adjoint = M ∧
      ∀ g : OperatorL2 μ, M g =ᵐ[μ] fun x => (f x : ℂ) * g x := by
  obtain ⟨M, hM⟩ := MassOneTrace.exists_weightedPullback (MeasurePreserving.id μ)
    (W := fun x => (f x : ℂ)) (Complex.continuous_ofReal.measurable.comp hf)
    (fun x => by simpa only [Complex.norm_real] using hC x)
  refine ⟨M, ?_, fun g => hM g⟩
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff M M).mpr
  intro g h
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM g, hM h] with x hg hh
  change M g x = _ at hg
  change M h x = _ at hh
  rw [hg, hh]
  simp [mul_assoc, mul_left_comm]

private theorem strip_endpoints (D : CountSpectrum n β w)
    [IsProbabilityMeasure (RowMeasure n w)] {f : Row n w → ℝ} (hf : Continuous f)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ q : Fin (a + 1) → Row n w,
      f (q 0) * f (q (Fin.last a)) * closedPath (rowPower β 1) (rowPower β b) q
      ∂Measure.pi (fun _ => RowMeasure n w)) =
      ∫ p : Row n w × Row n w, f p.1 * f p.2 * rowPower β a p *
        rowPower β b p.swap ∂(RowMeasure n w).prod (RowMeasure n w) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let F (p : Row n w × Row n w) := f p.1 * f p.2 * rowPower β (k + 1) p.swap
  have hF : Continuous F := by
    have := continuous_rowPower D k
    unfold F
    fun_prop
  have h := integral_path_endpoints (μ := RowMeasure n w)
    (fun j => rowPower β (j + 1)) (continuous_rowPower D)
    (fun j p => rowPower_step j p) F hF j
  calc
    _ = ∫ q : Fin (j + 2) → Row n w, F (q 0, q (Fin.last (j + 1))) *
        (∏ i : Fin (j + 1), rowPower β 1 (q i.castSucc, q i.succ))
        ∂Measure.pi (fun _ => RowMeasure n w) := by
      apply integral_congr_ae
      filter_upwards with q
      unfold closedPath F
      simp only [Prod.swap, Nat.succ_eq_add_one]
      ring
    _ = _ := h.trans (by
      apply integral_congr_ae
      filter_upwards with p
      unfold F
      ring)

private theorem trace_rotate_power (D : CountSpectrum n β w)
    (hself : IsSelfAdjoint D.operator) (M : OperatorL2 (RowMeasure n w) →L[ℂ]
      OperatorL2 (RowMeasure n w)) (a b : ℕ) :
    traceInBasis D.basis (M * D.operator ^ a * M * D.operator ^ b) =
      traceInBasis D.basis (D.operator ^ b * M * D.operator ^ a * M) := by
  unfold traceInBasis
  apply tsum_congr
  intro i
  let K := D.operator
  let e := D.basis i
  let L := M * K ^ a * M
  change ⟪e, (L * K ^ b) e⟫_ℂ = ⟪e, (K ^ b * L) e⟫_ℂ
  change ⟪e, L ((K ^ b) e)⟫_ℂ = ⟪e, (K ^ b) (L e)⟫_ℂ
  rw [← (K ^ b).adjoint_inner_left, (hself.pow b).adjoint_eq]
  have he := pow_apply_eigenvector D b i
  change (K ^ b) e = _ at he
  rw [he, map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

private theorem trace_endpoints (D : CountSpectrum n β w)
    [IsProbabilityMeasure (RowMeasure n w)] (hself : IsSelfAdjoint D.operator)
    {f : Row n w → ℝ} (hf : Continuous f) {M : OperatorL2 (RowMeasure n w) →L[ℂ]
      OperatorL2 (RowMeasure n w)}
    (hM : ∀ g, M g =ᵐ[RowMeasure n w] fun x => (f x : ℂ) * g x)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (traceInBasis D.basis (D.operator ^ b * M * D.operator ^ a * M)).re =
      ∫ p : Row n w × Row n w, f p.1 * f p.2 * rowPower β a p *
        rowPower β b p.swap ∂(RowMeasure n w).prod (RowMeasure n w) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let V (x : Row n w) : ℂ := (f x : ℂ)
  have hV : Measurable V := Complex.continuous_ofReal.measurable.comp hf.measurable
  have hVC (x : Row n w) : ‖V x‖ ≤ C := by
    simpa only [V, Complex.norm_real] using hC x (Set.mem_univ _)
  have ht := (HSInsertionKernel.proof (Row n w) (RowMeasure n w) _
    (continuous_rowKernel β) D.operator D.represents V V C hV hV hVC hVC M M
    hM hM D.Index D.basis a b ha hb).2.2
  rw [← trace_rotate_power D hself M a b, ht]
  have he (p : Row n w × Row n w) : V p.1 *
      kernelPow (RowMeasure n w) (rowTransferKernel β) a p * V p.2 *
        kernelPow (RowMeasure n w) (rowTransferKernel β) b p.swap =
      ((f p.1 * f p.2 * rowPower β a p * rowPower β b p.swap : ℝ) : ℂ) := by
    simp only [V, Complex.ofReal_mul, rowPower_real]
    ring
  change (∫ p : Row n w × Row n w, V p.1 *
    kernelPow (RowMeasure n w) (rowTransferKernel β) a p * V p.2 *
      kernelPow (RowMeasure n w) (rowTransferKernel β) b p.swap
      ∂(RowMeasure n w).prod (RowMeasure n w)).re = _
  simp only [he, integral_complex_ofReal, Complex.ofReal_re]

/-- The unnormalized expectation of a product at two rows is the insertion trace. -/
theorem row_insertion (hn : 3 ≤ n) (hβ : 0 < β) [NeZero w] (hw : 3 ≤ w)
    [IsProbabilityMeasure (RowMeasure n w)] (D : CountSpectrum n β w)
    (a b : ℕ) [NeZero (a + b)] (ht : 3 ≤ a + b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {f : Row n w → ℝ} (hf : Continuous f) {M : OperatorL2 (RowMeasure n w) →L[ℂ]
      OperatorL2 (RowMeasure n w)}
    (hM : ∀ g, M g =ᵐ[RowMeasure n w] fun x => (f x : ℂ) * g x) :
    partitionFn β (a + b) w n *
      (∫ q, f (countStripRestrict (a := a) (b := b) q 0) *
        f (countStripRestrict (a := a) (b := b) q (Fin.last a))
        ∂torusLaw β (a + b) w n) =
      (traceInBasis D.basis (D.operator ^ b * M * D.operator ^ a * M)).re := by
  have hself := ((RowTrace.proof n hn β hβ w hw).2 D.operator D.represents).1.isSelfAdjoint
  let F (q : Fin (a + 1) → Row n w) := f (q 0) * f (q (Fin.last a))
  have hF : Measurable F := ((hf.comp (continuous_apply 0)).mul
    (hf.comp (continuous_apply (Fin.last a)))).measurable
  rw [trace_endpoints D hself hf hM a b ha hb, ← strip_endpoints D hf a b ha hb]
  exact strip_integral hn hβ hw D a b ht hb hF

end SigmaModel.PointAxial
