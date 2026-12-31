module

public import SigmaModel.Proofs.Point.Axial.RowCorrelation
public import SigmaModel.Proofs.Point.Axial.HarmonicIntegral
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation

/-! Mixed row insertion formula and transverse translation for PointTailShorten
(L7813–L7819). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointTailShorten

open Bg ExcessHilbertSchmidt MassOneRows PointAxial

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

private theorem strip_endpoints (D : CountSpectrum n β w)
    [IsProbabilityMeasure (RowMeasure n w)] {f g : Row n w → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ q : Fin (a + 1) → Row n w,
      f (q 0) * g (q (Fin.last a)) * closedPath (rowPower β 1) (rowPower β b) q
      ∂Measure.pi (fun _ => RowMeasure n w)) =
      ∫ p : Row n w × Row n w, f p.1 * g p.2 * rowPower β a p *
        rowPower β b p.swap ∂(RowMeasure n w).prod (RowMeasure n w) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let F (p : Row n w × Row n w) := f p.1 * g p.2 * rowPower β (k + 1) p.swap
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
    (hself : IsSelfAdjoint D.operator) (M N : OperatorL2 (RowMeasure n w) →L[ℂ]
      OperatorL2 (RowMeasure n w)) (a b : ℕ) :
    traceInBasis D.basis (M * D.operator ^ a * N * D.operator ^ b) =
      traceInBasis D.basis (D.operator ^ b * M * D.operator ^ a * N) := by
  unfold traceInBasis
  apply tsum_congr
  intro i
  let K := D.operator
  let e := D.basis i
  let L := M * K ^ a * N
  change ⟪e, (L * K ^ b) e⟫_ℂ = ⟪e, (K ^ b * L) e⟫_ℂ
  change ⟪e, L ((K ^ b) e)⟫_ℂ = ⟪e, (K ^ b) (L e)⟫_ℂ
  rw [← (K ^ b).adjoint_inner_left, (hself.pow b).adjoint_eq]
  have he := pow_apply_eigenvector D b i
  change (K ^ b) e = _ at he
  rw [he, map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

private theorem trace_endpoints (D : CountSpectrum n β w)
    [IsProbabilityMeasure (RowMeasure n w)] (hself : IsSelfAdjoint D.operator)
    {f g : Row n w → ℝ} (hf : Continuous f) (hg : Continuous g)
    {M N : OperatorL2 (RowMeasure n w) →L[ℂ] OperatorL2 (RowMeasure n w)}
    (hM : ∀ v, M v =ᵐ[RowMeasure n w] fun x => (f x : ℂ) * v x)
    (hN : ∀ v, N v =ᵐ[RowMeasure n w] fun x => (g x : ℂ) * v x)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (traceInBasis D.basis (D.operator ^ b * M * D.operator ^ a * N)).re =
      ∫ p : Row n w × Row n w, f p.1 * g p.2 * rowPower β a p *
        rowPower β b p.swap ∂(RowMeasure n w).prod (RowMeasure n w) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let V (x : Row n w) : ℂ := (f x : ℂ)
  let W (x : Row n w) : ℂ := (g x : ℂ)
  have hV : Measurable V := Complex.continuous_ofReal.measurable.comp hf.measurable
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp hg.measurable
  have hVC (x : Row n w) : ‖V x‖ ≤ max C C' := by
    rw [Complex.norm_real]
    exact (hC x (Set.mem_univ _)).trans (le_max_left _ _)
  have hWC (x : Row n w) : ‖W x‖ ≤ max C C' := by
    rw [Complex.norm_real]
    exact (hC' x (Set.mem_univ _)).trans (le_max_right _ _)
  have ht := (HSInsertionKernel.proof (Row n w) (RowMeasure n w) _
    (continuous_rowKernel β) D.operator D.represents V W (max C C') hV hW hVC hWC
    M N hM hN D.Index D.basis a b ha hb).2.2
  rw [← trace_rotate_power D hself M N a b, ht]
  have he (p : Row n w × Row n w) : V p.1 *
      kernelPow (RowMeasure n w) (rowTransferKernel β) a p * W p.2 *
        kernelPow (RowMeasure n w) (rowTransferKernel β) b p.swap =
      ((f p.1 * g p.2 * rowPower β a p * rowPower β b p.swap : ℝ) : ℂ) := by
    simp only [V, W, Complex.ofReal_mul, rowPower_real]
    ring
  change (∫ p : Row n w × Row n w, V p.1 *
    kernelPow (RowMeasure n w) (rowTransferKernel β) a p * W p.2 *
      kernelPow (RowMeasure n w) (rowTransferKernel β) b p.swap
      ∂(RowMeasure n w).prod (RowMeasure n w)).re = _
  simp only [he, integral_complex_ofReal, Complex.ofReal_re]

/-- Two possibly distinct row tests have the mixed insertion trace as their
unnormalized joint expectation. Adapted from Point/Axial/RowCorrelation.lean. -/
theorem row_insertion_mixed (hn : 3 ≤ n) (hβ : 0 < β) [NeZero w] (hw : 3 ≤ w)
    [IsProbabilityMeasure (RowMeasure n w)] (D : CountSpectrum n β w)
    (a b : ℕ) [NeZero (a + b)] (ht : 3 ≤ a + b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {f g : Row n w → ℝ} (hf : Continuous f) (hg : Continuous g)
    {M N : OperatorL2 (RowMeasure n w) →L[ℂ] OperatorL2 (RowMeasure n w)}
    (hM : ∀ v, M v =ᵐ[RowMeasure n w] fun x => (f x : ℂ) * v x)
    (hN : ∀ v, N v =ᵐ[RowMeasure n w] fun x => (g x : ℂ) * v x) :
    partitionFn β (a + b) w n *
      (∫ q, f (countStripRestrict (a := a) (b := b) q 0) *
        g (countStripRestrict (a := a) (b := b) q (Fin.last a))
        ∂torusLaw β (a + b) w n) =
      (traceInBasis D.basis (D.operator ^ b * M * D.operator ^ a * N)).re := by
  have hself := ((RowTrace.proof n hn β hβ w hw).2 D.operator D.represents).1.isSelfAdjoint
  let F (q : Fin (a + 1) → Row n w) := f (q 0) * g (q (Fin.last a))
  have hF : Measurable F := ((hf.comp (continuous_apply 0)).mul
    (hg.comp (continuous_apply (Fin.last a)))).measurable
  rw [trace_endpoints D hself hf hg hM hN a b ha hb, ← strip_endpoints D hf hg a b ha hb]
  exact strip_integral hn hβ hw D a b ht hb hF

/-- Translation of a two-site expectation for a continuous spin test. -/
theorem pair_translate {t w : ℕ} [NeZero t] [NeZero w]
    (hn : 0 < n) (β : ℝ) (f : Sph n → ℝ) (hf : Continuous f)
    (x y z : Site t w) :
    (∫ q, f (q (z + x)) * f (q (z + y)) ∂torusLaw β t w n) =
      ∫ q, f (q x) * f (q y) ∂torusLaw β t w n := by
  let F (q : Config (Site t w) n) := f (q x) * f (q y)
  have hF : Continuous F := (hf.comp (continuous_apply x)).mul (hf.comp (continuous_apply y))
  have h := MobRadialBounds.torusLaw_translate hn β z
  conv_rhs =>
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

end SigmaModel.PointTailShorten
