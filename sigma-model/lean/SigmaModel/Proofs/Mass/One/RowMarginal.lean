module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.CountStripLaw
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Top
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Tail
public import SigmaModel.Proofs.Loc.Tiles.Torus
public import SigmaModel.Statements.Mass.Periods

/-! # Row marginal integral, L6225–L6232
Use the consecutive path marginal to integrate rows outside the insertion. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MassOneRows

open Bg ExcessHilbertSchmidt

noncomputable section

variable {n w : ℕ}

abbrev RowMeasure (n w : ℕ) := productUnif (Fin w) n

@[expose] def rowPower (β : ℝ) (j : ℕ) (p : Row n w × Row n w) : ℝ :=
  (kernelPow (RowMeasure n w) (rowTransferKernel β) j p).re

theorem rowPower_one (β : ℝ) :
    rowPower (n := n) (w := w) β 1 = fun p => (rowTransferKernel β p).re := rfl

theorem rowPower_real (β : ℝ) (j : ℕ) (p : Row n w × Row n w) :
    (rowPower β j p : ℂ) = kernelPow (RowMeasure n w) (rowTransferKernel β) j p :=
  ofReal_iteratedRowKernel β j p

theorem rowPower_one_symm (β : ℝ) (x y : Row n w) :
    rowPower β 1 (x, y) = rowPower β 1 (y, x) := by
  simp only [rowPower_one, rowTransferKernel, Complex.ofReal_re]
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm
    (∑ i, ‖(x i : Amb n) - (x (cycleNext i) : Amb n)‖ ^ 2)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev]

/-- A given row operator and eigenbasis extend to the spectral data used in the strip law. -/
theorem exists_spectrum [NeZero w] (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hw : 3 ≤ w)
    {K : OperatorL2 (RowMeasure n w) →L[ℂ] OperatorL2 (RowMeasure n w)}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    {ι : Type} (e : HilbertBasis ι ℂ (OperatorL2 (RowMeasure n w))) (ev : ι → ℝ)
    (he : TraceClass.IsEigenbasis K e ev) :
    ∃ D : CountSpectrum n β w, D.operator = K := by
  let ν := RowMeasure n w
  have := isProbabilityMeasure_rows (n := n) (by omega) w
  obtain ⟨hpos, hcompact, _, htrace⟩ := (RowTrace.proof n hn β hβ w hw).2 K hK
  have hrepr : RepresentsKernel ν ν (fun p => ((rowTransferKernel β p).re : ℂ)) K := by
    simp only [ofReal_rowKernel]
    exact hK
  obtain ⟨hKpos, ψ, v, _, _, hv, hKv, hsimple⟩ := Jentzsch.proof (Row n w) ν
    (IsProbabilityMeasure.ne_zero ν) (fun p => (rowTransferKernel β p).re)
    (continuous_rowKernelReal β) (rowKernelReal_pos β) K hcompact hpos hrepr
  have hs := (htrace ι e ev he).1
  obtain ⟨j, hj, hjunique⟩ := JentzschTail.proof _ K v hKpos hv hKv hsimple ι e ev he hs
  refine ⟨⟨K, hK, ι, e, ev, he, hs, j, hKpos, hj.1, ?_⟩, rfl⟩
  intro i hi
  -- A top eigenvector is proportional to the designated one.
  obtain ⟨c, hc⟩ := hsimple (e i) (by rw [(he i).2, hi])
  obtain ⟨d, hd⟩ := hsimple (e j) (by rw [(he j).2, hj.1])
  have hdi : d ≠ 0 := by
    intro hz
    have hh : ‖e j‖ = 0 := by rw [hd, hz, zero_smul, norm_zero]
    simp [e.orthonormal.norm_eq_one] at hh
  have hij : e i = (c / d) • e j := by rw [hd, smul_smul, div_mul_cancel₀ _ hdi, hc]
  by_contra hne
  have hz := e.orthonormal.inner_eq_zero hne
  rw [hij, inner_smul_left, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one] at hz
  simp at hz
  have hc0 := hz.resolve_right hdi
  have hh : ‖e i‖ = 0 := by rw [hc, hc0, zero_smul, norm_zero]
  simp [e.orthonormal.norm_eq_one] at hh

variable [NeZero w] [IsProbabilityMeasure (RowMeasure n w)]

omit [NeZero w] [IsProbabilityMeasure (RowMeasure n w)] in
theorem strip_weight_eq {β : ℝ} (D : CountSpectrum n β w) (a b : ℕ)
    (q : Fin (a + 1) → Row n w) :
    D.stripWeight (D.kernel b) q =
      closedPath (rowPower β 1) (rowPower β b) q / ‖D.operator‖ ^ (a + b) := by
  change (∏ i : Fin a, D.kernel 1 (q i.castSucc) (q i.succ)) *
    D.kernel b (q (Fin.last a)) (q 0) = _
  simp only [CountSpectrum.kernel, rowPower, closedPath, pow_one, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_mul_div_comm, ← pow_add]

omit [NeZero w] [IsProbabilityMeasure (RowMeasure n w)] in
private theorem strip_weight_nonneg {β : ℝ} (D : CountSpectrum n β w)
    (a b : ℕ) (hb : 1 ≤ b) (q : Fin (a + 1) → Row n w) :
    0 ≤ D.stripWeight (D.kernel b) q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  change 0 ≤ (∏ i : Fin a, D.kernel 1 (q i.castSucc) (q i.succ)) *
    D.kernel (j + 1) (q (Fin.last a)) (q 0)
  exact mul_nonneg (Finset.prod_nonneg fun i _ => kernel_nonneg D 0 (q i.castSucc, q i.succ))
    (kernel_nonneg D j (q (Fin.last a), q 0))

/-- Unnormalized expectations are integrals of the retained path density. -/
theorem strip_integral (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hw : 3 ≤ w)
    (D : CountSpectrum n β w) (a b : ℕ) [NeZero (a + b)]
    (ht : 3 ≤ a + b) (hb : 1 ≤ b)
    {F : (Fin (a + 1) → Row n w) → ℝ} (hF : Measurable F) :
    partitionFn β (a + b) w n *
        (∫ q, F (countStripRestrict (a := a) (b := b) q) ∂torusLaw β (a + b) w n) =
      ∫ q, F q * closedPath (rowPower β 1) (rowPower β b) q
        ∂Measure.pi (fun _ => RowMeasure n w) := by
  let ν := Measure.pi fun _ : Fin (a + 1) => RowMeasure n w
  let f (q : Fin (a + 1) → Row n w) := D.stripWeight (D.kernel b) q
  let μ := ν.withDensity (fun q => ENNReal.ofReal (f q))
  have hf : Measurable f := (continuous_closedPath (continuous_kernel D (by omega))
    (continuous_kernel D hb)).measurable
  have hf₀ (q : Fin (a + 1) → Row n w) : 0 ≤ f q :=
    strip_weight_nonneg D a b hb q
  obtain ⟨hmass, hmap⟩ := CountStripLaw.proof n hn β hβ a b w ht hw hb D
  have hmass' : μ Set.univ = ENNReal.ofReal (1 + D.excited (a + b : ℕ)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmass
  have hmap' : Measure.map (countStripRestrict (a := a) (b := b))
      (torusLaw β (a + b) w n) = normalize μ := hmap
  have hZ := partition_div_norm_pow hn hβ hw D (a + b) ht
  have hpos : 0 < partitionFn β (a + b) w n :=
    (PartitionPositive.proof n (by omega) β (a + b) w).2
  have hden : 0 < ‖D.operator‖ ^ (a + b) := pow_pos D.norm_pos _
  have hreal : 0 < 1 + D.excited (a + b : ℕ) := by rw [← hZ]; positivity
  have hπ : Measurable (countStripRestrict (n := n) (a := a) (b := b) (w := w)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  rw [← integral_map hπ.aemeasurable (hF.aestronglyMeasurable), hmap',
    normalize, integral_smul_measure, hmass', ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hreal.le, ← hZ]
  have hμ : μ = ν.withDensity (fun q => ((Real.toNNReal (f q) : ℝ≥0) : ℝ≥0∞)) := rfl
  rw [hμ, integral_withDensity_eq_integral_smul hf.real_toNNReal]
  have hsmul (q : Fin (a + 1) → Row n w) : (Real.toNNReal (f q)) • F q = f q * F q := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hf₀ q), smul_eq_mul]
  simp only [hsmul]
  have heq : (fun q => f q * F q) =
      fun q => (F q * closedPath (rowPower β 1) (rowPower β b) q) / ‖D.operator‖ ^ (a + b) := by
    funext q
    change D.stripWeight (D.kernel b) q * F q = _
    rw [strip_weight_eq D a b q]
    ring
  rw [heq, integral_div]
  let Z := partitionFn β (a + b) w n
  let d := ‖D.operator‖ ^ (a + b)
  let I := ∫ q, F q * closedPath (rowPower β 1) (rowPower β b) q ∂ν
  change Z * ((Z / d)⁻¹ • (I / d)) = I
  rw [smul_eq_mul]
  have hZ0 : Z ≠ 0 := hpos.ne'
  have hd0 : d ≠ 0 := hden.ne'
  field_simp

end

end SigmaModel.MassOneRows
