module

public import SigmaModel.Proofs.Mass.One.Pullback
public import SigmaModel.Proofs.Mass.One.TraceTransport
public import SigmaModel.Proofs.Mass.One.RowMarginal
public import SigmaModel.Proofs.Bg.Oper.Insertion.Trace
public import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers

/-! # Operator insertion, L6225–L6232
The insertion is the adjoint of the first endpoint read composed with the weighted
last endpoint read. Both endpoint reads act on the full strip space. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassOneOperator

open Bg ExcessHilbertSchmidt MassOneRows MassOneTrace

noncomputable section

variable {n w : ℕ} [IsProbabilityMeasure (RowMeasure n w)]
  {β : ℝ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

abbrev Space (n w : ℕ) := OperatorL2 (RowMeasure n w)

structure Reads (l r : Y → Row n w) (W : Y → ℝ) where
  first : Space n w →L[ℂ] OperatorL2 ν
  last : Space n w →L[ℂ] OperatorL2 ν
  first_apply : ∀ f : Space n w, first f =ᵐ[ν] fun y => f (l y)
  last_apply : ∀ f : Space n w, last f =ᵐ[ν] fun y => (W y : ℂ) * f (r y)

omit [IsProbabilityMeasure (RowMeasure n w)] [IsProbabilityMeasure ν] in
theorem exists_reads {l r : Y → Row n w} (hl : MeasurePreserving l ν (RowMeasure n w))
    (hr : MeasurePreserving r ν (RowMeasure n w)) {W : Y → ℝ} (hW : Measurable W)
    (hbound : ∃ C : ℝ, ∀ y, ‖W y‖ ≤ C) : Nonempty (Reads (ν := ν) l r W) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨L, hL⟩ := exists_weightedPullback hl (W := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  obtain ⟨R, hR⟩ := exists_weightedPullback hr (W := fun y => (W y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hW) (C := C)
    (fun y => by simpa only [Complex.norm_real] using hC y)
  exact ⟨⟨L, R, fun f => by simpa only [one_mul] using hL f, hR⟩⟩

variable {l r : Y → Row n w} {W : Y → ℝ} (S : Reads (ν := ν) l r W)

def Reads.insertion : Space n w →L[ℂ] Space n w := S.first.adjoint ∘L S.last

private theorem power_kernel {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (j : ℕ) (hj : 1 ≤ j) :
    RepresentsKernel (RowMeasure n w) (RowMeasure n w)
      (fun p => (rowPower β j p : ℂ)) (K ^ j) := by
  simp only [rowPower_real]
  exact (TraceIteratedKernel.proof (Row n w) (RowMeasure n w) _
    (continuous_rowKernel β) K hK j hj).2.2

private theorem bounded_kernel {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ρ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {f : X × Z → ℂ} (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) :
    MemLp f 2 (μ.prod ρ) := by
  obtain ⟨C, hC⟩ := hbound
  exact OperatorPowers.memLp_of_measurable_bounded hf hC

private theorem power_bounded (β : ℝ) (j : ℕ) (hj : 1 ≤ j)
    {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K) :
    ∃ C : ℝ, ∀ p : Row n w × Row n w, ‖(rowPower β j p : ℂ)‖ ≤ C := by
  have hc := (TraceIteratedKernel.proof (Row n w) (RowMeasure n w) _
    (continuous_rowKernel β) K hK j hj).1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun p => by rw [rowPower_real]; exact hC p (Set.mem_univ _)⟩

private theorem power_measurable {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (j : ℕ) (hj : 1 ≤ j) :
    Measurable (fun p : Row n w × Row n w => (rowPower β j p : ℂ)) := by
  simp only [rowPower_real]
  exact (TraceIteratedKernel.proof (Row n w) (RowMeasure n w) _
    (continuous_rowKernel β) K hK j hj).1.measurable

omit [IsProbabilityMeasure (RowMeasure n w)] in
private theorem pulled_bound {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsFiniteMeasure ρ] {g : Row n w × Z → ℂ} (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ p, ‖g p‖ ≤ C) {s : Y → Row n w} (hs : Measurable s)
    {v : Y → ℂ} (hv : Measurable v) (hvb : ∃ C : ℝ, ∀ p, ‖v p‖ ≤ C) :
    MemLp (fun p : Y × Z => v p.1 * g (s p.1, p.2)) 2 (ν.prod ρ) := by
  obtain ⟨C, hC⟩ := hgb
  obtain ⟨D, hD⟩ := hvb
  refine bounded_kernel ((hv.comp measurable_fst).mul
    (hg.comp ((hs.comp measurable_fst).prodMk measurable_snd))) ⟨max D 0 * max C 0, ?_⟩
  intro p
  rw [norm_mul]
  exact mul_le_mul ((hD _).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

omit [IsProbabilityMeasure (RowMeasure n w)] [IsProbabilityMeasure ν] in
private theorem first_kernel {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (hl : MeasurePreserving l ν (RowMeasure n w)) {g : Row n w × Z → ℂ}
    {A : OperatorL2 ρ →L[ℂ] Space n w}
    (hA : RepresentsKernel (RowMeasure n w) ρ g A) :
    RepresentsKernel ν ρ (fun p => g (l p.1, p.2)) (S.first ∘L A) := by
  simpa only [one_mul] using pullback_kernel hl
    (W := fun _ => 1) (fun f => by simpa only [one_mul] using S.first_apply f) hA

omit [IsProbabilityMeasure (RowMeasure n w)] [IsProbabilityMeasure ν] in
private theorem last_kernel {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (hr : MeasurePreserving r ν (RowMeasure n w)) {g : Row n w × Z → ℂ}
    {A : OperatorL2 ρ →L[ℂ] Space n w}
    (hA : RepresentsKernel (RowMeasure n w) ρ g A) :
    RepresentsKernel ν ρ (fun p => (W p.1 : ℂ) * g (r p.1, p.2)) (S.last ∘L A) :=
  pullback_kernel hr S.last_apply hA

omit [IsProbabilityMeasure (RowMeasure n w)] in
private theorem pow_on_basis {K : Space n w →L[ℂ] Space n w}
    {ι : Type*} {e : HilbertBasis ι ℂ (Space n w)} {ev : ι → ℝ}
    (he : TraceClass.IsEigenbasis K e ev) (j : ℕ) (i : ι) :
    (K ^ j) (e i) = ((ev i ^ j : ℝ) : ℂ) • e i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, (he i).2, map_smul, ih, smul_smul, ← Complex.ofReal_mul,
      pow_succ']

omit [IsProbabilityMeasure (RowMeasure n w)] [IsProbabilityMeasure ν] in
private theorem single_diag {K : Space n w →L[ℂ] Space n w}
    (hself : IsSelfAdjoint K) {ι : Type*} (e : HilbertBasis ι ℂ (Space n w))
    {ev : ι → ℝ} (he : TraceClass.IsEigenbasis K e ev) (j : ℕ) (i : ι) :
    ⟪e i, (K ^ (j + 1) * S.insertion) (e i)⟫_ℂ =
      ⟪(S.first ∘L K) (e i), (S.last ∘L K ^ j) (e i)⟫_ℂ := by
  have hak : (K ^ (j + 1)).adjoint = K ^ (j + 1) := by
    change star (K ^ (j + 1)) = K ^ (j + 1)
    rw [star_pow, hself.star_eq]
  rw [mul_apply_eq_comp, ← (K ^ (j + 1)).adjoint_inner_left, hak,
    pow_on_basis he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (he i).2, pow_on_basis he]
  simp only [Reads.insertion, ContinuousLinearMap.comp_apply, map_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← S.first.adjoint_inner_right, pow_succ, Complex.ofReal_mul]
  ring

private theorem single_integral (j : ℕ) (hj : 1 ≤ j)
    (hi : Integrable (fun p : Y × Row n w =>
      ((rowPower β 1 (l p.1, p.2) : ℂ) * ((W p.1 : ℂ) * rowPower β j (r p.1, p.2))))
      (ν.prod (RowMeasure n w))) :
    (∫ p : Y × Row n w,
      (rowPower β 1 (l p.1, p.2) : ℂ) * ((W p.1 : ℂ) * rowPower β j (r p.1, p.2))
      ∂ν.prod (RowMeasure n w)) =
      ((∫ y, W y * rowPower β (j + 1) (r y, l y) ∂ν : ℝ) : ℂ) := by
  have hintegrand (p : Y × Row n w) :
      (rowPower β 1 (l p.1, p.2) : ℂ) * ((W p.1 : ℂ) * rowPower β j (r p.1, p.2)) =
      ((W p.1 * (rowPower β j (r p.1, p.2) * rowPower β 1 (p.2, l p.1)) : ℝ) : ℂ) := by
    rw [rowPower_one_symm β (l p.1) p.2]
    push_cast
    ring
  simp only [hintegrand, integral_complex_ofReal]
  congr 1
  simp only [hintegrand] at hi
  have hir : Integrable (fun p : Y × Row n w =>
      W p.1 * (rowPower β j (r p.1, p.2) * rowPower β 1 (p.2, l p.1)))
      (ν.prod (RowMeasure n w)) := hi.re
  rw [integral_prod _ hir]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_const_mul]
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change _ = (∫ x, kernelPow (RowMeasure n w) (rowTransferKernel β) (d + 1) (r y, x) *
    rowTransferKernel β (x, l y) ∂RowMeasure n w).re
  have h (x : Row n w) :
      kernelPow (RowMeasure n w) (rowTransferKernel β) (d + 1) (r y, x) *
        rowTransferKernel β (x, l y) =
      ((rowPower β (d + 1) (r y, x) * rowPower β 1 (x, l y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, rowPower_real, rowPower_real]
    rfl
  simp only [h, integral_complex_ofReal, Complex.ofReal_re]
private theorem trace_single_of_rep {K : Space n w →L[ℂ] Space n w}
    (hself : IsSelfAdjoint K) {ι : Type*} (e : HilbertBasis ι ℂ (Space n w))
    {ev : ι → ℝ} (he : TraceClass.IsEigenbasis K e ev) (j : ℕ) (hj : 1 ≤ j)
    (g h : Y × Row n w → ℂ)
    (hg : MemLp g 2 (ν.prod (RowMeasure n w)))
    (hh : MemLp h 2 (ν.prod (RowMeasure n w)))
    (hgR : RepresentsKernel ν (RowMeasure n w) g (S.first ∘L K))
    (hhR : RepresentsKernel ν (RowMeasure n w) h (S.last ∘L K ^ j))
    (hg_eq : ∀ p, g p = (rowPower β 1 (l p.1, p.2) : ℂ))
    (hh_eq : ∀ p, h p = (W p.1 : ℂ) * rowPower β j (r p.1, p.2)) :
    traceInBasis e (K ^ (j + 1) * S.insertion) =
      ((∫ y, W y * rowPower β (j + 1) (r y, l y) ∂ν : ℝ) : ℂ) := by
  obtain ⟨hi, _, hpair, _⟩ := HSKernelPairing.proof Y (Row n w) ν (RowMeasure n w)
    g hg (S.first ∘L K) hgR h (S.last ∘L K ^ j) hh hhR ι e
  have htrace : traceInBasis e (K ^ (j + 1) * S.insertion) =
      hsPair e (S.first ∘L K) (S.last ∘L K ^ j) := tsum_congr (single_diag S hself e he j)
  rw [htrace, hpair]
  simp only [hg_eq, hh_eq, Complex.star_def, Complex.conj_ofReal] at hi ⊢
  exact single_integral j hj hi


theorem first_power {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (hl : MeasurePreserving l ν (RowMeasure n w)) :
    let g := fun p : Y × Row n w => (rowPower β 1 (l p.1, p.2) : ℂ)
    MemLp g 2 (ν.prod (RowMeasure n w)) ∧
      RepresentsKernel ν (RowMeasure n w) g (S.first ∘L K) := by
  intro g
  constructor
  · refine bounded_kernel (μ := ν) (ρ := RowMeasure n w) (f := g)
      ((power_measurable hK 1 (by omega)).comp
      ((hl.measurable.comp measurable_fst).prodMk measurable_snd)) ?_
    obtain ⟨C, hC⟩ := power_bounded β 1 (by omega) hK
    exact ⟨C, fun p => hC _⟩
  · simpa only [pow_one] using first_kernel S hl (power_kernel hK 1 (by omega))

theorem last_power {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (hr : MeasurePreserving r ν (RowMeasure n w)) (hW : Measurable W)
    (hb : ∃ C : ℝ, ∀ y, ‖W y‖ ≤ C) (j : ℕ) (hj : 1 ≤ j) :
    let h := fun p : Y × Row n w => (W p.1 : ℂ) * rowPower β j (r p.1, p.2)
    MemLp h 2 (ν.prod (RowMeasure n w)) ∧
      RepresentsKernel ν (RowMeasure n w) h (S.last ∘L K ^ j) := by
  intro h
  constructor
  · have hm : Measurable h := ((Complex.continuous_ofReal.measurable.comp hW).comp
        measurable_fst).mul ((power_measurable hK j hj).comp
        ((hr.measurable.comp measurable_fst).prodMk measurable_snd))
    obtain ⟨C, hC⟩ := power_bounded β j hj hK
    obtain ⟨D, hD⟩ := hb
    refine bounded_kernel hm ⟨max D 0 * max C 0, ?_⟩
    intro p
    change ‖(W p.1 : ℂ) * (rowPower β j (r p.1, p.2) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul ((hD _).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  · have hrep := power_kernel hK j hj
    exact last_kernel S hr (g := fun p : Row n w × Row n w => (rowPower β j p : ℂ))
      (A := K ^ j) hrep

theorem trace_single {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (hself : IsSelfAdjoint K)
    {ι : Type*} (e : HilbertBasis ι ℂ (Space n w)) {ev : ι → ℝ}
    (he : TraceClass.IsEigenbasis K e ev) (j : ℕ) (hj : 1 ≤ j)
    (hl : MeasurePreserving l ν (RowMeasure n w)) (hr : MeasurePreserving r ν (RowMeasure n w))
    (hW : Measurable W) (hb : ∃ C : ℝ, ∀ y, ‖W y‖ ≤ C) :
    traceInBasis e (K ^ (j + 1) * S.insertion) =
      ((∫ y, W y * rowPower β (j + 1) (r y, l y) ∂ν : ℝ) : ℂ) := by
  obtain ⟨hg, hgR⟩ := first_power S hK hl
  obtain ⟨hh, hhR⟩ := last_power S hK hr hW hb j hj
  exact trace_single_of_rep (β := β) S hself e he j hj _ _ hg hh hgR hhR
    (fun _ => rfl) (fun _ => rfl)

private theorem kernel_adjoint_sandwich
    {A : Space n w →L[ℂ] Space n w} (hA : IsSelfAdjoint A)
    {s : Y → Row n w} (hs : MeasurePreserving s ν (RowMeasure n w))
    {v : Y → ℂ} (hv : Measurable v) (hvb : ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C)
    {L : Space n w →L[ℂ] OperatorL2 ν}
    (hL : ∀ f : Space n w, L f =ᵐ[ν] fun y => v y * f (s y))
    {g : Y × Row n w → ℂ} (hgm : Measurable g)
    (hgb : ∃ C : ℝ, ∀ p, ‖g p‖ ≤ C)
    (hg : MemLp g 2 (ν.prod (RowMeasure n w)))
    (hgR : RepresentsKernel ν (RowMeasure n w) g (L ∘L A)) :
    let k := fun p : Y × Y => v p.1 * star (g (p.2, s p.1))
    MemLp k 2 (ν.prod ν) ∧
      RepresentsKernel ν ν k (L ∘L A ∘L L.adjoint) := by
  intro k
  have hA' : (L ∘L A).adjoint = A ∘L L.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq]
  have hrep := HSKernelAdjoint.proof Y (Row n w) ν (RowMeasure n w) g hg _ hgR
  rw [hA'] at hrep
  have hgm' : Measurable (kernelAdjoint g) :=
    Complex.continuous_conj.measurable.comp (hgm.comp measurable_swap)
  have hgb' : ∃ C : ℝ, ∀ p, ‖kernelAdjoint g p‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgb
    exact ⟨C, fun p => by rw [kernelAdjoint, norm_star]; exact hC _⟩
  constructor
  · exact pulled_bound (ν := ν) (ρ := ν) (g := kernelAdjoint g) (s := s) (v := v)
      hgm' hgb' hs.measurable hv hvb
  · have h := pullback_kernel hs hL hrep
    change RepresentsKernel ν ν k (L ∘L (A ∘L L.adjoint)) at h
    rw [← ContinuousLinearMap.comp_assoc] at h
    exact h

private theorem first_sandwich {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (hself : IsSelfAdjoint K) (hl : MeasurePreserving l ν (RowMeasure n w)) :
    let g := fun p : Y × Y => (rowPower β 1 (l p.1, l p.2) : ℂ)
    MemLp g 2 (ν.prod ν) ∧
      RepresentsKernel ν ν g (S.first ∘L K ∘L S.first.adjoint) := by
  intro g
  obtain ⟨hm, hrep⟩ := first_power S hK hl
  let k (p : Y × Row n w) := (rowPower β 1 (l p.1, p.2) : ℂ)
  have hkm : Measurable k := (power_measurable hK 1 (by omega)).comp
    ((hl.measurable.comp measurable_fst).prodMk measurable_snd)
  have hkb : ∃ C : ℝ, ∀ p, ‖k p‖ ≤ C := by
    obtain ⟨C, hC⟩ := power_bounded β 1 (by omega) hK
    exact ⟨C, fun p => hC _⟩
  have h := kernel_adjoint_sandwich (A := K) hself hl
    (v := fun _ => 1) measurable_const ⟨1, by simp⟩
    (L := S.first) (fun f => by simpa only [one_mul] using S.first_apply f)
    (g := k) hkm hkb hm hrep
  have he : (fun p : Y × Y => (1 : ℂ) * star (k (p.2, l p.1))) = g := by
    funext p
    simp only [one_mul, k, Complex.star_def, Complex.conj_ofReal, g]
    rw [rowPower_one_symm β]
  rwa [he] at h

private theorem last_sandwich {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (hself : IsSelfAdjoint K) (hr : MeasurePreserving r ν (RowMeasure n w))
    (hW : Measurable W) (hb : ∃ C : ℝ, ∀ y, ‖W y‖ ≤ C) (m : ℕ) (hm : 1 ≤ m) :
    let h := fun p : Y × Y =>
      ((W p.1 * W p.2 * rowPower β m (r p.2, r p.1) : ℝ) : ℂ)
    MemLp h 2 (ν.prod ν) ∧
      RepresentsKernel ν ν h (S.last ∘L (K ^ m) ∘L S.last.adjoint) := by
  intro h
  obtain ⟨hmem, hrep⟩ := last_power S hK hr hW hb m hm
  let k (p : Y × Row n w) := (W p.1 : ℂ) * rowPower β m (r p.1, p.2)
  have hkm : Measurable k := ((Complex.continuous_ofReal.measurable.comp hW).comp
    measurable_fst).mul ((power_measurable hK m hm).comp
    ((hr.measurable.comp measurable_fst).prodMk measurable_snd))
  have hkb : ∃ C : ℝ, ∀ p, ‖k p‖ ≤ C := by
    obtain ⟨C, hC⟩ := power_bounded β m hm hK
    obtain ⟨D, hD⟩ := hb
    refine ⟨max D 0 * max C 0, fun p => ?_⟩
    change ‖(W p.1 : ℂ) * (rowPower β m (r p.1, p.2) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul ((hD _).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have hselfm : IsSelfAdjoint (K ^ m) := hself.pow m
  have h' := kernel_adjoint_sandwich (A := K ^ m) hselfm hr
    (v := fun y => (W y : ℂ)) (Complex.continuous_ofReal.measurable.comp hW)
    (by simpa only [Complex.norm_real] using hb) (L := S.last) S.last_apply
    (g := k) hkm hkb hmem hrep
  have he : (fun p : Y × Y => (W p.1 : ℂ) * star (k (p.2, r p.1))) = h := by
    funext p
    simp only [k, Complex.star_def, map_mul, Complex.conj_ofReal, h, Complex.ofReal_mul]
    ring
  rwa [he] at h'

omit [IsProbabilityMeasure (RowMeasure n w)] [IsProbabilityMeasure ν] in
private theorem trace_double_transport {K : Space n w →L[ℂ] Space n w}
    (hself : IsSelfAdjoint K) (m : ℕ) {ι κ : Type*}
    (e : HilbertBasis ι ℂ (Space n w)) (d : HilbertBasis κ ℂ (OperatorL2 ν))
    (hR : Summable (fun i => ‖(S.last ∘L K ^ m) (e i)‖ ^ 2))
    (hA : Summable (fun j => ‖(S.first ∘L K ∘L S.first.adjoint) (d j)‖ ^ 2)) :
    traceInBasis e (K ^ m * S.insertion.adjoint * K * S.insertion) =
      traceInBasis d ((S.first ∘L K ∘L S.first.adjoint) *
        (S.last ∘L (K ^ m) ∘L S.last.adjoint)) := by
  let A := (K ^ m) ∘L S.last.adjoint
  let C := S.first ∘L K ∘L S.first.adjoint
  let D := C ∘L S.last
  have hA₀ : Summable (fun j => ‖A (d j)‖ ^ 2) := by
    have h := hs_adjoint e d (S.last ∘L K ^ m) hR
    rw [ContinuousLinearMap.adjoint_comp, (hself.pow m).adjoint_eq] at h
    exact h
  have hD : Summable (fun i => ‖D (e i)‖ ^ 2) := hs_comp_right d d e C S.last hA
  have h1 : K ^ m * S.insertion.adjoint * K * S.insertion = A ∘L D := by
    ext f
    simp only [Reads.insertion, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      A, C, D]
    rfl
  have h2 : D ∘L A = (S.first ∘L K ∘L S.first.adjoint) *
      (S.last ∘L (K ^ m) ∘L S.last.adjoint) := by
    ext f
    rfl
  rw [h1, ← h2]
  exact trace_swap e d A D hA₀ hD

omit [IsProbabilityMeasure (RowMeasure n w)] in
private theorem trace_double_of_rep {K : Space n w →L[ℂ] Space n w}
    (hself : IsSelfAdjoint K) (m : ℕ) {ι : Type*}
    (e : HilbertBasis ι ℂ (Space n w))
    (hR : Summable (fun i => ‖(S.last ∘L K ^ m) (e i)‖ ^ 2))
    (g h : Y × Y → ℂ)
    (hg : MemLp g 2 (ν.prod ν)) (hh : MemLp h 2 (ν.prod ν))
    (hgR : RepresentsKernel ν ν g (S.first ∘L K ∘L S.first.adjoint))
    (hhR : RepresentsKernel ν ν h (S.last ∘L (K ^ m) ∘L S.last.adjoint))
    (hg_eq : ∀ p, g p = (rowPower β 1 (l p.1, l p.2) : ℂ))
    (hh_eq : ∀ p, h p = ((W p.1 * W p.2 * rowPower β m (r p.2, r p.1) : ℝ) : ℂ)) :
    traceInBasis e (K ^ m * S.insertion.adjoint * K * S.insertion) =
      ((∫ p, W p.1 * W p.2 * rowPower β 1 (l p.1, l p.2) *
        rowPower β m (r p.2, r p.1) ∂ν.prod ν : ℝ) : ℂ) := by
  obtain ⟨κ, d, _⟩ := exists_hilbertBasis ℂ (OperatorL2 ν)
  let A := S.first ∘L K ∘L S.first.adjoint
  let C := S.last ∘L (K ^ m) ∘L S.last.adjoint
  have hA := (HSKernelNorm.proof Y Y ν ν g hg A hgR κ d).1
  rw [trace_double_transport S hself m e d hR hA]
  change traceInBasis d (A * C) = _
  have hAself : A.adjoint = A := by
    simp only [A, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hself.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hdiag (j : κ) : ⟪d j, (A * C) (d j)⟫_ℂ = ⟪A (d j), C (d j)⟫_ℂ := by
    rw [mul_apply_eq_comp, ← A.adjoint_inner_left, hAself]
  have hpair : traceInBasis d (A * C) = hsPair d A C := tsum_congr hdiag
  rw [hpair, (HSKernelPairing.proof Y Y ν ν g hg A hgR h C hh hhR κ d).2.2.1]
  simp only [hg_eq, hh_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  ring

theorem trace_double {K : Space n w →L[ℂ] Space n w}
    (hK : RepresentsKernel (RowMeasure n w) (RowMeasure n w) (rowTransferKernel β) K)
    (hself : IsSelfAdjoint K) {ι : Type*} (e : HilbertBasis ι ℂ (Space n w))
    (hl : MeasurePreserving l ν (RowMeasure n w)) (hr : MeasurePreserving r ν (RowMeasure n w))
    (hW : Measurable W) (hb : ∃ C : ℝ, ∀ y, ‖W y‖ ≤ C) (m : ℕ) (hm : 1 ≤ m) :
    traceInBasis e (K ^ m * S.insertion.adjoint * K * S.insertion) =
      ((∫ p, W p.1 * W p.2 * rowPower β 1 (l p.1, l p.2) *
        rowPower β m (r p.2, r p.1) ∂ν.prod ν : ℝ) : ℂ) := by
  obtain ⟨hR, hrepR⟩ := last_power S hK hr hW hb m hm
  have hRsum := (HSKernelNorm.proof Y (Row n w) ν (RowMeasure n w)
    (fun p => (W p.1 : ℂ) * rowPower β m (r p.1, p.2)) hR
    (S.last ∘L K ^ m) hrepR ι e).1
  obtain ⟨hg, hgR⟩ := first_sandwich S hK hself hl
  obtain ⟨hh, hhR⟩ := last_sandwich S hK hself hr hW hb m hm
  exact trace_double_of_rep (β := β) S hself m e hRsum _ _ hg hh hgR hhR
    (fun _ => rfl) (fun _ => rfl)

end

end SigmaModel.MassOneOperator

