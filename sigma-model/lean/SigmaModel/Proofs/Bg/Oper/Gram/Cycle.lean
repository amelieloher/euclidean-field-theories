module

public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing
public import SigmaModel.Proofs.Bg.Oper.Gram.Kernel

/-!
# HSKernelCycle and HSGramCycle (L3231–L3234)

Integrate out the first vertex of the cycle, composing the closing edge and the first edge.
For two vertices the integral equals the Hilbert–Schmidt pairing with an adjoint kernel.
For one vertex the Gram diagonal is the pointwise integral of the squared kernel norm.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace SigmaModel.Bg

namespace GramCycleProof

variable {X : Type*}

private def openChain {n : ℕ} (k : X × X → ℂ) (q : Fin (n + 1) → X) : ℂ :=
  ∏ i : Fin n, k (q i.castSucc, q i.succ)

private def closedChain {n : ℕ} (k l : X × X → ℂ) (q : Fin (n + 2) → X) : ℂ :=
  openChain k q * l (q (Fin.last (n + 1)), q 0)

private theorem closedChain_cons {n : ℕ} (k l : X × X → ℂ) (x : X)
    (q : Fin (n + 2) → X) :
    closedChain k l (Fin.cons x q) =
      (l (q (Fin.last (n + 1)), x) * k (x, q 0)) * openChain k q := by
  simp [closedChain, openChain, Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm]

private theorem closedChain_cycle {n : ℕ} (k : X × X → ℂ) (q : Fin (n + 2) → X) :
    closedChain k k q = ∏ i : Fin (n + 2), k (q i, q (cycleNext i)) := by
  rw [Fin.prod_univ_castSucc]
  unfold closedChain openChain
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hi : cycleNext i.castSucc = i.succ := by
      apply Fin.ext
      change (i.val + 1) % (n + 2) = i.val + 1
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [hi]
  · have hi : cycleNext (Fin.last (n + 1)) = 0 := by
      apply Fin.ext
      exact Nat.mod_self _
    rw [hi]

variable [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem pair_coordinates {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → X => (q i, q j))
      (Measure.pi fun _ => μ) (μ.prod μ) := by
  obtain h | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
  · exact (hij h.symm).elim
  exact (QuasiMeasurePreserving.prodMap (MeasurePreserving.id μ).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval (fun _ => μ) j)).comp
      (measurePreserving_piFinSuccAbove (fun _ => μ) i).quasiMeasurePreserving

private theorem closedChain_measurable {n : ℕ} {k l : X × X → ℂ}
    (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ)) :
    AEStronglyMeasurable (closedChain (n := n) k l) (Measure.pi fun _ => μ) := by
  unfold closedChain openChain
  apply AEStronglyMeasurable.mul
  · apply Finset.aestronglyMeasurable_fun_prod
    intro i _
    refine hk.aestronglyMeasurable.comp_quasiMeasurePreserving (pair_coordinates ?_)
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  · refine hl.aestronglyMeasurable.comp_quasiMeasurePreserving (pair_coordinates ?_)
    intro h
    have hv := congrArg Fin.val h
    simp at hv

private noncomputable def absKernel (k : X × X → ℂ) (p : X × X) : ℂ := (‖k p‖ : ℂ)

omit [SigmaFinite μ] in
private theorem normIntegral_cons {n : ℕ} (k l : X × X → ℂ) (q : Fin (n + 2) → X) :
    (∫ x, ‖closedChain k l (Fin.cons x q)‖ ∂μ) =
      ‖closedChain (absKernel k) (kernelComp μ (absKernel l) (absKernel k)) q‖ := by
  have hopen : openChain (absKernel k) q = (‖openChain k q‖ : ℂ) := by
    simp only [openChain, absKernel, Complex.norm_prod, Complex.ofReal_prod]
  have hcomp (p : X × X) : kernelComp μ (absKernel l) (absKernel k) p =
      ((∫ x, ‖l (p.1, x) * k (x, p.2)‖ ∂μ : ℝ) : ℂ) := by
    simp only [kernelComp, absKernel, ← Complex.ofReal_mul, ← norm_mul,
      integral_complex_ofReal]
  rw [closedChain, hopen, hcomp, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), mul_comm ‖openChain k q‖]
  simp only [closedChain_cons, norm_mul, integral_mul_const]

private theorem integrate_vertex {n : ℕ} {k l : X × X → ℂ}
    (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ))
    (hsec : ∀ᵐ p ∂μ.prod μ, Integrable (fun x => l (p.1, x) * k (x, p.2)) μ)
    (hi : Integrable (closedChain (n := n) (absKernel k)
      (kernelComp μ (absKernel l) (absKernel k))) (Measure.pi fun _ => μ)) :
    Integrable (closedChain (n := n + 1) k l) (Measure.pi fun _ => μ) ∧
    (∫ q, closedChain (n := n + 1) k l q ∂Measure.pi (fun _ => μ)) =
      ∫ q, closedChain (n := n) k (kernelComp μ l k) q ∂Measure.pi (fun _ => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) => X) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 3) => μ) 0).symm e
  have he_app (p : X × (Fin (n + 2) → X)) : e.symm p = Fin.cons p.1 p.2 := by
    rw [show e.symm p = Fin.insertNth 0 p.1 p.2 from rfl, Fin.insertNth_zero]
    rfl
  let f (p : X × (Fin (n + 2) → X)) := closedChain k l (Fin.cons p.1 p.2)
  have hfe : f = closedChain k l ∘ e.symm := funext fun p => by simp [f, he_app]
  have hfm : AEStronglyMeasurable f (μ.prod (Measure.pi fun _ => μ)) :=
    hfe ▸ (closedChain_measurable hk hl).comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have hp : Measure.QuasiMeasurePreserving (fun q : Fin (n + 2) → X =>
      (q (Fin.last (n + 1)), q 0)) (Measure.pi fun _ => μ) (μ.prod μ) :=
    pair_coordinates (by simp)
  have hf : Integrable f (μ.prod (Measure.pi fun _ => μ)) := by
    apply (integrable_prod_iff' hfm).mpr
    refine ⟨?_, hi.norm.congr (Filter.Eventually.of_forall fun q => (normIntegral_cons k l q).symm)⟩
    filter_upwards [hp.tendsto_ae.eventually hsec] with q hq
    simpa only [f, closedChain_cons] using hq.mul_const (openChain k q)
  constructor
  · exact (he.integrable_comp_emb e.symm.measurableEmbedding).mp (hfe ▸ hf)
  · rw [← he.integral_comp' (closedChain k l)]
    change (∫ p, (closedChain k l ∘ e.symm) p ∂_) = _
    rw [← hfe, integral_prod_symm f hf]
    apply integral_congr_ae
    filter_upwards with q
    change (∫ x, closedChain k l (Fin.cons x q) ∂μ) = _
    simp only [closedChain_cons, integral_mul_const]
    exact mul_comm _ _

private theorem closedChain_two (k l : X × X → ℂ) (p : X × X) :
    closedChain k l (MeasurableEquiv.finTwoArrow.symm p) = k p * l p.swap := by
  rw [closedChain, openChain, Fin.prod_univ_one]
  rfl

private theorem cycle_two {ι : Type*} (e : HilbertBasis ι ℂ (OperatorL2 μ))
    {k l : X × X → ℂ} (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ))
    {A B : OperatorL2 μ →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ μ k A) (hB : RepresentsKernel μ μ l B) :
    Integrable (closedChain (n := 0) k l) (Measure.pi fun _ => μ) ∧
    Summable (fun i => ⟪e i, (B * A) (e i)⟫_ℂ) ∧
    traceInBasis e (B * A) = ∫ q, closedChain (n := 0) k l q ∂Measure.pi (fun _ => μ) := by
  have h := HSKernelPairing.proof X X μ μ (kernelAdjoint l)
    (KernelProof.memLp_kernelAdjoint hl) B.adjoint (HSKernelAdjoint.proof X X μ μ l hl B hB)
    k A hk hA ι e
  have hdiag (i : ι) : ⟪B.adjoint (e i), A (e i)⟫_ℂ = ⟪e i, (B * A) (e i)⟫_ℂ :=
    B.adjoint_inner_left _ _
  have hprod (p : X × X) : star (kernelAdjoint l p) * k p =
      closedChain k l (MeasurableEquiv.finTwoArrow.symm p) := by
    rw [closedChain_two, kernelAdjoint, star_star, mul_comm]
    rfl
  have he := (measurePreserving_finTwoArrow μ).symm MeasurableEquiv.finTwoArrow
  refine ⟨(he.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mp
    (by
      change Integrable (fun p => closedChain k l (MeasurableEquiv.finTwoArrow.symm p)) _
      simpa only [hprod] using h.1), ?_, ?_⟩
  · simpa only [hdiag] using h.2.1
  · rw [← he.integral_comp' (closedChain k l)]
    simpa only [hsPair, hdiag, ← hprod, traceInBasis] using h.2.2.1

private theorem closedChain_trace {ι : Type*} (e : HilbertBasis ι ℂ (OperatorL2 μ))
    (n : ℕ) {k l : X × X → ℂ} (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ))
    {A B : OperatorL2 μ →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ μ k A) (hB : RepresentsKernel μ μ l B) :
    Integrable (closedChain (n := n) k l) (Measure.pi fun _ => μ) ∧
    Summable (fun i => ⟪e i, (B * A ^ (n + 1)) (e i)⟫_ℂ) ∧
    traceInBasis e (B * A ^ (n + 1)) =
      ∫ q, closedChain (n := n) k l q ∂Measure.pi (fun _ => μ) := by
  induction n generalizing k l A B with
  | zero => simpa only [zero_add, pow_one] using cycle_two e hk hl hA hB
  | succ n ih =>
    obtain ⟨hsec, hcomp, hrep⟩ := HSKernelProduct.proof X X μ μ l hl B hB X μ k A hk hA
    have hk' : MemLp (absKernel k) 2 (μ.prod μ) := hk.norm.ofReal
    have hl' : MemLp (absKernel l) 2 (μ.prod μ) := hl.norm.ofReal
    obtain ⟨C, hC, _⟩ := HSKernelOperator.proof X X μ μ (absKernel k) hk'
    obtain ⟨D, hD, _⟩ := HSKernelOperator.proof X X μ μ (absKernel l) hl'
    obtain ⟨_, habs, hrepabs⟩ :=
      HSKernelProduct.proof X X μ μ (absKernel l) hl' D hD X μ (absKernel k) C hk' hC
    obtain ⟨hi, hfold⟩ := integrate_vertex hk hl hsec (ih hk' habs hC hrepabs).1
    obtain ⟨_, hs, ht⟩ := ih hk hcomp hA hrep
    have hmul : B * A ^ (n + 1 + 1) = (B ∘L A) * A ^ (n + 1) := by
      rw [pow_succ' A (n + 1), ← mul_assoc]
      rfl
    exact ⟨hi, hmul ▸ hs, (hmul ▸ ht).trans hfold.symm⟩

end GramCycleProof

open GramCycleProof in
theorem HSKernelCycle.proof : HSKernelCycle.Stmt := by
  intro X _ μ _ k hk A hA ι e m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := by
    simpa only [Nat.add_comm] using Nat.exists_eq_add_of_le hm
  have h := closedChain_trace e n hk hk hA hA
  rw [funext (closedChain_cycle (n := n) k)] at h
  simpa only [← pow_succ', show n + 1 + 1 = n + 2 from rfl] using h

private theorem gram_diagonal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) :
    Integrable (fun x => kernelComp ν k (kernelAdjoint k) (x, x)) μ ∧
    (∫ x, kernelComp ν k (kernelAdjoint k) (x, x) ∂μ) =
      ((∫ p, ‖k p‖ ^ 2 ∂μ.prod ν : ℝ) : ℂ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have hd (x : X) : kernelComp ν k (kernelAdjoint k) (x, x) =
      ((∫ y, ‖k (x, y)‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    simp only [kernelComp, kernelAdjoint, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, integral_complex_ofReal]
  refine ⟨?_, ?_⟩
  · rw [funext hd]
    convert hi.integral_prod_left.ofReal (𝕜 := ℂ) using 1
  · simp only [hd, integral_complex_ofReal, integral_prod _ hi]

private theorem trace_gram_one {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) {A : OperatorL2 ν →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ ν k A) (e : HilbertBasis ι ℂ (OperatorL2 μ)) :
    traceInBasis e (A ∘L A.adjoint) = ((∫ p, ‖k p‖ ^ 2 ∂μ.prod ν : ℝ) : ℂ) := by
  have hnorm := (HSKernelNorm.proof Y X ν μ (kernelAdjoint k)
    (KernelProof.memLp_kernelAdjoint hk) A.adjoint
    (HSKernelAdjoint.proof X Y μ ν k hk A hA) ι e).2
  have hdiag (i : ι) :
      ⟪e i, (A ∘L A.adjoint) (e i)⟫_ℂ = (‖A.adjoint (e i)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ← A.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]
    rfl
  rw [traceInBasis]
  simp only [hdiag, ← Complex.ofReal_tsum]
  change (hsNormSq e A.adjoint : ℂ) = _
  rw [hnorm, ← integral_prod_swap (μ := μ) (ν := ν)]
  simp only [kernelAdjoint, Prod.swap, norm_star]

private theorem gram_cycle_one {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) {A : OperatorL2 ν →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ ν k A) (e : HilbertBasis ι ℂ (OperatorL2 μ)) :
    let L := kernelComp ν k (kernelAdjoint k)
    let g := fun q : Fin 1 → X => ∏ i : Fin 1, L (q i, q (cycleNext i))
    Integrable g (Measure.pi fun _ => μ) ∧
    traceInBasis e (A ∘L A.adjoint) = ∫ q, g q ∂Measure.pi (fun _ => μ) := by
  let L := kernelComp ν k (kernelAdjoint k)
  let e₁ := MeasurableEquiv.funUnique (Fin 1) X
  have he := measurePreserving_funUnique (α := Fin 1) μ
  have hg (q : Fin 1 → X) : (∏ i, L (q i, q (cycleNext i))) = L (e₁ q, e₁ q) := by
    rw [Fintype.prod_unique]
    rfl
  obtain ⟨hi, hd⟩ := gram_diagonal hk
  dsimp only
  change Integrable (fun q : Fin 1 → X => ∏ i, L (q i, q (cycleNext i))) _ ∧
    _ = ∫ q : Fin 1 → X, ∏ i, L (q i, q (cycleNext i)) ∂Measure.pi (fun _ => μ)
  rw [show (fun q : Fin 1 → X => ∏ i, L (q i, q (cycleNext i))) =
    (fun x => L (x, x)) ∘ e₁ from funext hg]
  exact ⟨(he.integrable_comp_emb e₁.measurableEmbedding).mpr hi,
    (trace_gram_one hk hA e).trans (hd.symm.trans (he.integral_comp' (fun x => L (x, x))).symm)⟩

theorem HSGramCycle.proof : HSGramCycle.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA
  dsimp only
  intro ι e m hm
  by_cases h : m = 1
  · subst m
    simpa only [pow_one] using gram_cycle_one hk hA e
  · obtain ⟨hL, hK⟩ := HSGramKernel.proof X Y μ ν k hk A hA
    obtain ⟨hi, _, ht⟩ := HSKernelCycle.proof X μ _ hL _ hK ι e m (by omega)
    exact ⟨hi, ht⟩

end SigmaModel.Bg
