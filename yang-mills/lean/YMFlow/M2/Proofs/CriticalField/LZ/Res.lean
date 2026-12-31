module

public import YMFlow.M2.Proofs.CriticalField.LZ.IsR
public import YMFlow.Lib.Graphs.PD1

/-!
# l.criticalfield, helper: the expansion of the resolvent is `TKernel.resolvent`

`toKC k` reads a kernel on the free links as a complex kernel on the coarse lattice (`k(by + r, i; α)` at
`(y, (r, i, α))`). Products `kc` become `KernelC.comp` (`toKC_kc`, the sums over the free links are the sums over
`y'` and the finite sums over the cell coordinates). So if `r`, `k₁`, `k₂` read `invTI (z - 𝒪)₀`, `𝒪₁`, `𝒪₂`,
then `PK r k₁ k₂ n` reads the coefficient `n` of `(z - 𝒪)⁻¹` (`TKernelC.inv`; `toKC_PK`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N b : ℕ}

/-- A kernel on the free links as a complex kernel on the coarse lattice. -/
def toKC (k : FreeLinkZ b N → FreeLinkZ b N → ℂ) : KernelC (FreeIdx b N) (FreeIdx b N) :=
  fun y y' a a' => k (Lib.Graphs.freeOf b y a) (Lib.Graphs.freeOf b y' a')

theorem toKC_kc (hb : 0 < b) {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ}
    (hs : ∀ p q, Summable fun a => ‖k p a * k' a q‖) : toKC (kc k k') = (toKC k).comp (toKC k') := by
  have hent : ∀ (y y'' : Pt ℤ) (a a'' : FreeIdx b N), Summable fun y' : Pt ℤ =>
      (toKC k y y' * toKC k' y' y'' : Matrix (FreeIdx b N) (FreeIdx b N) ℂ) a a'' := by
    intro y y'' a a''
    have h1 := (Lib.Graphs.summable_free_iff hb (fun p => norm_nonneg _)).1 (hs (Lib.Graphs.freeOf b y a) (Lib.Graphs.freeOf b y'' a''))
    refine Summable.of_norm_bounded h1 fun y' => ?_
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rfl
  funext y y''
  refine Matrix.ext fun a a'' => ?_
  set M : Pt ℤ → FreeIdx b N → FreeIdx b N → ℂ := fun y' => toKC k y y' * toKC k' y' y'' with hMdef
  have hM : Summable M := Pi.summable.2 fun a => Pi.summable.2 fun a'' => hent y y'' a a''
  have hMa : Summable fun y' => M y' a := Pi.summable.2 fun a'' => hent y y'' a a''
  have e1 : (∑' y', M y') a a'' = ∑' y', M y' a a'' := by
    rw [tsum_apply hM, tsum_apply hMa]
  change toKC (kc k k') y y'' a a'' = (∑' y', M y') a a''
  rw [e1, hMdef]
  simp only [toKC, kc]
  rw [Lib.Graphs.tsum_free hb (hs (Lib.Graphs.freeOf b y a) (Lib.Graphs.freeOf b y'' a'')).of_norm]
  rfl

/-- Exponential decay with some polynomial weight. -/
def WDE (k : FreeLinkZ b N → FreeLinkZ b N → ℂ) : Prop := ∃ (m : ℕ) (C c : ℝ), 0 < c ∧ WD k m C c

theorem WDE.kc (hb : 0 < b) {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ} (h : WDE k) (h' : WDE k') :
    WDE (kc k k') ∧ toKC (kc k k') = (toKC k).comp (toKC k') := by
  obtain ⟨m, C, c, hc, hk⟩ := h
  obtain ⟨m', C', c', hc', hk'⟩ := h'
  obtain ⟨S, -, hS⟩ := wd_kc (N := N) hb (m := m) (m' := m') hc hc'
  exact ⟨⟨_, _, _, by positivity, (hS hk hk').2⟩, toKC_kc hb (hS hk hk').1⟩

theorem toKC_add (k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ) : toKC (k + k') = toKC k + toKC k' := rfl

theorem comp_neg' {ι : Type} [Fintype ι] (A B : KernelC ι ι) : A.comp (-B) = -(A.comp B) := by
  funext y y''
  simp only [KernelC.comp, Pi.neg_apply, Matrix.mul_neg, tsum_neg]

theorem neg_comp' {ι : Type} [Fintype ι] (A B : KernelC ι ι) : (-A).comp B = -(A.comp B) := by
  funext y y''
  simp only [KernelC.comp, Pi.neg_apply, Matrix.neg_mul, tsum_neg]

theorem one_succ {ι : Type} [DecidableEq ι] (z : ℂ) (n : Fin 3) (hn : n ≠ 0) :
    (z • TKernelC.one : TKernelC ι ι) n = 0 := by
  funext y y'
  simp [TKernelC.one, hn]

/-- **The expansion of the resolvent is `TKernel.resolvent`.** -/
theorem toKC_PK (hb : 0 < b) {O : TKernel (FreeIdx b N) (FreeIdx b N)} {z : ℂ}
    {r k1 k2 : FreeLinkZ b N → FreeLinkZ b N → ℂ}
    (hr : toKC r = KernelC.invTI ((z • TKernelC.one - O.toC : TKernelC (FreeIdx b N) (FreeIdx b N)) 0))
    (h1 : toKC k1 = O.toC 1) (h2 : toKC k2 = O.toC 2) (hrW : WDE r) (h1W : WDE k1) (h2W : WDE k2) (n : Fin 3) :
    toKC (PK r k1 k2 n) = O.resolvent z n := by
  have P1 : (z • TKernelC.one - O.toC : TKernelC (FreeIdx b N) (FreeIdx b N)) 1 = -(O.toC 1) := by
    rw [Pi.sub_apply, one_succ z 1 (by decide), zero_sub]
  have P2 : (z • TKernelC.one - O.toC : TKernelC (FreeIdx b N) (FreeIdx b N)) 2 = -(O.toC 2) := by
    rw [Pi.sub_apply, one_succ z 2 (by decide), zero_sub]
  have a1 := h1W.kc hb hrW
  have a2 := h2W.kc hb hrW
  have b1 := hrW.kc hb a1.1
  have b2 := hrW.kc hb a2.1
  have c1 := h1W.kc hb b1.1
  have d1 := hrW.kc hb c1.1
  unfold TKernel.resolvent TKernelC.inv
  fin_cases n
  · simp only [PK, Fin.zero_eta, Matrix.cons_val_zero]
    exact hr
  · simp only [PK, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [P1, b1.2, a1.2, hr, h1, neg_comp', comp_neg', neg_neg]
  · simp only [PK, Fin.reduceFinMk, Matrix.cons_val]
    rw [P1, P2, toKC_add, b2.2, a2.2, d1.2, c1.2, b1.2, a1.2, hr, h1, h2]
    simp only [neg_comp', comp_neg', neg_neg, sub_neg_eq_add]
    exact add_comm _ _

end YMFlow.M2.Proofs.CriticalField
