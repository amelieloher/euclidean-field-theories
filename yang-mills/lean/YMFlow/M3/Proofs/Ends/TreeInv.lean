module

public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Graphs.PD1
public import YMFlow.Lib.Misc.Misc29
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Taylor.Taylor26

/-!
# l.ends, helper: an exponentially decaying inverse on the free links of `ℤ⁴`

`exists_invExpZ`: a real kernel `H` on the free coordinates which is invariant under the coarse translations, decays
exponentially and has an invertible symbol at every momentum has a real inverse with an exponentially decaying kernel
(`IsInvExpZ`). With `H` the second derivative at the flat field in the tree gauge this is the `G0` (`IsTreeInv0`) over
which x.graphs and l.fieldenergy quantify. The three properties of `H` are hypotheses here.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Graphs YMFlow.Lib.Misc

variable {N b : ℕ}

/-- The kernel on the cells (coefficient of `t⁰`) of a kernel on the free coordinates. -/
@[expose] def cellKer (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) : TKernel (FreeIdx b N) (FreeIdx b N) := fun n y y' a a' =>
  if n = 0 then H (freeOf b y a) (freeOf b y' a') else 0

/-- A kernel on the free coordinates is a kernel of the cells. -/
private theorem cellKer_toC (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (y y' : Pt ℤ) (a a' : FreeIdx b N) :
    ((H (freeOf b y a) (freeOf b y' a') : ℝ) : ℂ) = (cellKer H).toC 0 y y' a a' := rfl

/-- The hypotheses of the Neumann series for the kernel on the cells. -/
private theorem invHyp_cellKer {H : FreeLinkZ b N → FreeLinkZ b N → ℝ}
    (hTI : ∀ (y z : Pt ℤ) (a a' : FreeIdx b N), H (freeOf b y a) (freeOf b (y + z) a') =
      H (freeOf b 0 a) (freeOf b z a'))
    (hdec : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (z : Pt ℤ) (a a' : FreeIdx b N),
      |H (freeOf b 0 a) (freeOf b z a')| ≤ C * Real.exp (-(c * pdist z 0)))
    (hu : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => (cellKer H).toC 0 0 z) k)) :
    InvHyp (cellKer H).toC := by
  have ti : TI ((cellKer H).toC 0) := fun y z => by
    refine Matrix.ext fun a a' => ?_
    rw [← cellKer_toC, ← cellKer_toC, hTI]
  have ed : YMFlow.Lib.Series.ED fun z => (cellKer H).toC 0 0 z := by
    obtain ⟨c, C, hc, hC, hb⟩ := hdec
    refine ⟨c, C, hc, hC, fun z a a' => ?_⟩
    have e : ‖(cellKer H).toC 0 0 z a a'‖ = |H (freeOf b 0 a) (freeOf b z a')| := by
      rw [← cellKer_toC, Complex.norm_real, Real.norm_eq_abs]
    exact e.le.trans (hb z a a')
  refine ⟨ti, ed, hu, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; exact KB_of_TI ti ed
  · refine ⟨1, 0, 0, one_pos, le_rfl, fun y y' i j => ?_⟩
    have : (cellKer H).toC n y y' i j = 0 := by
      change (((if n = 0 then H (freeOf b y i) (freeOf b y' j) else 0 : ℝ)) : ℂ) = 0
      rw [if_neg hn, Complex.ofReal_zero]
    rw [this]; simp

/-- Sums over the free coordinates of a complex function, through the cells. -/
private theorem summable_free (hb : 0 < b) {g : FreeLinkZ b N → ℂ}
    (hg : ∀ a : FreeIdx b N, Summable fun y => g (freeOf b y a)) : Summable g := by
  rw [← (freeEquiv (N := N) b hb).summable_iff, ← (Equiv.prodComm _ _).summable_iff]
  refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun a => ?_, ?_⟩)
  · exact (hg a).norm
  · exact (hasSum_fintype _).summable

/-- The product of two kernels on the free coordinates, through the cells. -/
private theorem prod_free (hb : 0 < b) {A B : FreeLinkZ b N → FreeLinkZ b N → ℂ}
    {O M : KernelC (FreeIdx b N) (FreeIdx b N)} (hO : KB O) (hM : KB M)
    (hA : ∀ y y' a a', A (freeOf b y a) (freeOf b y' a') = O y y' a a')
    (hB : ∀ y y' a a', B (freeOf b y a) (freeOf b y' a') = M y y' a a') (h1 : O.comp M = idK)
    (p p'' : FreeLinkZ b N) :
    (Summable fun p' => A p p' * B p' p'') ∧ ∑' p', A p p' * B p' p'' = if p = p'' then 1 else 0 := by
  obtain ⟨⟨y, a⟩, rfl⟩ := (freeEquiv (N := N) b hb).surjective p
  obtain ⟨⟨y'', a''⟩, rfl⟩ := (freeEquiv (N := N) b hb).surjective p''
  simp only [freeEquiv_apply]
  have hs : ∀ a', Summable fun u => O y u a a' * M u y'' a' a'' := fun a' => comp_summable hO hM y y'' a a' a''
  have hS : Summable fun p' => A (freeOf b y a) p' * B p' (freeOf b y'' a'') :=
    summable_free hb fun a' => by simpa only [hA, hB] using hs a'
  refine ⟨hS, ?_⟩
  rw [tsum_free hb hS]
  simp only [hA, hB]
  refine (comp_apply hO hM y y'' a a'').symm.trans ?_
  rw [h1]
  by_cases hy : y = y''
  · subst hy
    by_cases ha : a = a''
    · subst ha; simp [idK]
    · have : freeOf b y a ≠ freeOf b y a'' := fun h => ha ((freeOf_inj hb).1 h).2
      simp [idK, ha, this]
  · have : freeOf b y a ≠ freeOf b y'' a'' := fun h => hy ((freeOf_inj hb).1 h).1
    simp [idK, hy, this]

/-- The inverse on the free coordinates, read off the cells. -/
private def invFree (hb : 0 < b) (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (p p' : FreeLinkZ b N) : ℝ :=
  TKernel.inv (cellKer H) 0 ((freeEquiv (N := N) b hb).symm p).1 ((freeEquiv (N := N) b hb).symm p').1
    ((freeEquiv (N := N) b hb).symm p).2 ((freeEquiv (N := N) b hb).symm p').2

private theorem invFree_eq (hb : 0 < b) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} (h : InvHyp (cellKer H).toC)
    (y y' : Pt ℤ) (a a' : FreeIdx b N) :
    ((invFree hb H (freeOf b y a) (freeOf b y' a') : ℝ) : ℂ) = KernelC.invTI ((cellKer H).toC 0) y y' a a' := by
  have he : ∀ y a, (freeEquiv (N := N) b hb).symm (freeOf b y a) = (y, a) := fun y a =>
    (freeEquiv (N := N) b hb).symm_apply_apply (y, a)
  have h2 : (TKernel.inv (cellKer H)).toC 0 y y' a a' = TKernelC.inv (cellKer H).toC 0 y y' a a' := by
    rw [inv_real h]
  rw [inv_0] at h2
  rw [← h2]
  unfold invFree
  rw [he, he]
  rfl

private theorem invFree_decay (hb : 0 < b) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} (h : InvHyp (cellKer H).toC) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ p p', ‖((invFree hb H p p' : ℝ) : ℂ)‖ ≤
      C₀ * Real.exp (-(c₀ * pdist p.1.1.1 p'.1.1.1)) := by
  obtain ⟨c, C, hc, hC, hd⟩ := ed_icoef h.ed h.unit
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨c / b, C * Real.exp c, by positivity, fun p p' => ?_⟩
  obtain ⟨⟨y, a⟩, rfl⟩ := (freeEquiv (N := N) b hb).surjective p
  obtain ⟨⟨y', a'⟩, rfl⟩ := (freeEquiv (N := N) b hb).surjective p'
  simp only [freeEquiv_apply]
  rw [invFree_eq hb h, invTI_apply, mul_assoc, ← Real.exp_add]
  refine (hd _ a a').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have h3 := YMFlow.Lib.Taylor.pdist_le_cell b hb (freeOf b y a).1.1.1 (freeOf b y' a').1.1.1
  rw [cellZ_freeOf b hb, cellZ_freeOf b hb, YMFlow.Lib.Series.pdist_eq_sub y y'] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hc hbR).le
  have h5 : c / b * (b * (pdist (y' - y) 0 : ℝ) + b) = c * pdist (y' - y) 0 + c := by field_simp
  rw [h5] at h4
  linarith

/-- **An exponentially decaying inverse on the free links**: for a kernel invariant under the coarse translations, with
exponential decay and an invertible symbol at every momentum. -/
theorem exists_invExpZ (hb : 0 < b) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ}
    (hTI : ∀ (y z : Pt ℤ) (a a' : FreeIdx b N), H (freeOf b y a) (freeOf b (y + z) a') =
      H (freeOf b 0 a) (freeOf b z a'))
    (hdec : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (z : Pt ℤ) (a a' : FreeIdx b N),
      |H (freeOf b 0 a) (freeOf b z a')| ≤ C * Real.exp (-(c * pdist z 0)))
    (hu : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => (cellKer H).toC 0 0 z) k)) :
    ∃ G : FreeLinkZ b N → FreeLinkZ b N → ℝ,
      IsInvExpZ (fun p p' => ((H p p' : ℝ) : ℂ)) (fun p p' => ((G p p' : ℝ) : ℂ)) := by
  have h := invHyp_cellKer hTI hdec hu
  have hl := prod_free hb (A := fun p p' => ((H p p' : ℝ) : ℂ)) (B := fun p p' => ((invFree hb H p p' : ℝ) : ℂ))
    (h.kb 0) h.kbM (cellKer_toC H) (invFree_eq hb h) h.comp_eq.1
  have hr := prod_free hb (A := fun p p' => ((invFree hb H p p' : ℝ) : ℂ)) (B := fun p p' => ((H p p' : ℝ) : ℂ))
    h.kbM (h.kb 0) (invFree_eq hb h) (cellKer_toC H) h.comp_eq.2
  exact ⟨invFree hb H, invFree_decay hb h, fun p q => (hl p q).1, fun p q => (hr p q).1,
    fun p q => (hl p q).2, fun p q => (hr p q).2⟩

end YMFlow.M3.Proofs.Ends
