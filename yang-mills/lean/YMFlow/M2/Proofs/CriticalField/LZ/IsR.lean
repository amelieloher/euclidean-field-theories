module

public import YMFlow.M2.Proofs.CriticalField.LZ.Inv
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.PD1
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series05

/-!
# l.criticalfield, helper: the Fourier inverse as a resolvent kernel on the free coordinates

`isRes_free`: if `z - H` is `T(y' - y)` on the free coordinates, `T` decaying with an invertible symbol, and the
Fourier inverse `icoef (sym T)` decays, then `rFree T`, the Fourier inverse read on the free coordinates, is the
resolvent kernel of `H` at `z` (`IsRes`): the sums over the free coordinates are convolutions (`tsum_conv`), and
`conv_icoef`, `icoef_conv` (`LZ/Fou`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N b : ℕ}

/-- The Fourier inverse on the free coordinates. -/
def rFree (hb : 0 < b) (T : Pt ℤ → Matrix (FreeIdx b N) (FreeIdx b N) ℂ) (p q : FreeLinkZ b N) : ℂ :=
  Lib.Misc.icoef (Lib.Series.sym T) (((Lib.Graphs.freeEquiv b hb).symm q).1 - ((Lib.Graphs.freeEquiv b hb).symm p).1) ((Lib.Graphs.freeEquiv b hb).symm p).2
    ((Lib.Graphs.freeEquiv b hb).symm q).2

theorem rFree_freeOf (hb : 0 < b) (T : Pt ℤ → Matrix (FreeIdx b N) (FreeIdx b N) ℂ) (y y' : Pt ℤ)
    (a a' : FreeIdx b N) : rFree hb T (Lib.Graphs.freeOf b y a) (Lib.Graphs.freeOf b y' a') = Lib.Misc.icoef (Lib.Series.sym T) (y' - y) a a' := by
  unfold rFree
  rw [← Lib.Graphs.freeEquiv_apply b hb (y, a), ← Lib.Graphs.freeEquiv_apply b hb (y', a'), Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- Sums over the free coordinates of translation invariant terms. -/
theorem tsum_conv (hb : 0 < b) {g : FreeLinkZ b N → ℂ} {F : FreeIdx b N → Pt ℤ → ℂ} (y : Pt ℤ)
    (hgF : ∀ y'' a'', g (Lib.Graphs.freeOf b y'' a'') = F a'' (y'' - y)) (hF : ∀ a'', Summable fun u => ‖F a'' u‖) :
    ∑' p, g p = ∑ a'', ∑' u, F a'' u := by
  have hn : Summable fun p => ‖g p‖ := by
    rw [Lib.Graphs.summable_free_iff hb (fun p => norm_nonneg _)]
    simp_rw [hgF]
    exact summable_sum fun a'' _ => Lib.Gaussian.summable_shift (hF a'') y
  rw [Lib.Graphs.tsum_free hb hn.of_norm]
  simp_rw [hgF]
  rw [Summable.tsum_finsetSum fun a'' _ => (Lib.Gaussian.summable_shift (hF a'') y).of_norm]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  exact (Equiv.subRight y).tsum_eq (F a'')

theorem ite_free (hb : 0 < b) (y y' : Pt ℤ) (i j : FreeIdx b N) [Decidable (Lib.Graphs.freeOf b y i = Lib.Graphs.freeOf b y' j)] :
    (if y' - y = 0 then (1 : Matrix (FreeIdx b N) (FreeIdx b N) ℂ) else 0) i j =
      if Lib.Graphs.freeOf b y i = Lib.Graphs.freeOf b y' j then 1 else 0 := by
  by_cases h : y = y'
  · subst h
    by_cases hij : i = j
    · subst hij; simp
    · have : ¬ Lib.Graphs.freeOf b y i = Lib.Graphs.freeOf b y j := fun e => hij ((Lib.Graphs.freeOf_inj hb).1 e).2
      simp [hij, this]
  · have h1 : ¬ y' - y = 0 := fun e => h (sub_eq_zero.1 e).symm
    have h2 : ¬ Lib.Graphs.freeOf b y i = Lib.Graphs.freeOf b y' j := fun e => h ((Lib.Graphs.freeOf_inj hb).1 e).1
    simp [h1, h2]

/-- **The Fourier inverse is the resolvent kernel.** -/
theorem isRes_free (hb : 0 < b) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} {z : ℂ}
    {T : Pt ℤ → Matrix (FreeIdx b N) (FreeIdx b N) ℂ} (hT : Lib.Series.ED T) (hU : ∀ k, IsUnit (Lib.Series.sym T k))
    (hH : ∀ y y' a a', Lib.Resolvent.zH H z (Lib.Graphs.freeOf b y a) (Lib.Graphs.freeOf b y' a') = T (y' - y) a a')
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hdec : ∀ u i j, ‖Lib.Misc.icoef (Lib.Series.sym T) u i j‖ ≤ K * Real.exp (-(c * pdist u 0))) :
    Lib.Resolvent.IsRes H z (rFree hb T) := by
  obtain ⟨cT, CT, hcT, hCT, hTb⟩ := hT
  have hT' : Lib.Series.ED T := ⟨cT, CT, hcT, hCT, hTb⟩
  have hTb' : ∀ u i j, ‖T u i j‖ ≤ CT := fun u i j =>
    (hTb u i j).trans (mul_le_of_le_one_right hCT
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hcT.le (Nat.cast_nonneg _)))))
  have hIs : ∀ u : Pt ℤ, Summable fun _ : Unit => (0 : ℝ) := fun _ => summable_zero
  clear hIs
  have hdecS : ∀ i j, Summable fun u => ‖Lib.Misc.icoef (Lib.Series.sym T) u i j‖ := fun i j =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hdec u i j)
      (by simpa [neg_mul] using (Lib.Series.summable_decay c hc).mul_left K)
  refine ⟨⟨K * SdC b N c, ?_⟩, ?_, ?_⟩
  · have hk : Lib.Resolvent.KDec (dC b) (rFree hb T) K c := by
      intro p q
      obtain ⟨⟨y, a⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) b hb).surjective p
      obtain ⟨⟨y', a'⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) b hb).surjective q
      rw [Lib.Graphs.freeEquiv_apply, Lib.Graphs.freeEquiv_apply, rFree_freeOf]
      refine (hdec _ a a').trans (le_of_eq ?_)
      simp only [dC, Lib.Graphs.cellZ_freeOf b hb, Lib.LatticeSym.pdist_sub_zero, Lib.LatticeSym.pdist_comm' y' y]
    exact hk.rs (erows_dC hb) hK hc
  · intro p q
    obtain ⟨⟨y, i⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) b hb).surjective p
    obtain ⟨⟨y', j⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) b hb).surjective q
    rw [Lib.Graphs.freeEquiv_apply, Lib.Graphs.freeEquiv_apply]
    rw [tsum_conv hb (F := fun a'' u => T u i a'' * Lib.Misc.icoef (Lib.Series.sym T) (y' - y - u) a'' j) y]
    · rw [conv_icoef hT' hU (y' - y) i j]
      exact @ite_free N b hb y y' i j (Classical.propDecidable _)
    · intro y'' a''
      rw [hH, rFree_freeOf]
      simp only [sub_sub_sub_cancel_right]
    · intro a''
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
        ((hT'.summable' i a'').mul_right (K * 1))
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((hdec _ a'' j).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (Nat.cast_nonneg _)))) hK
  · intro p q
    obtain ⟨⟨y, i⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) b hb).surjective p
    obtain ⟨⟨y', j⟩, rfl⟩ := (Lib.Graphs.freeEquiv (N := N) b hb).surjective q
    rw [Lib.Graphs.freeEquiv_apply, Lib.Graphs.freeEquiv_apply]
    rw [tsum_conv hb (F := fun a'' u => Lib.Misc.icoef (Lib.Series.sym T) u i a'' * T (y' - y - u) a'' j) y]
    · rw [icoef_conv hT' hU (y' - y) i j]
      exact @ite_free N b hb y y' i j (Classical.propDecidable _)
    · intro y'' a''
      rw [hH, rFree_freeOf]
      simp only [sub_sub_sub_cancel_right]
    · intro a''
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) ((hdecS i a'').mul_right CT)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hTb' _ a'' j) (norm_nonneg _)

end YMFlow.M2.Proofs.CriticalField
