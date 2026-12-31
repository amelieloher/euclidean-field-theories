module

public import SigmaModel.Defs.Loc.Chords
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Uniform folded kernel bounds for `LocFreeMoment` (L3075 and L3083). -/

public section

namespace SigmaModel.LocFreeMoment

open ObsFold
open scoped Matrix

theorem fold_row_bound {U V U' V' : Type*} [Fintype V'] (K : U → V → ℝ)
    (lift : U' → U) (proj : V → V') (x : U') {B : ℝ}
    (hs : Summable fun y => ‖K (lift x) y‖) (hB : (∑' y, ‖K (lift x) y‖) ≤ B) :
    ∑ y, ‖foldKernel lift proj K x y‖ ≤ B := by
  let e := Equiv.sigmaFiberEquiv proj
  have he := e.summable_iff.mpr hs
  calc
    _ ≤ ∑ y : V', ∑' z : {z : V // proj z = y}, ‖K (lift x) z‖ :=
      Finset.sum_le_sum fun y _ => norm_tsum_le_tsum_norm (hs.subtype _)
    _ = ∑' y, ‖K (lift x) y‖ :=
      (tsum_fintype _).symm.trans (he.tsum_sigma.symm.trans
        (e.tsum_eq (fun y => ‖K (lift x) y‖)))
    _ ≤ _ := hB

theorem fold_column_bound {U V U' V' : Type*} (K : U → V → ℝ)
    (lift : U' → U) (proj : V → V') (x : U') (y : V') {B : ℝ}
    (hs : Summable fun z => ‖K (lift x) z‖) (hB : (∑' z, ‖K (lift x) z‖) ≤ B) :
    ‖foldKernel lift proj K x y‖ ≤ B := by
  have hf := hs.subtype (fun z => proj z = y)
  refine (norm_tsum_le_tsum_norm hf).trans ?_
  exact (hf.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun z _ => norm_nonneg (K (lift x) z)) (fun _ => le_rfl) hs).trans hB

theorem uniformKernelRows (hCov : Covariance.Stmt) (A : ℕ → ℝ) (F : FormClass)
    (g : StepGrid) (hg : g.IsRegular A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
      IsForm F κ → g.IsCovariance κ C → (∀ x y, C x y = C y x) ∧
      (∀ x, Summable (fun y => ‖C x y‖) ∧ (∑' y, ‖C x y‖) ≤ B) ∧
      (∀ x, Summable (fun Y => ‖g.pred C x Y‖) ∧ (∑' Y, ‖g.pred C x Y‖) ≤ B) := by
  obtain ⟨c, Cb, hc, hCb, h⟩ := hCov A F g.side
  let r := max Cb 0
  let a := max (A 0) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hr : 0 ≤ r := le_max_right _ _
  refine ⟨max r (r * a), hr.trans (le_max_left _ _), ?_⟩
  intro κ C hκ hC
  obtain ⟨_, C', _, hunique, hdecay, hsym, _⟩ := h g hg rfl κ hκ
  have he := hunique C hC
  have hd : KernelLe (fun x y => euclNorm (x - y)) c C Cb Cb := he ▸ hdecay
  refine ⟨he ▸ hsym, ?_⟩
  have bound (f w : Lattice → ℝ) (hw : ∀ x, 0 ≤ w x)
      (hf : Summable (fun x => Real.exp (c * w x) * ‖f x‖) ∧
        (∑' x, Real.exp (c * w x) * ‖f x‖) ≤ Cb) :
      Summable (fun x => ‖f x‖) ∧ (∑' x, ‖f x‖) ≤ r := by
    have hm (x : Lattice) : ‖f x‖ ≤ Real.exp (c * w x) * ‖f x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc.le (hw x)))
    have hs := hf.1.of_nonneg_of_le (fun x => norm_nonneg (f x)) hm
    exact ⟨hs, (hs.tsum_le_tsum hm hf.1).trans (hf.2.trans (le_max_left _ _))⟩
  have hrow (x : Lattice) := bound (C x) (fun y => euclNorm (x - y))
    (fun _ => Real.sqrt_nonneg _) (hd.1 x)
  have hcol (y : Lattice) := bound (fun x => C x y) (fun x => euclNorm (x - y))
    (fun _ => Real.sqrt_nonneg _) (hd.2 y)
  have hCabs : KernelLe (fun _ _ => 0) 0 C r r := by
    simpa [Bg.KernelBound] using And.intro hrow hcol
  have hQabs : KernelLe (fun _ _ => 0) 0 (kerT g.avg) a a := by
    have hQrow (Y : Lattice) : (∑' x, ‖g.avg Y x‖) ≤ a := by
      let e : Lattice ≃ Lattice := Equiv.subRight (g.mat *ᵥ Y)
      have hsum : ∑' k, ‖g.weight k‖ ≤ a := by
        rw [tsum_eq_sum (s := g.block)]
        · exact (by simpa [latticeDiff, Real.norm_eq_abs] using hg.diff_le [] g.block :
            ∑ k ∈ g.block, ‖g.weight k‖ ≤ A 0).trans (le_max_left _ _)
        · intro k hk
          have hn : g.index k ≠ 0 := fun h => hk ((mem_block hg.lawful k).mpr h)
          simp [StepGrid.weight, StepGrid.rawWeight, hn]
      exact (e.tsum_eq (fun k => ‖g.weight k‖)).le.trans hsum
    have hQcol (x : Lattice) : (∑' Y, ‖g.avg Y x‖) ≤ a := by
      rw [tsum_eq_single (g.index x)]
      · exact (((avg_abs hg).row (g.index x)).le_tsum x (fun _ _ => norm_nonneg _)).trans
          (hQrow (g.index x))
      · exact fun Y hY => by rw [avg_eq_zero_of_index_ne hg.lawful hY.symm, norm_zero]
    simpa [Bg.KernelBound, kerT] using And.intro
      (fun x => ⟨(avg_abs hg).col x, hQcol x⟩) (fun Y => ⟨(avg_abs hg).row Y, hQrow Y⟩)
  have hp := (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 C (kerT g.avg) r r a a
    le_rfl hr hr ha ha (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp) hCabs hQabs).2.1
  have hp' : ∀ x, Summable (fun y => ‖kerMul C (kerT g.avg) x y‖) ∧
      (∑' y, ‖kerMul C (kerT g.avg) x y‖) ≤ r * a := by
    simpa only [kerMul, zero_mul, Real.exp_zero, one_mul] using hp
  rw [← pred_eq hg.lawful] at hp'
  exact ⟨fun x => ⟨(hrow x).1, (hrow x).2.trans (le_max_left _ _)⟩,
    fun x => ⟨(hp' x).1, (hp' x).2.trans (le_max_right _ _)⟩⟩

end SigmaModel.LocFreeMoment
