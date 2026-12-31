module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import SigmaModel.Proofs.Obs.Window.Budget

/-! Weighted kernel and quadratic bounds for the cut kinetic term in `LiftChart` (L3875). -/

public section

open scoped Matrix

namespace SigmaModel.LiftChartBounds

open ObsEnergy ObsFold ObsTorus

private theorem plane_conv_bound {κ : Lattice → ℝ} {a B : ℝ}
    (hs : Summable fun z => Real.exp (a * euclNorm z) * |κ z|)
    (hB : (∑' z, Real.exp (a * euclNorm z) * |κ z|) ≤ B) :
    KernelLe (fun x y => euclNorm (y - x)) a (convKer κ) B B := by
  constructor
  · intro x
    let e := Equiv.subRight x
    simpa only [convKer, Real.norm_eq_abs, Function.comp_def, e, Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hB)
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := by simp [e, sub_eq_add_neg]
    simpa only [convKer, Real.norm_eq_abs, Function.comp_def, he] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hB)

private theorem cut_sum_bound {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (σ : ℝ) :
    let f := fun z => Real.exp (F.rate * euclNorm z) * |spinActionKernel σ κ z|
    Summable f ∧ (∑' z, f z) ≤ 2 * max F.upper 0 := by
  classical
  intro f
  let S := (spinActionSites σ).erase 0
  have h0 : |spinActionKernel σ κ 0| ≤ F.upper := by
    simp only [spinActionKernel, ite_true, abs_neg]
    have hsum : |∑ z ∈ S, κ z| ≤ ∑ z ∈ S, |κ z| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S κ
    exact hsum.trans (by
      refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay S)
      exact le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg F.rate_pos.le (euclNorm_nonneg z))))
  have hS (z : Lattice) (hz : z ∈ S) : spinActionKernel σ κ z = κ z := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
    simp [spinActionKernel, hne, hm]
  have hf (z : Lattice) (hz : z ∉ insert 0 S) : f z = 0 := by
    have hne : z ≠ 0 := fun h => hz (h ▸ Finset.mem_insert_self _ _)
    have hm : z ∉ spinActionSites σ :=
      fun h => hz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, h⟩))
    simp [f, spinActionKernel, hne, hm]
  refine ⟨summable_of_ne_finset_zero hf, ?_⟩
  have hsum : ∑ z ∈ S, f z = ∑ z ∈ S, Real.exp (F.rate * euclNorm z) * |κ z| :=
    Finset.sum_congr rfl fun z hz => by simp only [f, hS z hz]
  rw [tsum_eq_sum hf, Finset.sum_insert (show 0 ∉ S from Finset.notMem_erase _ _), hsum]
  have hdiag : f 0 ≤ F.upper := by simpa [f, euclNorm] using h0
  linarith [hκ.decay S, le_max_left F.upper 0]

variable {G : Type} [AddCommGroup G]

theorem fold_conv_bound (T : Periods G) {κ : Lattice → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hs : Summable fun z => Real.exp (a * euclNorm z) * |κ z|)
    (hB : (∑' z, Real.exp (a * euclNorm z) * |κ z|) ≤ B) :
    KernelLe T.dist a (foldKernel T.lift T.proj (convKer κ)) B B := by
  let P := coarseSites T
  exact P.fold_bound P (d := fun x y => euclNorm (y - x)) ha
    (fun p x y => by change κ ((p.val + y) - (p.val + x)) = κ (y - x); simp)
    (fun x y => ObsTorus.dist_le T (map_sub T.proj y x)) (plane_conv_bound hs hB)

theorem cut_fold_bound (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (σ : ℝ) :
    KernelLe T.dist F.rate (foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)))
      (2 * max F.upper 0) (2 * max F.upper 0) :=
  let h := cut_sum_bound hκ σ
  fold_conv_bound T F.rate_pos.le h.1 h.2

theorem cut_fold_error (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (σ : ℝ) {B : ℝ}
    (hs : Summable fun z => |spinActionKernel σ κ z - κ z|)
    (hB : (∑' z, |spinActionKernel σ κ z - κ z|) ≤ B) :
    KernelLe T.dist 0
      (fun x y => foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
        foldKernel T.lift T.proj (convKer κ) x y) B B := by
  let P := coarseSites T
  have hcut : AbsBound (convKer (spinActionKernel σ κ)) :=
    let h := cut_sum_bound hκ σ
    AbsBound.of_weighted F.rate_pos.le (fun _ _ => euclNorm_nonneg _) (plane_conv_bound h.1 h.2)
  have hfull := conv_abs hκ
  have hf := P.fold_sub P hcut hfull
  change foldKernel T.lift T.proj (convKer (fun z => spinActionKernel σ κ z - κ z)) =
    (fun x y => foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
      foldKernel T.lift T.proj (convKer κ) x y) at hf
  rw [← hf]
  exact fold_conv_bound T le_rfl (by simpa using hs) (by simpa using hB)

theorem kernel_quad_le {I : Type} [Fintype I] {d : I → I → ℝ} {a B : ℝ}
    {M : Matrix I I ℝ} (hM : KernelLe d a M B B)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i j, 0 ≤ d i j) (ha : 0 ≤ a) (v : I → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ B * ∑ i, v i ^ 2 := by
  have h : ObsWindow.MatrixBudget d a M B := by
    constructor
    · intro i
      simpa only [tsum_fintype, Real.norm_eq_abs] using (hM.1 i).2
    · intro i
      simpa only [tsum_fintype, Real.norm_eq_abs, Matrix.transpose_apply, hs i] using (hM.2 i).2
  exact ObsWindow.abs_quad_le h ha hd v

end SigmaModel.LiftChartBounds
