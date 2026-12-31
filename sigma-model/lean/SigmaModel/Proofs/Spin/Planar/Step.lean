module

public import SigmaModel.Proofs.Spin.Planar.Algebra
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# The planar square completion

The normal equations implement the independent covariance and prediction terms
of L899–L904 and L3789–L3792 on bounded lattice fields.
-/

public section

namespace SigmaModel.SpinPlanar

open Filter ObsFold
open scoped Matrix

noncomputable section

theorem pred_abs {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hc : g.IsCovariance κ C) : AbsBound (g.pred C) := by
  rw [pred_eq hg.lawful]
  exact ((cov_abs hc).mul (avg_abs hg).transpose).2

private theorem avg_one {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    fieldAction g.avg (fun _ => 1) = fun _ => 1 := by
  classical
  funext Y
  rw [fieldAction, ← (Equiv.addLeft (g.mat *ᵥ Y)).tsum_eq]
  change (∑' y, (g.weight (g.mat *ᵥ Y + y - g.mat *ᵥ Y) : ℂ) * 1) = 1
  simp only [add_sub_cancel_left, mul_one, ← Complex.ofReal_tsum]
  rw [tsum_eq_sum (s := g.block), FreeStep.weight_sum hg, Complex.ofReal_one]
  intro y hy
  have hn : g.index y ≠ 0 := fun h => hy ((ObsFold.mem_block hg.lawful y).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hn]

private theorem form_one {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    fieldAction (convKer κ) (fun _ => 1) = fun _ => 0 := by
  have h := hκ.elliptic 0 (fun _ => by simp [Real.pi_pos.le])
  have hk : formSymbol κ 0 = 0 := by
    simp only [latticeSymbol, Pi.zero_apply, Real.cos_zero, mul_one, sub_self,
      Finset.sum_const_zero, mul_zero] at h
    exact le_antisymm h.2 h.1
  funext x
  rw [fieldAction, ← (Equiv.addLeft x).tsum_eq]
  change (∑' y, (κ (x + y - x) : ℂ) * 1) = 0
  simp only [add_sub_cancel_left, mul_one, ← Complex.ofReal_tsum]
  have he : (∑' y, κ y) = 0 := by simpa [formSymbol] using hk
  rw [he, Complex.ofReal_zero]

theorem pred_mass {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C) (x : Lattice) :
    (∑' y, g.pred C x y) = 1 := by
  let one : Lattice → ℂ := fun _ => 1
  have h1 : FieldBounded one := ⟨1, zero_le_one, by simp [one]⟩
  have hQ := avg_abs hg
  have hP := pred_abs hg hc
  have hC := cov_abs hc
  have hH := precision_abs hg hκ
  have hR := (hQ.transpose.mul hQ).2
  have hn := NormalEquations.proof A F g hg κ C hκ hc
  have he : fieldAction (g.precision κ) one = fieldAction (kerT g.avg) one := by
    rw [precision_eq hg.lawful, fieldAction_kernel_add (conv_abs hκ) hR h1,
      fieldAction_comp hQ.transpose hQ h1, avg_one hg, form_one hκ]
    exact zero_add _
  have hp : fieldAction (g.pred C) one = one := calc
    _ = fieldAction C (fieldAction (kerT g.avg) one) := by
      rw [hn.2.2.2.2, fieldAction_comp hC hQ.transpose h1]
    _ = fieldAction C (fieldAction (g.precision κ) one) := by rw [he]
    _ = one := by rw [← fieldAction_comp hC hH h1, hc.left, fieldAction_one]
  have hx := congrFun hp x
  have hr : (∑' y, g.pred C x y) = 1 := by
    apply Complex.ofReal_injective
    simpa only [fieldAction, one, mul_one, Complex.ofReal_tsum, Complex.ofReal_one] using hx
  exact hr

theorem reconstruct_step {g : StepGrid} {A : ℕ → ℝ} {F F' : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C)
    (hnext : IsForm F' (g.nextForm C)) {u v : Lattice → ℂ}
    (hu : FieldBounded u) (hv : FieldBounded v)
    (hs : fieldAction (convKer (g.nextForm C)) v = rowAction u (g.pred C)) :
    fieldAction (convKer κ) (fieldAction C u + fieldAction (g.pred C) v) = u := by
  let K := convKer κ
  let Q := g.avg
  let P := g.pred C
  let K' := convKer (g.nextForm C)
  have hK := conv_abs hκ
  have hK' := conv_abs hnext
  have hP := pred_abs hg hc
  have hC := cov_abs hc
  have hQ := avg_abs hg
  have hR := (hQ.transpose.mul hQ).2
  have hn := NormalEquations.proof A F g hg κ C hκ hc
  have hpt : kerT P = kerMul Q C := by
    rw [show P = kerMul C (kerT Q) from hn.2.2.2.2, kerT_mul, covariance_transpose hg hκ hc]
    rfl
  have h₁ : fieldAction (g.precision κ) (fieldAction C u) = u := by
    rw [← fieldAction_comp (precision_abs hg hκ) hC hu, hc.right, fieldAction_one]
  have h₂ : fieldAction (kerT Q) (rowAction u P) =
      fieldAction (kerMul (kerT Q) Q) (fieldAction C u) := by
    rw [rowAction, hpt, fieldAction_comp hQ hC hu,
      fieldAction_comp hQ.transpose hQ (fieldAction_bounded hC hu)]
  have h₃ : fieldAction K (fieldAction P v) = fieldAction (kerT Q) (rowAction u P) := by
    rw [← fieldAction_comp hK hP hv, hn.1, fieldAction_comp hQ.transpose hK' hv, hs]
  rw [precision_eq hg.lawful, fieldAction_kernel_add hK hR (fieldAction_bounded hC hu),
    ← h₂, ← h₃] at h₁
  rw [fieldAction_add hK (fieldAction_bounded hC hu) (fieldAction_bounded hP hv)]
  exact h₁

end

end SigmaModel.SpinPlanar
