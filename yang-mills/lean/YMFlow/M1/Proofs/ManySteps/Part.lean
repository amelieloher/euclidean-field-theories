module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import YMFlow.M1.Defs.Forms

/-!
# Partial application of a multilinear form

`partR F y = F(·, y)` for `F` of `k + r` arguments: the last `r` arguments are `y`; it is continuous
multilinear in `y` with values in the multilinear maps of the first `k` arguments.
-/

@[expose] public section

noncomputable section

open YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

/-- The normed space structure of `Lie N` with the module structure of the instance of `Lie N` (so that
the norm of a multilinear map with values in multilinear maps on `Lie N` is available). -/
instance liens : NormedSpace ℝ (Lie N) where
  toModule := inferInstance
  norm_smul_le := fun r x => (InnerProductSpace.toNormedSpace (𝕜 := ℝ) (E := Lie N)).norm_smul_le r x

/-- `F(x, y)` with the first `k` arguments `x` and the last `r` arguments `y`, as a multilinear map
of `y` with values in the multilinear maps of `x`. -/
def partR {k r : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => Lie N)
      (ContinuousMultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ) :=
  ContinuousMultilinearMap.currySum
    ((F.domDomCongr finSumFinEquiv.symm).domDomCongr (Equiv.sumComm (Fin k) (Fin r)))

theorem partR_apply {k r : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ)
    (y : Fin r → Lie N) (x : Fin k → Lie N) : partR F y x = F (Fin.append x y) := by
  unfold partR
  rw [ContinuousMultilinearMap.currySum_apply]
  simp only [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem norm_partR_le {k r : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) :
    ‖partR F‖ ≤ ‖F‖ := by
  unfold partR
  have h := (ContinuousMultilinearMap.currySumEquiv ℝ (Fin r) (Fin k) (Lie N) ℝ).norm_map
    ((F.domDomCongr finSumFinEquiv.symm).domDomCongr (Equiv.sumComm (Fin k) (Fin r)))
  have h2 : ‖(F.domDomCongr finSumFinEquiv.symm).domDomCongr (Equiv.sumComm (Fin k) (Fin r))‖ = ‖F‖ := by
    rw [ContinuousMultilinearMap.norm_domDomCongr, ContinuousMultilinearMap.norm_domDomCongr]
  exact (le_of_eq h).trans (le_of_eq h2)

theorem norm_partR_apply_le {k r : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) (y : Fin r → Lie N) :
    ‖partR F y‖ ≤ ‖F‖ * ∏ s, ‖y s‖ :=
  ((partR F).le_opNorm y).trans (by gcongr; exact norm_partR_le F)

theorem continuous_partR {k r : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) :
    Continuous fun y : Fin r → Lie N => partR F y := (partR F).cont

theorem partR_zero {k r : ℕ} :
    partR (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) = 0 := by
  ext y x
  simp [partR_apply]

/-- The evaluation at `x` as a continuous linear map of normed spaces. -/
def evalL {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) :
    ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (∏ i, ‖x i‖)
    (fun f => by rw [mul_comm]; exact f.le_opNorm x)

theorem evalL_apply {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E)
    (f : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ) : evalL x f = f x := rfl

theorem cmlm_tsum_apply {ι α E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ} (hf : Summable fun a => ‖f a‖)
    (x : ι → E) : (∑' a, f a) x = ∑' a, f a x := by
  have := (evalL x).map_tsum (Summable.of_norm hf)
  simpa only [evalL_apply] using this

end YMFlow.M1.ManySteps
