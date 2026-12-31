module

public import SigmaModel.Proofs.Lift.Preliminary.Arrays
public import SigmaModel.Proofs.Lift.Preliminary.Predictions

/-! Duhamel expansion (L4253–L4255) and the square-function gradient bound (L4262). -/

@[expose] public section

namespace SigmaModel.LiftPreliminary

open MeasureTheory
open scoped Matrix ENNReal
open Bg.MixedNorm (squareNorm)

noncomputable section

variable {X : TorusChain} {Ω E : Type} [AddCommGroup E] [Module ℝ E]

/-- The one-step free prediction on sitewise vectors. -/
def onePred (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ) :
    Matrix (X.Grp i) (X.Grp (i+1)) ℝ :=
  Matrix.of (foldKernel (X.per i).lift (X.per (i+1)).proj ((g i).pred (C i)))

/-- Difference between a field and the free prediction of its next level. -/
def errorArray (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (f : ∀ j, X.Grp j → Ω → E) (j : ℕ) : X.Grp j → Ω → E :=
  f j - liftKernelAct (onePred g C j) (f (j+1))

/-- Iterating the one-step differences expresses a field as a free prediction
and a sum of propagated differences. -/
theorem duhamel {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℕ → ℝ} {F : FormClass}
    (hg : ∀ j, (g j).IsRegular A) (hκ : ∀ j, IsForm F (κ j))
    (ht : IsFreeTower g κ C) (f : ∀ j, X.Grp j → Ω → E) (i m : ℕ)
    (hX : X.IsCompatible g (i + m)) :
    f i = liftKernelAct (X.liftPred g C i m) (f (i + m)) +
      ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (errorArray g C f (i+j)) := by
  induction m with
  | zero =>
    simp only [pred_zero, kernelAct_one, Finset.range_zero, Finset.sum_empty, add_zero]
    rfl
  | succ m ih =>
    have h' : X.IsCompatible g (i + m) := fun j hj => hX j (by omega)
    have he : f (i+m) =
        liftKernelAct (onePred g C (i+m)) (f (i+(m+1))) + errorArray g C f (i+m) := by
      unfold errorArray
      let v := liftKernelAct (onePred g C (i+m)) (f ((i+m)+1))
      change f (i+m) = v + (f (i+m) - v)
      rw [add_comm v, sub_add_cancel]
    calc
      f i = _ := ih h'
      _ = _ := by
        rw [he]
        rw [kernelAct_add (X.liftPred g C i m)
          (liftKernelAct (onePred g C (i+m)) (f (i+(m+1))))
          (errorArray g C f (i+m))]
        rw [← liftKernelAct_mul, Finset.sum_range_succ]
        rw [pred_succ hg hκ ht i m (hX (i+m) (by omega))]
        unfold onePred
        abel

end

section Norm

variable {X : TorusChain} {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [MeasurableSpace Ω] [InnerProductSpace ℝ E] in
/-- The spatial gradient is additive. -/
theorem grad_add {G : Type} [AddCommGroup G] (step : Fin 2 → G)
    (f h : G → Ω → E) : liftSpatialGrad step (f + h) =
      liftSpatialGrad step f + liftSpatialGrad step h := by
  funext e q
  simp only [liftSpatialGrad, Pi.add_apply]
  abel

/-- Apply the square function to the errors, padded by zero at the top level,
and bound the free term by its gradient prediction bound. -/
theorem duhamel_norm {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (f : ∀ j, X.Grp j → Ω → E) (μ : Measure Ω) {p : ℝ} (hp : 2 ≤ p)
    (i m : ℕ) {B₁ B₂ : ℝ}
    (hD : f i = liftKernelAct (X.liftPred g C i m) (f (i+m)) +
      ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (errorArray g C f (i+j)))
    (hpred : ∀ e, MemLp (liftSpatialGrad (X.per i).step
        (liftKernelAct (X.liftPred g C i m) (f (i+m))) e) (ENNReal.ofReal p) μ)
    (hpredB : squareNorm μ p (liftSpatialGrad (X.per i).step
        (liftKernelAct (X.liftPred g C i m) (f (i+m)))) ≤
          B₁ * squareNorm μ p (liftSpatialGrad (X.per (i+m)).step (f (i+m))))
    (hsum : ∀ (v : ∀ j, X.Grp (i+j) → Ω → E),
      (∀ j ≤ m, ∀ y, MemLp (v j y) (ENNReal.ofReal p) μ) →
      let u := fun x q => ∑ j ∈ Finset.range (m+1),
        liftKernelAct (X.liftPred g C i j) (v j) x q
      let du := liftSpatialGrad (X.per i).step u
      (∀ e, MemLp (du e) (ENNReal.ofReal p) μ) ∧
      squareNorm μ p du ^ 2 ≤ B₂ * ∑ j ∈ Finset.range (m+1), squareNorm μ p (v j) ^ 2)
    (herr : ∀ j < m, ∀ y, MemLp (errorArray g C f (i+j) y) (ENNReal.ofReal p) μ) :
    squareNorm μ p (liftSpatialGrad (X.per i).step (f i)) ^ 2 ≤
      2 * B₁^2 * squareNorm μ p (liftSpatialGrad (X.per (i+m)).step (f (i+m))) ^ 2 +
      2 * B₂ * ∑ j ∈ Finset.range m, squareNorm μ p (errorArray g C f (i+j)) ^ 2 := by
  classical
  let v (j : ℕ) : X.Grp (i+j) → Ω → E :=
    if j < m then errorArray g C f (i+j) else 0
  have hv (j : ℕ) (hj : j ≤ m) (y : X.Grp (i+j)) :
      MemLp (v j y) (ENNReal.ofReal p) μ := by
    by_cases h : j < m
    · simpa only [v, ite_eq_left h] using herr j h y
    · simp [v, h]
  obtain ⟨hmem, hb⟩ := hsum v hv
  let z := ∑ j ∈ Finset.range m,
    liftKernelAct (X.liftPred g C i j) (errorArray g C f (i+j))
  have hz : (fun x q => ∑ j ∈ Finset.range (m+1),
      liftKernelAct (X.liftPred g C i j) (v j) x q) = z := by
    funext x q
    rw [Finset.sum_range_succ]
    simp only [v, lt_self_iff_false, ite_false, liftKernelAct, Pi.zero_apply, smul_zero,
      Finset.sum_const_zero, add_zero, z, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [ite_eq_left (Finset.mem_range.mp hj)]
  have hz' : ∑ j ∈ Finset.range (m+1), squareNorm μ p (v j) ^ 2 =
      ∑ j ∈ Finset.range m, squareNorm μ p (errorArray g C f (i+j)) ^ 2 := by
    rw [Finset.sum_range_succ]
    have hzero : squareNorm μ p (v m) = 0 := by
      simp [v, squareNorm]
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp only [v, ite_eq_left (Finset.mem_range.mp hj)]
  rw [hz] at hmem hb
  rw [hz'] at hb
  rw [hD, grad_add]
  have htri := squareNorm_add μ p (by linarith) _ _ hpred hmem
  have h0 : 0 ≤ squareNorm μ p (liftSpatialGrad (X.per i).step
      (liftKernelAct (X.liftPred g C i m) (f (i+m)))) := Real.sqrt_nonneg _
  have hz0 : 0 ≤ squareNorm μ p (liftSpatialGrad (X.per i).step z) :=
    Real.sqrt_nonneg _
  have h1 := pow_le_pow_left₀ h0 hpredB 2
  have hnon : 0 ≤ squareNorm μ p (liftSpatialGrad (X.per i).step
      (liftKernelAct (X.liftPred g C i m) (f (i+m))) + liftSpatialGrad (X.per i).step z) :=
    Real.sqrt_nonneg _
  have h2 := pow_le_pow_left₀ hnon htri 2
  change squareNorm μ p (_ + liftSpatialGrad (X.per i).step z) ^ 2 ≤ _
  rw [mul_pow] at h1
  nlinarith [sq_nonneg (squareNorm μ p (liftSpatialGrad (X.per i).step
    (liftKernelAct (X.liftPred g C i m) (f (i+m)))) -
    squareNorm μ p (liftSpatialGrad (X.per i).step z))]

end Norm
end SigmaModel.LiftPreliminary
