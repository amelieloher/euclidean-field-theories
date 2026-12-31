module

public import SigmaModel.Proofs.Lift.Lag.Prediction
public import SigmaModel.Proofs.Lift.Lag.MixedNorm
public import SigmaModel.Proofs.Lift.SquareSum.KernelAct
public import SigmaModel.Statements.Lift.Assembly

/-! Duhamel's identity and its square-function consequence (L4253–L4255, L4272, L4287). -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.LiftLag

open Bg.MixedNorm (squareNorm)

noncomputable section

variable {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : TorusChain} {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}

/-- The free scalar step, folded on the actual pair of adjacent tori. -/
@[expose] def freeStep (X : TorusChain) (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i : ℕ) : Matrix (X.Grp i) (X.Grp (i+1)) ℝ :=
  Matrix.of (foldKernel (X.per i).lift (X.per (i+1)).proj ((g i).pred (C i)))

theorem kernelAct_add {I M : Type} [Fintype M]
    (P : I → M → ℝ) (f h : M → Ω → E) :
    liftKernelAct P (f+h) = liftKernelAct P f + liftKernelAct P h := by
  funext x q
  simp [liftKernelAct, smul_add, Finset.sum_add_distrib]

theorem predAct_zero (i : ℕ) (f : X.Grp i → Ω → E) :
    liftKernelAct (X.liftPred g C i 0) f = f := by
  classical
  rw [pred_zero]
  funext x q
  simp [liftKernelAct, kerOne, Matrix.of_apply]

/-- Variation of constants for arbitrary finite random arrays satisfying one-step relations. -/
theorem duhamel {κ : ℕ → Lattice → ℝ} {A : ℕ → ℝ} {F : FormClass}
    (hg : ∀ j, (g j).IsRegular A) (hf : ∀ j, IsForm F (κ j)) (ht : IsFreeTower g κ C)
    {k : ℕ} (hc : X.IsCompatible g k)
    (v d : ∀ j, X.Grp j → Ω → E)
    (h : ∀ j < k, v j = liftKernelAct (freeStep X g C j) (v (j+1)) + d j)
    (i m : ℕ) (hm : i+m ≤ k) :
    v i = liftKernelAct (X.liftPred g C i m) (v (i+m)) +
      fun x q => ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (d (i+j)) x q := by
  induction m with
  | zero =>
    simp only [predAct_zero, Finset.range_zero, Finset.sum_empty]
    funext x q
    change v i x q = v i x q + 0
    rw [add_zero]
  | succ m ih =>
    have hstep := h (i+m) (by omega)
    have hpred := pred_succ hg hf ht i m (hc _ (by omega : i+m < k))
    change X.liftPred g C i (m+1) = X.liftPred g C i m * freeStep X g C (i+m) at hpred
    calc
      _ = liftKernelAct (X.liftPred g C i m) (v (i+m)) +
          (fun x q => ∑ j ∈ Finset.range m,
            liftKernelAct (X.liftPred g C i j) (d (i+j)) x q) := ih (by omega)
      _ = _ := by
        have he := kernelAct_add (X.liftPred g C i m)
          (liftKernelAct (freeStep X g C (i+m)) (v (i+m+1))) (d (i+m))
        rw [hstep, he, hpred, liftKernelAct_mul]
        funext x q
        simp only [Finset.sum_range_succ, Pi.add_apply]
        let u := liftKernelAct (X.liftPred g C i m)
          (liftKernelAct (freeStep X g C (i+m)) (v (i+m+1))) x q
        let w := liftKernelAct (X.liftPred g C i m) (d (i+m)) x q
        let z := ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (d (i+j)) x q
        change u + w + z = u + (z + w)
        abel

omit [NormedSpace ℝ E] in
/-- The spatial difference commutes with addition of site arrays. -/
theorem grad_add (i : ℕ) (f h : X.Grp i → Ω → E) :
    liftSpatialGrad (X.per i).step (f+h) =
      liftSpatialGrad (X.per i).step f + liftSpatialGrad (X.per i).step h := by
  funext e q
  simp only [liftSpatialGrad, Pi.add_apply]
  abel

variable [MeasurableSpace Ω]

/-- The two free square-function estimates for a given grid, law and exponent. -/
structure SquareBounds (X : TorusChain) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (μ : Measure Ω) (p : ℝ)
    (k : ℕ) (B R : ℝ) : Prop where
  pred : ∀ i m, i+m ≤ k → ∀ f : X.Grp (i+m) → Ω → E,
    (∀ x, MemLp (f x) (ENNReal.ofReal p) μ) →
    squareNorm μ p (liftSpatialGrad (X.per i).step (liftKernelAct (X.liftPred g C i m) f)) ≤
      B * squareNorm μ p (liftSpatialGrad (X.per (i+m)).step f)
  sum : ∀ i m, i+m ≤ k → ∀ f : ∀ j, X.Grp (i+j) → Ω → E,
    (∀ j ≤ m, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ) →
    squareNorm μ p (liftSpatialGrad (X.per i).step
      (fun x q => ∑ j ∈ Finset.range (m+1), liftKernelAct (X.liftPred g C i j) (f j) x q)) ^ 2 ≤
      R * ∑ j ∈ Finset.range (m+1), squareNorm μ p (f j) ^ 2

/-- The sum of the correction terms, excluding the terminal field. -/
@[expose] def correctionSum (X : TorusChain) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (d : ∀ j, X.Grp j → Ω → E)
    (i m : ℕ) (x : X.Grp i) (q : Ω) : E :=
  ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (d (i+j)) x q

theorem correctionSum_bound {μ : Measure Ω} {p B R : ℝ} {k : ℕ}
    (S : SquareBounds (E := E) X g C μ p k B R)
    (d : ∀ j, X.Grp j → Ω → E) (i m : ℕ) (him : i+m ≤ k)
    (hd : ∀ j < m, ∀ x, MemLp (d (i+j) x) (ENNReal.ofReal p) μ) :
    squareNorm μ p (liftSpatialGrad (X.per i).step (correctionSum X g C d i m)) ^ 2 ≤
      R * ∑ j ∈ Finset.range m, squareNorm μ p (d (i+j)) ^ 2 := by
  let f (j : ℕ) : X.Grp (i+j) → Ω → E := if j < m then d (i+j) else 0
  have hf (j : ℕ) (hj : j ≤ m) (x : X.Grp (i+j)) :
      MemLp (f j x) (ENNReal.ofReal p) μ := by
    by_cases h : j < m
    · simpa only [f, ite_eq_left h] using hd j h x
    · simpa only [f, ite_eq_right h, Pi.zero_apply] using
        (MemLp.zero : MemLp (0 : Ω → E) (ENNReal.ofReal p) μ)
  have h := S.sum i m him f hf
  have hterm : f m = 0 := by simp [f]
  have he (x : X.Grp i) (q : Ω) :
      (∑ j ∈ Finset.range (m+1), liftKernelAct (X.liftPred g C i j) (f j) x q) =
        correctionSum X g C d i m x q := by
    rw [Finset.sum_range_succ, hterm]
    simp only [liftKernelAct, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show f j = d (i+j) from ite_eq_left (Finset.mem_range.mp hj)]
    rfl
  have hs : (∑ j ∈ Finset.range (m+1), squareNorm μ p (f j) ^ 2) =
      ∑ j ∈ Finset.range m, squareNorm μ p (d (i+j)) ^ 2 := by
    rw [Finset.sum_range_succ, hterm]
    have hz : squareNorm μ p (0 : X.Grp (i+m) → Ω → E) ^ 2 = 0 := by
      simp [squareNorm]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show f j = d (i+j) from ite_eq_left (Finset.mem_range.mp hj)]
  rwa [show (fun x q => ∑ j ∈ Finset.range (m+1),
    liftKernelAct (X.liftPred g C i j) (f j) x q) = correctionSum X g C d i m
      from funext fun x => funext fun q => he x q, hs] at h

end

end SigmaModel.LiftLag

