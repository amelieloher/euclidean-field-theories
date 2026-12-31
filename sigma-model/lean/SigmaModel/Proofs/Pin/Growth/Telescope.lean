module

public import SigmaModel.Proofs.Pin.Growth.Moments
public import SigmaModel.Proofs.Lift.Preliminary.Duhamel
public import SigmaModel.Statements.Lift.SquareMatrices

/-! Telescoping the square comparison with the folded prediction rows, L4661–L4665. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinGrowthProof

variable {X : TorusChain} {Ω E : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ}
  {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}

theorem pred_one (i : ℕ) : X.liftPred g C i 1 = LiftPreliminary.onePred g C i := by
  simp only [TorusChain.liftPred, predChain, ObsFold.kerMul_one_left, LiftPreliminary.onePred,
    Nat.add_zero]

/-- The free gradient factorization gives an estimate in the maximum of the site moments. -/
theorem prediction_gradient (i : ℕ) (f : X.Grp (i+1) → Ω → E)
    (hp : 1 ≤ p) (R : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+1))) ℝ)
    {B : ℝ}
    (hR : X.liftGradPred g C i 1 = R * Matrix.of (gradKer (X.per (i+1)).step))
    (hr : ∀ e, ∑ y, |R e y| ≤ B) :
    pinSup μ p (liftSpatialGrad (X.per i).step (liftKernelAct (X.liftPred g C i 1) f)) ≤
      ENNReal.ofReal B * pinSup μ p (liftSpatialGrad (X.per (i+1)).step f) := by
  classical
  have hg {G : Type} [Fintype G] [AddCommGroup G] (step : Fin 2 → G)
      (v : G → Ω → E) :
      liftSpatialGrad step v = liftKernelAct (Matrix.of (gradKer step)) v := by
    funext e q
    simp only [liftSpatialGrad, liftKernelAct, Matrix.of_apply, gradKer, sub_smul,
      Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    simp
  rw [hg, ← liftKernelAct_mul, ← TorusChain.liftGradPred, hR, liftKernelAct_mul, ← hg]
  exact Finset.sup_le fun e _ => row_action hp _ R hr e

omit [NormedSpace ℝ E] in
/-- The gradient of a site error has at most twice the maximal site moment. -/
theorem error_gradient {G : Type} [Fintype G] [AddCommGroup G]
    (step : Fin 2 → G) (f : G → Ω → E) (hp : 1 ≤ p) :
    pinSup μ p (liftSpatialGrad step f) ≤ 2 * pinSup μ p f := by
  apply Finset.sup_le
  intro e _
  have h := eLpNorm_add_le (f := f (e.1 + step e.2)) (g := -f e.1)
    (μ := μ) (ENNReal.one_le_ofReal.mpr hp)
  rw [eLpNorm_neg] at h
  change eLpNorm (fun q => f (e.1 + step e.2) q - f e.1 q) _ _ ≤ _
  have h' : eLpNorm (fun q => f (e.1 + step e.2) q - f e.1 q)
      (ENNReal.ofReal p) μ ≤ eLpNorm (f (e.1 + step e.2)) (ENNReal.ofReal p) μ +
        eLpNorm (f e.1) (ENNReal.ofReal p) μ := by
    have he : (fun q => f (e.1 + step e.2) q - f e.1 q) =
        f (e.1 + step e.2) + -f e.1 := by ext q; simp [sub_eq_add_neg]
    rwa [he]
  refine h'.trans ?_
  rw [two_mul]
  exact add_le_add (lp_le_sup f _) (lp_le_sup f _)

/-- Duhamel identity in the maximum of labelwise moments. -/
theorem telescope_moment {κ : ℕ → Lattice → ℝ} {A : ℕ → ℝ} {F : FormClass}
    (hg : ∀ j, (g j).IsRegular A) (hκ : ∀ j, IsForm F (κ j)) (hfree : IsFreeTower g κ C)
    (f : ∀ j, X.Grp j → Ω → E) (i m : ℕ) (hX : X.IsCompatible g (i+m))
    (hp : 1 ≤ p) {B : ℝ} (hrow : ∀ j ≤ m, ∀ x, ∑ y,
      |X.liftPred g C i j x y| ≤ B) :
    pinSup μ p (f i) ≤ ENNReal.ofReal B * (pinSup μ p (f (i+m)) +
      ∑ j ∈ Finset.range m, pinSup μ p (LiftPreliminary.errorArray g C f (i+j))) := by
  have he := LiftPreliminary.duhamel hg hκ hfree f i m hX
  apply Finset.sup_le
  intro x _
  have hx : f i x = liftKernelAct (X.liftPred g C i m) (f (i+m)) x +
      ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j)
        (LiftPreliminary.errorArray g C f (i+j)) x := by
    rw [he]
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [hx, mul_add, Finset.mul_sum]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add ?_ ?_)
  · exact row_action hp _ _ (hrow m le_rfl) x
  · refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    exact Finset.sum_le_sum fun j hj => row_action hp _ _
      (hrow j (Finset.mem_range.mp hj).le) x

end SigmaModel.PinGrowthProof
