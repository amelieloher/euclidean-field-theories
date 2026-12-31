module

public import SigmaModel.Proofs.Lift.Uncut.WideChart
public import SigmaModel.Proofs.Lift.FlatScore.GaussianQuadratic
public import SigmaModel.Proofs.Lift.FlatScore.KineticDefect
public import SigmaModel.Proofs.Lift.FlatScore.SmallTerms
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch
public import SigmaModel.Proofs.Lift.Chart.Kernel
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Uniform quadratic and area jets on the common chart, L3875–L3879
and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter LocDerivative
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

theorem kinetic_entry_bound (D : LiftStepData n L) {F : FormClass}
    (hform : IsForm F D.form) (x y : Fine D) :
    ‖D.chart.kinetic x y‖ ≤ 2 * max F.upper 0 := by
  have h := LiftChartBounds.cut_fold_bound ((liftAux L D.strength).per 0)
    hform (1 + Real.log D.strength)
  have hsum := (h.1 x).2
  rw [tsum_fintype] at hsum
  refine (Finset.single_le_sum (fun z _ => norm_nonneg (D.chart.kinetic x z))
    (Finset.mem_univ y)).trans ?_
  refine (Finset.sum_le_sum fun z _ => ?_).trans hsum
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg
    F.rate_pos.le (ObsEnergy.dist_nonneg _ _ _)))

theorem avg_entry_bound (D : LiftStepData n L) {A : ℕ → ℝ} {φ : ℝ → ℝ}
    (hg : D.grid.IsRegular A) (hgrid : D.grid = ordinaryGrid φ L)
    (Y : Coarse D) (x : Fine D) : ‖D.chart.avg Y x‖ ≤ 1 := by
  classical
  have hcompat : ((liftAux L D.strength).per 0).IsCoarse D.grid
      ((liftAux L D.strength).per 1) := by
    rw [hgrid]
    exact LiftFlat.auxiliary_compatible φ L D.strength
  have h := LiftFlat.fold_avg_eq hg.lawful hcompat Y (Pi.single x (1:ℝ))
  have he : D.chart.avg Y x = ∑ k ∈ D.grid.block,
      D.grid.weight k * (Pi.single x (1:ℝ) : Fine D → ℝ)
        (((liftAux L D.strength).per 0).siteOf D.grid
          ((liftAux L D.strength).per 1) Y k) := by
    change foldKernel ((liftAux L D.strength).per 1).lift
      ((liftAux L D.strength).per 0).proj D.grid.avg Y x = _
    simpa only [Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  rw [he, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (weight_nonneg hg _) (by rw [Pi.single_apply]; split <;> norm_num))]
  refine (Finset.sum_le_sum fun k hk => ?_).trans_eq (weight_sum hg)
  exact mul_le_of_le_one_right (weight_nonneg hg k) (by rw [Pi.single_apply]; split <;> norm_num)

private theorem constant_scaled_jet {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ} {p : E}
    {f : E → V} {A B : ℝ} (hf : JetAt r f p A) (c : ℝ) (h : ‖c‖ ≤ B) :
    JetAt r (fun p => c • f p) p (B*A) :=
  (hf.smul c).mono (mul_le_mul_of_nonneg_right h hf.nonneg)

/-- A polynomial bound for the parent quadratic using one common budget
for the coefficient norms, coordinate count, and field jets. -/
theorem quadratic_jet {X Y E : Type} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n r : ℕ} (D : LiftChart X Y n)
    (V : E → Config Y n) (u : E → X → Amb n) (p : E) (T : ℝ) (hT : 1 ≤ T)
    (hK : ∀ x y, ‖D.kinetic x y‖ ≤ T) (hA : ∀ j x, ‖D.avg j x‖ ≤ T)
    (hX : (Fintype.card X : ℝ) ≤ T) (hY : (Fintype.card Y : ℝ) ≤ T)
    (hg : ‖(spinNoise D.strength)⁻¹‖ ≤ T)
    (hu : ∀ x, JetAt r (fun v => u v x) p T)
    (hv : ∀ j, JetAt r (fun v => (V v j : Amb n)) p T)
    (htan : ∀ᶠ v in nhds p, ∀ x, inner ℝ (V v (D.parent x) : Amb n) (u v x) = 0) :
    JetAt r (fun v => spinChartQuadratic (D.precision (V v)) (-D.drift (V v))
      (flat (u v))) p (3 * 2^r * T^7) := by
  let A := fun v => ∑ x, ∑ y, D.kinetic x y * inner ℝ (u v x) (u v y)
  let L := fun v => ∑ x, ∑ y, D.kinetic x y * inner ℝ (u v x) (V v (D.parent y) : Amb n)
  let Q := fun v (j : Y) => ∑ x, D.avg j x • u v x
  have hT₀ : 0 ≤ T := by linarith
  have hsum (f : X → X → E → ℝ)
      (hf : ∀ x y, JetAt r (f x y) p (T * (2^r*T*T))) :
      JetAt r (fun v => ∑ x, ∑ y, f x y v) p (2^r*T^5) := by
    refine (JetAt.sum Finset.univ fun x _ => JetAt.sum Finset.univ
      fun y _ => hf x y).mono ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ T * (T * (T * (2^r*T*T))) := by gcongr
      _ = _ := by ring
  have hkin : JetAt r A p (2^r*T^5) := hsum _
    (fun x y => constant_scaled_jet ((hu x).inner (hu y)) _ (hK x y))
  have hlin : JetAt r L p (2^r*T^5) := hsum _
    (fun x y => constant_scaled_jet ((hu x).inner (hv (D.parent y))) _ (hK x y))
  have hQ (j : Y) : JetAt r (fun v => Q v j) p (T^3) := by
    refine (JetAt.sum Finset.univ fun x _ => constant_scaled_jet (hu x) _ (hA j x)).mono ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hX (by positivity)).trans_eq (by ring)
  have hquad : JetAt r (fun v => ∑ j, ‖Q v j‖ ^ 2) p (2^r*T^7) := by
    refine (JetAt.sum Finset.univ fun j _ => by
      simpa only [real_inner_self_eq_norm_sq] using (hQ j).inner (hQ j)).mono ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hY (by positivity)).trans_eq (by ring)
  have hkin' := constant_scaled_jet hkin (2:ℝ)⁻¹ (by norm_num : ‖(2:ℝ)⁻¹‖ ≤ 1)
  have hquad' := constant_scaled_jet hquad (2:ℝ)⁻¹ (by norm_num : ‖(2:ℝ)⁻¹‖ ≤ 1)
  have hlin' := constant_scaled_jet hlin (spinNoise D.strength)⁻¹ hg
  have hh := (hkin'.add hquad').add hlin'
  simp only [smul_eq_mul, one_mul] at hh
  have he := htan.mono fun v hv => gaussian_tangent_quadratic D (V v) (u v) hv
  refine (hh.congr (he.mono fun v hv => ?_)).mono ?_
  · rw [hv]
    dsimp [A, L, Q]
    ring
  · have h5 := pow_le_pow_right₀ hT (show 5 ≤ 7 by omega)
    have h6 := pow_le_pow_right₀ hT (show 6 ≤ 7 by omega)
    calc
      _ = 2^r*T^5 + 2^r*T^7 + 2^r*T^6 := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (2:ℝ)^r),
        mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (2:ℝ)^r)]

end

end SigmaModel.LiftUncutSmoothProof
