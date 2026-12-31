module

public import SigmaModel.Proofs.Stiff.JetStep.Maps
public import SigmaModel.Proofs.Stiff.JetStep.Scalar
public import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# The folded reference as a finite input, and the next reference coefficients

For `ReferenceJetStep` (P2:L2979–2991). Bounds for the folds of one reference series, the
Schur identities on a finite square, and uniform bounds for the higher coefficients of the
next series, read off from the period estimate at two fixed couplings.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Compact

/-! ### Folds of one series -/

/-- The lattice weight lost when an `n + 1` tensor of rate `H` is folded. -/
@[expose] def foldMass (H : ℝ) (n : ℕ) : ℝ :=
  (∑' z : Lattice, Real.exp (-(H / (2 * (n + 1))) * euclNorm z)) ^ n

theorem foldMass_nonneg (H : ℝ) (n : ℕ) : 0 ≤ foldMass H n :=
  pow_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) _

/-- A common bound for the folded higher coefficients of one series. -/
@[expose] def refMass (H B : ℝ) : ℝ := 2 * (B * foldMass H 3) + B * foldMass H 5

theorem refMass_nonneg (H : ℝ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ refMass H B := by
  have h3 := mul_nonneg hB (foldMass_nonneg H 3)
  have h5 := mul_nonneg hB (foldMass_nonneg H 5)
  unfold refMass
  positivity

variable {d s : ℕ} [NeZero s] {T : DriftSeries d Lattice} {H B ρ : ℝ}

private theorem series_F (hN : driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B) (j : Fin 2) :
    driftTensorNorm (fun x y => euclNorm (y - x)) H (T.F j) ≤ ENNReal.ofReal B := by
  refine le_trans ?_ hN
  unfold driftSeriesNorm
  refine le_add_right (le_add_left ?_)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun j => driftTensorNorm (fun x y => euclNorm (y - x)) H
      (fun I w => T.F j I w - (⟨0, 0, 0⟩ : DriftSeries d Lattice).F j I w))
    (fun _ _ => zero_le) (Finset.mem_univ j))
  congr 1
  funext I w
  exact (sub_zero _).symm

private theorem series_G (hN : driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B) :
    driftTensorNorm (fun x y => euclNorm (y - x)) H T.G ≤ ENNReal.ofReal B := by
  refine le_trans ?_ hN
  unfold driftSeriesNorm
  refine le_add_left (le_of_eq ?_)
  congr 1
  funext I w
  exact (sub_zero _).symm

theorem fold_F (hH : 0 < H) (hB : 0 ≤ B)
    (hN : driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B) (hρ : ρ ≤ H / 4) (j : Fin 2) :
    TensorLe (driftFoldTensor (Periods.square s s) (T.F j)) ρ (B * foldMass H 3) :=
  (fold_tensorLe (n := 3) hH hB (series_F hN j)).mono
    (mul_nonneg hB (foldMass_nonneg _ _)) hρ le_rfl

theorem fold_G (hH : 0 < H) (hB : 0 ≤ B)
    (hN : driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B) (hρ : ρ ≤ H / 4) :
    TensorLe (driftFoldTensor (Periods.square s s) T.G) ρ (B * foldMass H 5) :=
  (fold_tensorLe (n := 5) hH hB (series_G hN)).mono
    (mul_nonneg hB (foldMass_nonneg _ _)) hρ le_rfl

omit [NeZero s] in
theorem eval_fold_F (hH : 0 < H) (hT : IsDriftJetLocal H T) (t : ℝ) :
    ((T.eval t).fold (Periods.square s s)).F = fun I w =>
      driftFoldTensor (Periods.square s s) (T.F 0) I w +
        t * driftFoldTensor (Periods.square s s) (T.F 1) I w := by
  funext I w
  exact DriftFiniteJoint.quartic_fold_eval hH hT _ t I w

/-- The fold of an evaluated reference series is an admissible finite input. -/
theorem ref_input (hH : 0 < H) (hB : 0 ≤ B) (hT : IsDriftJetLocal H T)
    (hN : driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B) (hρ : ρ ≤ H / 4) {t : ℝ}
    (ht : |t| ≤ 1) :
    FiniteInput ((T.eval t).fold (Periods.square s s)) ρ (refMass H B) := by
  have h3 := mul_nonneg hB (foldMass_nonneg H 3)
  have h5 := mul_nonneg hB (foldMass_nonneg H 5)
  refine ⟨?_, ?_, fun I => DriftFiniteJoint.quartic_fold_multilinear hH hT _ t I,
    fun I => DriftFiniteJoint.sextic_fold_multilinear hH hT _ t I, ?_, ?_⟩
  · rw [eval_fold_F hH hT]
    have h := (fold_F (s := s) hH hB hN hρ 0).add ((fold_F (s := s) hH hB hN hρ 1).smul t)
    refine TensorLe.mono h (add_nonneg h3 (mul_nonneg (abs_nonneg _) h3)) le_rfl ?_
    have := mul_le_mul_of_nonneg_right ht h3
    unfold refMass
    linarith
  · refine (fold_G hH hB hN hρ).mono h5 le_rfl ?_
    unfold refMass
    linarith
  · intro x I w
    rw [eval_fold_F hH hT]
    exact congrArg₂ (fun a b => a + t * b)
      (fold_translate _ _ (hT.2.1 0).2.2 x I w) (fold_translate _ _ (hT.2.1 1).2.2 x I w)
  · intro x I w
    exact fold_translate _ _ hT.2.2.2.2 x I w

/-! ### The Schur identities on one square -/

/-- The covariance, prediction and Schur matrices of the finite step, as folds. -/
structure StepSchur (φ : ℝ → ℝ) (L s : ℕ) [NeZero L] [NeZero s] (κ : Lattice → ℝ)
    (C : Lattice → Lattice → ℝ) : Prop where
  even : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x
  summable : Summable fun x => |(ordinaryGrid φ L).nextForm C x|
  pred : (Matrix.of (planeFold (L * s) (convKer κ)) +
      (stepAverage (s := s) φ L)ᵀ * stepAverage φ L s)⁻¹ * (stepAverage φ L s)ᵀ =
    (foldKernel (Periods.square (L * s) (L * s)).lift (Periods.square s s).proj
      ((ordinaryGrid φ L).pred C) : Matrix _ _ ℝ)
  schur : 1 - stepAverage φ L s * (Matrix.of (planeFold (L * s) (convKer κ)) +
      (stepAverage (s := s) φ L)ᵀ * stepAverage φ L s)⁻¹ * (stepAverage φ L s)ᵀ =
    planeFold s (convKer ((ordinaryGrid φ L).nextForm C))
  symm : ∀ x y, planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) x y =
    planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) y x

theorem step_schur {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {F : FormClass} {h ε c A : ℝ} {ag : ℕ → ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hg : (ordinaryGrid φ L).IsRegular ag)
    (hFold : ∀ κ, IsDriftScalar F h ε κ →
      let g := ordinaryGrid φ L
      ∃ C, g.IsCovariance κ C ∧
        Summable (fun x => |g.nextForm C x| * Real.exp (2 * c * euclNorm x)) ∧
        (∀ x, g.nextForm C (-x) = g.nextForm C x) ∧
        (∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-c * euclNorm (x - y) / L)) ∧
        (∀ x Y, |g.pred C x Y| +
          L * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
            A * Real.exp (-c * euclNorm (g.index x - Y))) ∧
        ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
          [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
          (P : Periods X) (P' : Periods Y), P.IsCoarse g P' →
          let Q := driftAverageMatrix g P P'
          let K := Matrix.of (foldKernel P.lift P.proj (convKer κ))
          let C' := (K + Qᵀ * Q)⁻¹
          C'.PosSemidef ∧
          foldKernel P.lift P.proj C = C' ∧
          (foldKernel P.lift P'.proj (g.pred C) : Matrix X Y ℝ) = C' * Qᵀ ∧
          (1 - Q * C' * Qᵀ : Matrix Y Y ℝ) =
            foldKernel P'.lift P'.proj (convKer (g.nextForm C)))
    {κ : Lattice → ℝ} (hκ : IsDriftScalar F h ε κ) {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance κ C) (s : ℕ) [NeZero s] :
    StepSchur φ L s κ C := by
  obtain ⟨C₀, hC₀, hs, he, _, _, hfin⟩ := hFold κ hκ
  have hu : C = C₀ :=
    DriftHighPrediction.covariance_unique hg (DriftMapFold.scalar_abs_summable hh hκ) hC hC₀
  subst hu
  have h := hfin (Periods.square (L * s) (L * s)) (Periods.square s s)
    (ObsFold.square_coarse φ L s)
  refine ⟨he, ?_, h.2.2.1.symm, h.2.2.2, fun x y => ?_⟩
  · refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hc) (Real.sqrt_nonneg _)))
  · exact LiftChartBounds.fold_conv_symmetric _ he x y

/-! ### Two couplings determine the higher coefficients -/

omit [NeZero s] in
theorem solve_two {m : ℕ} {F₀ F₁ Z₁ Z₂ : DriftTensor d (Site s s) m}
    {r₁ r₂ τ₁ τ₂ γ E M : ℝ} (hr₁ : 1 / 2 ≤ r₁) (hr₂ : 1 / 2 ≤ r₂) (hγ : 0 < γ)
    (hτ : γ ≤ τ₁ - τ₂) (h1 : |τ₁| ≤ 1)
    (e₁ : TensorLe (Z₁ - fun I w => r₁ * (F₀ I w + τ₁ * F₁ I w)) ρ E)
    (e₂ : TensorLe (Z₂ - fun I w => r₂ * (F₀ I w + τ₂ * F₁ I w)) ρ E)
    (z₁ : TensorLe Z₁ ρ M) (z₂ : TensorLe Z₂ ρ M) :
    TensorLe F₀ ρ (2 * (M + E) * (1 + 2 / γ)) := by
  intro I w hw
  set ex := Real.exp (-ρ * diameter I) with hex
  have hex0 : 0 < ex := Real.exp_pos _
  have key (r τ : ℝ) (Z : DriftTensor d (Site s s) m) (hr : 1 / 2 ≤ r)
      (e : TensorLe (Z - fun I w => r * (F₀ I w + τ * F₁ I w)) ρ E) (z : TensorLe Z ρ M) :
      |F₀ I w + τ * F₁ I w| ≤ 2 * (M + E) * ex := by
    have a := e I w hw
    have b := z I w hw
    simp only [Pi.sub_apply, ← hex] at a b
    have c : |r * (F₀ I w + τ * F₁ I w)| ≤ (M + E) * ex := by
      have := abs_sub_abs_le_abs_sub (r * (F₀ I w + τ * F₁ I w)) (Z I w)
      rw [abs_sub_comm (r * (F₀ I w + τ * F₁ I w))] at this
      linarith
    rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hr)] at c
    have := mul_le_mul_of_nonneg_right hr (abs_nonneg (F₀ I w + τ * F₁ I w))
    linarith
  have a₁ := key r₁ τ₁ Z₁ hr₁ e₁ z₁
  have a₂ := key r₂ τ₂ Z₂ hr₂ e₂ z₂
  have hF₁ : γ * |F₁ I w| ≤ 4 * (M + E) * ex := by
    have h : (τ₁ - τ₂) * F₁ I w = (F₀ I w + τ₁ * F₁ I w) - (F₀ I w + τ₂ * F₁ I w) := by ring
    have h' : |(τ₁ - τ₂) * F₁ I w| ≤ 4 * (M + E) * ex := by
      rw [h]
      exact (abs_sub _ _).trans ((add_le_add a₁ a₂).trans_eq (by ring))
    rw [abs_mul, abs_of_nonneg (hγ.le.trans hτ)] at h'
    exact (mul_le_mul_of_nonneg_right hτ (abs_nonneg _)).trans h'
  have hF₁' : |F₁ I w| ≤ 4 * (M + E) * ex / γ := by
    rw [le_div_iff₀ hγ, mul_comm]
    exact hF₁
  have h0 : |F₀ I w| ≤ 2 * (M + E) * ex + 4 * (M + E) * ex / γ := by
    have h : F₀ I w = (F₀ I w + τ₁ * F₁ I w) - τ₁ * F₁ I w := by ring
    rw [h]
    refine (abs_sub _ _).trans (add_le_add a₁ ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hF₁'
  refine h0.trans_eq ?_
  field_simp
  ring

omit [NeZero s] in
theorem solve_one {m : ℕ} {G Z : DriftTensor d (Site s s) m} {r E M : ℝ} (hr : 1 / 2 ≤ r)
    (e : TensorLe (Z - fun I w => r * G I w) ρ E) (z : TensorLe Z ρ M) :
    TensorLe G ρ (2 * (M + E)) := by
  intro I w hw
  have a := e I w hw
  have b := z I w hw
  simp only [Pi.sub_apply] at a
  have c : |r * G I w| ≤ (M + E) * Real.exp (-ρ * diameter I) := by
    have := abs_sub_abs_le_abs_sub (r * G I w) (Z I w)
    rw [abs_sub_comm (r * G I w)] at this
    linarith
  rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hr)] at c
  have := mul_le_mul_of_nonneg_right hr (abs_nonneg (G I w))
  linarith

end

end SigmaModel.ReferenceJetStep
