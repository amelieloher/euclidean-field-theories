module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Lift.CopyMatrices.Fields
public import SigmaModel.Proofs.Lift.Products.Measurability
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm

/-! Finite history fields and mixed norms for the preliminary product estimate
(L4252–L4264). -/

@[expose] public section

namespace SigmaModel.LiftPreliminary

open MeasureTheory
open scoped Matrix ENNReal
open Bg.MixedNorm (squareNorm)

noncomputable section

variable {X : TorusChain} {n J L : ℕ} [NeZero L]

/-- The product with prescribed terminal array, as a family with ordinary level indices. -/
def field (D : ℕ → LiftStepData n L) (k : ℕ) (a : LiftLabel (X.Grp k) n → ℝ)
    (i : ℕ) (q : X.LocHistory J n) : LiftLabel (X.Grp i) n → ℝ :=
  if hi : i ≤ k then
    X.liftHistoryProduct D i (k - i) q *ᵥ
      cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
        (show k = i + (k - i) by omega)) a
  else 0

theorem field_eq_of_recursion (D : ℕ → LiftStepData n L) {k : ℕ}
    (a : LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n)
    (B : ∀ j, LiftLabel (X.Grp j) n → ℝ) (hk : B k = a)
    (hB : ∀ j < k, B j = X.liftHistoryStep D q j *ᵥ B (j + 1))
    {i : ℕ} (hi : i ≤ k) : field D k a i q = B i := by
  rw [field, dite_eq_left hi, ← hk]
  have e : k = i + (k - i) := by omega
  have hc : cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) e) (B k) =
      B (i + (k - i)) := by
    generalize i + (k - i) = j at e ⊢
    subst j
    rfl
  rw [hc]
  exact LiftCopyProof.product_field (X.liftHistoryStep D q) B hB i (k - i) (by omega)

theorem field_terminal (D : ℕ → LiftStepData n L) {k : ℕ}
    (a : LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n) :
    field D k a k q = a := by
  obtain ⟨B, hk, hB⟩ := LiftCopyProof.exists_fields (X.liftHistoryStep D q) k a
  rw [field_eq_of_recursion D a q B hk hB le_rfl, hk]

theorem field_step (D : ℕ → LiftStepData n L) {k i : ℕ}
    (a : LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n) (hi : i < k) :
    field D k a i q = X.liftHistoryStep D q i *ᵥ field D k a (i + 1) q := by
  obtain ⟨B, hk, hB⟩ := LiftCopyProof.exists_fields (X.liftHistoryStep D q) k a
  rw [field_eq_of_recursion D a q B hk hB hi.le,
    field_eq_of_recursion D a q B hk hB (by omega)]
  exact hB i hi

/-- Group the random plane amplitudes at each site. -/
def array (D : ℕ → LiftStepData n L) (k : ℕ) (a : LiftLabel (X.Grp k) n → ℝ)
    (i : ℕ) (x : X.Grp i) (q : X.LocHistory J n) :=
  liftAtSite (field D k a i q) x

theorem gradNorm_eq (D : ℕ → LiftStepData n L) (μ : Measure (X.LocHistory J n))
    (p : ℝ) (k : ℕ) (a : LiftLabel (X.Grp k) n → ℝ) {i : ℕ} (hi : i ≤ k) :
    liftProductGradNorm X μ p D i k a =
      squareNorm μ p (liftSpatialGrad (X.per i).step (array D k a i)) := by
  unfold liftProductGradNorm array field
  simp only [dite_eq_left hi]

/-- All site arrays have finite moments when the steps are smooth. -/
theorem array_memLp (D : ℕ → LiftStepData n L) {k : ℕ}
    (a : LiftLabel (X.Grp k) n → ℝ) (hk : k ≤ J)
    (hsm : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (μ : Measure (X.LocHistory J n)) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {i : ℕ} (hi : i ≤ k) (x : X.Grp i) :
    MemLp (array D k a i x) p μ := by
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hs (j : ℕ) (hj : j < k) (α : LiftLabel (X.Grp j) n)
      (γ : LiftLabel (X.Grp (j + 1)) n) :
      Continuous fun q : X.LocHistory J n => X.liftHistoryStep D q j α γ := by
    have hj' : j < J := hj.trans_le hk
    let l : Fin J := ⟨j, hj'⟩
    have hp : Continuous (fun q : X.LocHistory J n =>
        ((q l.castSucc : Config (X.Grp j) n),
          (q l.succ : Config (X.Grp (j + 1)) n))) :=
      (continuous_apply l.castSucc).prodMk (continuous_apply l.succ)
    have h := (Tools.smoothKernel_continuous (hsm j hj)).comp hp
    have h' := (continuous_apply γ).comp ((continuous_apply α).comp h)
    rw [show (fun q : X.LocHistory J n => X.liftHistoryStep D q j α γ) =
      (fun q => (D j).kernel X j (q l.castSucc) (q l.succ) α γ) by
        funext q
        simp only [TorusChain.liftHistoryStep, dite_eq_left hj', l]]
    exact h'
  have hf : ∀ j ≤ k, ∀ α : LiftLabel (X.Grp j) n,
      Continuous (fun q : X.LocHistory J n => field D k a j q α) := by
    intro j hj
    refine Nat.decreasingInduction' (P := fun j => ∀ α : LiftLabel (X.Grp j) n,
      Continuous (fun q : X.LocHistory J n => field D k a j q α)) ?_ hj ?_
    · intro j hj _ ih α
      simp only [field_step D a _ (by omega : j < k), Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun γ _ => (hs j (by omega) α γ).mul (ih γ)
    · intro α
      simpa only [field_terminal] using
        (continuous_const (y := a α) : Continuous fun _ : X.LocHistory J n => a α)
  have hc : Continuous (array (J := J) D k a i x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Bg.RotPlane n => ℝ)).comp
    exact continuous_pi fun τ => hf i hi (x, τ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun q => hC q trivial)

/-- Spatial differences inherit the moments of their site values. -/
theorem grad_memLp {Ω G E : Type} [MeasurableSpace Ω] [AddCommGroup G]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ≥0∞)
    (step : Fin 2 → G) (f : G → Ω → E) (hf : ∀ x, MemLp (f x) p μ)
    (e : EdgeOf G) : MemLp (liftSpatialGrad step f e) p μ :=
  (hf (e.1 + step e.2)).sub (hf e.1)

/-- The counting mixed norm satisfies the two-array triangle inequality. -/
theorem squareNorm_add {Ω I E : Type} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (hp : 1 ≤ p)
    (f g : I → Ω → E) (hf : ∀ x, MemLp (f x) (ENNReal.ofReal p) μ)
    (hg : ∀ x, MemLp (g x) (ENNReal.ofReal p) μ) :
    squareNorm μ p (f + g) ≤ squareNorm μ p f + squareNorm μ p g := by
  let a : Fin 2 → I → Ω → E := ![f, g]
  have ha (j : Fin 2) (x : I) : MemLp (a j x) (ENNReal.ofReal p) μ := by
    fin_cases j
    · exact hf x
    · exact hg x
  have h := Bg.MixedNorm.proof.1 Ω I (Fin 2) E μ p a hp ha
  simpa [Fin.sum_univ_two, a] using h

/-- A probability-law counting norm of a constant array is its Euclidean counting norm. -/
theorem squareNorm_const {Ω I E : Type} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0 < p) (f : I → E) :
    squareNorm μ p (fun x (_ : Ω) => f x) = Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
  unfold squareNorm
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have h := lpNorm_const (μ := μ) (ENNReal.ofReal_ne_zero_iff.mpr hp)
    (IsProbabilityMeasure.ne_zero μ) (f x)
  have h' : lpNorm (fun _ : Ω => f x) (ENNReal.ofReal p) μ = ‖f x‖ := by
    simpa using h
  exact congrArg (fun r : ℝ => r ^ 2) h'

end
end SigmaModel.LiftPreliminary
