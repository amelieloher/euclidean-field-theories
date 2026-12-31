module

public import SigmaModel.Proofs.Lift.Preliminary.Step
public import SigmaModel.Proofs.Lift.Preliminary.Gronwall

/-! Apply the free square estimates and Gronwall to the product recurrence of L4262–L4264. -/

public section

namespace SigmaModel.LiftPreliminary

open MeasureTheory
open scoped Matrix ENNReal
open Bg.MixedNorm (squareNorm)

variable {X : TorusChain} {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two free prediction bounds on an available interval at a fixed moment. -/
structure SquareBounds (X : TorusChain) (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (μ : Measure Ω) (p : ℝ) (k : ℕ) (U V : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop where
  pred : ∀ (i m : ℕ), i+m ≤ k → ∀ (f : X.Grp (i+m) → Ω → E),
    (∀ x, MemLp (f x) (ENNReal.ofReal p) μ) →
    let du := liftSpatialGrad (X.per i).step (liftKernelAct (X.liftPred g C i m) f)
    (∀ e, MemLp (du e) (ENNReal.ofReal p) μ) ∧
    squareNorm μ p du ≤ U * squareNorm μ p (liftSpatialGrad (X.per (i+m)).step f)
  sum : ∀ (i m : ℕ), i+m ≤ k → ∀ (f : ∀ j, X.Grp (i+j) → Ω → E),
    (∀ j ≤ m, ∀ y, MemLp (f j y) (ENNReal.ofReal p) μ) →
    let u := fun x q => ∑ j ∈ Finset.range (m+1),
      liftKernelAct (X.liftPred g C i j) (f j) x q
    let du := liftSpatialGrad (X.per i).step u
    (∀ e, MemLp (du e) (ENNReal.ofReal p) μ) ∧
    squareNorm μ p du^2 ≤ V*∑ j ∈ Finset.range (m+1), squareNorm μ p (f j)^2

/-- The recurrence from L4262, for any array family with sitewise moments and
the two square-function bounds on its free predictions. -/
theorem square_recurrence {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℕ → ℝ} {F : FormClass}
    (hg : ∀ j, (g j).IsRegular A) (hκ : ∀ j, IsForm F (κ j))
    (ht : IsFreeTower g κ C) {k : ℕ} (hX : X.IsCompatible g k)
    (μ : Measure Ω) {p : ℝ} (hp : 2 ≤ p) {U V : ℝ}
    (hS : SquareBounds X g C μ p k U V E)
    (f : ∀ j, X.Grp j → Ω → E)
    (hf : ∀ j ≤ k, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ)
    (i : ℕ) (hi : i ≤ k) :
    let G := fun i => squareNorm μ p (liftSpatialGrad (X.per i).step (f i))
    let δ := fun j => squareNorm μ p (errorArray g C f j)
    G i^2 ≤ 2*U^2*G k^2 + 2*V*∑ j ∈ Finset.Ico i k, δ j^2 := by
  dsimp only
  let m := k-i
  have him : i+m = k := by dsimp [m]; omega
  have hc : X.IsCompatible g (i+m) := fun j hj => hX j (by omega)
  have hD := duhamel hg hκ ht f i m hc
  obtain ⟨hmem, hpB⟩ := hS.pred i m him.le (f (i+m)) (hf (i+m) him.le)
  have herr (j : ℕ) (hj : j < m) (y : X.Grp (i+j)) :
      MemLp (errorArray g C f (i+j) y) (ENNReal.ofReal p) μ := by
    unfold errorArray
    exact (hf _ (by omega) y).sub (kernelAct_memLp μ _ _ _ (hf _ (by omega)) y)
  have hh := duhamel_norm f μ hp i m hD hmem hpB (hS.sum i m him.le) herr
  have he : ∑ j ∈ Finset.Ico i k, squareNorm μ p (errorArray g C f j)^2 =
      ∑ j ∈ Finset.range m, squareNorm μ p (errorArray g C f (i+j))^2 := by
    rw [Finset.sum_Ico_eq_sum_range]
  rw [he]
  have hEq := congrArg (fun j => squareNorm μ p
    (liftSpatialGrad (X.per j).step (f j))) him
  rw [hEq] at hh
  exact hh

private theorem recurrence_bound (G δ w : ℕ → ℝ) (a U V K C : ℝ)
    (hV : 0 ≤ V) (hC1 : 2*U^2 ≤ C) (hC2 : 2*V*K^2 ≤ C)
    (hw : ∀ j, 0 ≤ w j) (k : ℕ)
    (hRec : ∀ i ≤ k, G i^2 ≤ 2*U^2*a^2 + 2*V * ∑ j ∈ Finset.Ico i k, δ j^2)
    (hErr : ∀ j < k, δ j^2 ≤ K^2*w j*G (j+1)^2) :
    ∀ i ≤ k, G i^2 ≤ C*a^2 + C*∑ j ∈ Finset.Ico i k, w j*G (j+1)^2 := by
  intro i hi
  have hsum : ∑ j ∈ Finset.Ico i k, δ j^2 ≤
      K^2*∑ j ∈ Finset.Ico i k, w j*G (j+1)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => by
      simpa only [mul_assoc] using hErr j (Finset.mem_Ico.mp hj).2
  calc
    _ ≤ 2*U^2*a^2 + 2*V * ∑ j ∈ Finset.Ico i k, δ j^2 := hRec i hi
    _ ≤ 2*U^2*a^2 + 2*V * (K^2*∑ j ∈ Finset.Ico i k, w j*G (j+1)^2) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*V))
    _ = 2*U^2*a^2 + (2*V*K^2)*∑ j ∈ Finset.Ico i k, w j*G (j+1)^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hC2 (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw j) (sq_nonneg _)))

/-- Combine the recurrence, the squared error bounds and the scale budget. -/
theorem growth_of_recurrence (G δ w v : ℕ → ℝ) (a U V K Dsum : ℝ)
    (hV : 0 ≤ V) (hD : 0 < Dsum) (ha : 0 ≤ a)
    (k : ℕ) (hG : ∀ i ≤ k, 0 ≤ G i) (hw : ∀ j, 0 ≤ w j)
    (hv : ∀ i ≤ k, 0 ≤ v i)
    (hRec : ∀ i ≤ k, G i^2 ≤ 2*U^2*a^2 + 2*V*∑ j ∈ Finset.Ico i k, δ j^2)
    (hErr : ∀ j < k, δ j^2 ≤ K^2*w j*G (j+1)^2)
    (hBud : ∀ i ≤ k, (∑ j ∈ Finset.Ico i k, w j) ≤ Dsum*v i) :
    let C := max 1 (max (2*U^2) (2*V*K^2))
    let Cgrowth := 1+C+C*Dsum
    ∀ i ≤ k, G i ≤ Cgrowth*Real.exp (Cgrowth*v i)*a := by
  let C := max 1 (max (2*U^2) (2*V*K^2))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  exact preliminary_gronwall C Dsum hC hD G w v a k ha hG hw hv
    (recurrence_bound G δ w a U V K C hV
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hw k hRec hErr) hBud

/-- Terminal sitewise gradient has exactly the deterministic counting norm. -/
theorem terminal_gradNorm {n J L : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (k : ℕ) (a : LiftLabel (X.Grp k) n → ℝ)
    (μ : Measure (X.LocHistory J n)) [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) :
    squareNorm μ p (liftSpatialGrad (X.per k).step (array D k a k)) =
      Real.sqrt (∑ e, ‖liftSpatialGrad (X.per k).step
        (fun x (_ : Unit) => liftAtSite a x) e ()‖^2) := by
  have he : liftSpatialGrad (X.per k).step (array (J := J) D k a k) =
      fun e (_ : X.LocHistory J n) =>
        liftSpatialGrad (X.per k).step (fun x (_ : Unit) => liftAtSite a x) e () := by
    funext e q
    simp only [array, liftSpatialGrad, field_terminal]
  rw [he, squareNorm_const μ hp]

end SigmaModel.LiftPreliminary
