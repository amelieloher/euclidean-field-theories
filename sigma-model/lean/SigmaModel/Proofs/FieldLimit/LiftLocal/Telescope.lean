module

public import SigmaModel.Statements.FieldLimit.LiftLocal
public import SigmaModel.Proofs.Cost.LiftOne.Fields
public import SigmaModel.Proofs.Lift.Products.Gradient
public import SigmaModel.Proofs.Cost.Copied.Fields

/-! FieldLiftLocal, L8004–L8012: the lift telescope in absolute levels. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

/-- The Point and Cost absolute-index products yield the same rotation array. -/
theorem pointLiftedArray_eq_lifted (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {i k : ℕ} (hik : i ≤ k) (A : LiftLabel (X.Grp k) n → ℝ) :
    X.pointLiftedArray D q i k hik A =
      fun a => lifted D k (fun b (_ : X.LocHistory J n) => A b) i a q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = i+m := ⟨k-i, by omega⟩
  unfold TorusChain.pointLiftedArray lifted
  rw [pinProduct_depth D q i m]
  have e (l : ℕ) (hl : l = m) (h : i + m = i + l) :
      X.liftHistoryProduct D i l q *ᵥ
        cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) h) A =
        X.liftHistoryProduct D i m q *ᵥ A := by
    subst l
    rfl
  exact e _ (by omega) (by omega)

/-- The mixed norm of a copy defect is controlled by the top spatial gradient. -/
theorem delta_gradient (n : ℕ) (ρ H : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (φ : ℝ → ℝ), IsBump φ → 2 ≤ L →
    ∀ (X : TorusChain) (J k : ℕ), k ≤ J →
    let g := fun _ => ordinaryGrid φ L
    X.IsCompatible g k → ∀ D : ℕ → LiftStepData n L,
    (∀ i < k, LiftSmoothKernel ((D i).kernel X i)) →
    (∀ i < k, LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H) →
    ∀ (μ : Measure (X.LocHistory J n)) (p : ℝ), 1 ≤ p →
    ∀ F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ,
    (∀ a, MemLp (F a) (ENNReal.ofReal p) μ) →
    ∀ i < k, (∀ x, MemLp (fun q => liftAtSite (fun a => delta D g k F i a q) x)
      (ENNReal.ofReal p) μ) ∧
      Bg.MixedNorm.squareNorm μ p (fun x q => liftAtSite (fun a => delta D g k F i a q) x)
        ≤ C * ρ ^ (k-i-1) * (L : ℝ) ^ (k-i) *
          Bg.MixedNorm.squareNorm μ p
            (liftSpatialGrad (X.per k).step (fun x q => liftAtSite (fun a => F a q) x)) := by
  obtain ⟨C, hC, hnorm⟩ := LiftCopyGradient.proof n ρ H hρ hρ' hH
  refine ⟨C, hC, ?_⟩
  intro L _ φ hφ hL X J k hk g hc D hs hm μ p hp F hf i hi
  obtain ⟨m, rfl⟩ : ∃ m, k = i+(m+1) := ⟨k-i-1, by omega⟩
  let U := kernelPrefix (X := X) D (i+(m+1))
  let V := fun q : X.LocHistory J n => X.liftHistoryStep D q
  let V' := fun q : X.LocHistory J n => fun j => U j (readLevel q j) (readLevel q (j+1))
  have hm' : ∀ j ∈ Finset.Ico i (i+(m+1)), LiftStepMajorized X (g j) j
      (U j) ρ H := by
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2
    simpa [U, kernelPrefix, hj'] using hm j hj'
  obtain ⟨hlp, hb⟩ := hnorm φ L hφ hL X i m hc U hm' μ p
    (fun j q => readLevel q j) hp (kernelPrefix_measurable D _ hs)
    (fun q a => F a q) hf
  have hfull (q : X.LocHistory J n) :
      X.liftProduct (V' q) i (m+1) = X.liftProduct (V q) i (m+1) :=
    product_congr _ _ i (m+1) fun j hj =>
      kernelPrefix_eq D hk (Finset.mem_Ico.mp hj).2 q
  have htail (q : X.LocHistory J n) :
      X.liftTailCopy g (V' q) i m = X.liftTailCopy g (V q) i m := by
    unfold TorusChain.liftTailCopy
    rw [product_congr (V' q) (V q) (i+1) m (fun j hj =>
      kernelPrefix_eq D hk (by have := (Finset.mem_Ico.mp hj).2; omega) q)]
  have he (q : X.LocHistory J n) :
      (X.liftProduct (V' q) i (m+1) - X.liftTailCopy g (V' q) i m) *ᵥ
        (fun a => F a q) = fun a => delta D g (i+(m+1)) F i a q := by
    rw [hfull, htail]
    funext a
    exact (delta_depth D g i m (ordinaryGrid_isLawful φ (by omega))
      (hc i (by omega)) F a q).symm
  change (∀ x, MemLp (fun q => liftAtSite
    ((X.liftProduct (V' q) i (m+1) - X.liftTailCopy g (V' q) i m) *ᵥ
      (fun a => F a q)) x) (ENNReal.ofReal p) μ) at hlp
  change Bg.MixedNorm.squareNorm μ p (fun x q => liftAtSite
    ((X.liftProduct (V' q) i (m+1) - X.liftTailCopy g (V' q) i m) *ᵥ
      (fun a => F a q)) x) ≤ _ at hb
  simp_rw [he] at hlp hb
  rw [show i+(m+1)-i-1 = m by omega, show i+(m+1)-i = m+1 by omega]
  exact ⟨hlp, hb⟩

/-- The forward hat of a lifted array in Point agrees with the one-form hat. -/
theorem pointLifted_eq_pinHat (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (k : ℕ) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) :
    (fun q => FormCalc.oneArr (fun x i =>
      X.pointLifted g b (fun h => X.pointLiftedArray D h 0 k (Nat.zero_le _)) A q x i)) =
      X.pinHatOne D g b k A := by
  funext q I
  unfold TorusChain.pointLifted TorusChain.pinHatOne FormCalc.oneArr pinOne
  change X.liftHat g b (fun h =>
    liftGenerator (X.pointLiftedArray D h 0 k (Nat.zero_le _) (A h)) (I 0).1
      (h 0 (I 0).1) (I 0).2) q =
    X.liftHat g b (fun h =>
      liftGenerator (X.pinProduct D 0 k h *ᵥ A h) (I 0).1
        (h 0 (I 0).1) (I 0).2) q
  congr 1
  funext h
  rw [pointLiftedArray_eq_lifted]
  rfl

end SigmaModel.FieldLiftLocalAux
