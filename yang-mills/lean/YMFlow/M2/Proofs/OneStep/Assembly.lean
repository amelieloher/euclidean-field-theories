module

public import YMFlow.M2.Proofs.OneStep.Pieces

/-!
# p.onestep, the assembly of the norm bound (09:456-458, 09:499)

The conclusion for `N ≥ 2` from p.comparison (with `n = 2q+1`), l.gaussaverage, l.torusmoment and three estimates
whose types are fixed here:
* `StepOneBound` (Step 1, 09:467-471): the difference of the two functions of Step 1 is of order `q + 1`
  (above a floor `β₀`);
* `StepThreeBound` (Step 3, 09:495-499): (e.coefficientchange) has the norm at most `C |λ_m| β_m^{-1/2+ε}`
  (above a floor);
* `SmallBetaBound` (09:456-458): below any floor the norm of (e.onestep) is bounded.
Above the floor: `‖(e.onestep)‖ ≤ ‖Ψ‖ + ‖Step 1‖ + ‖(e.coefficientchange)‖` (`onestep_decomp`), and
`|λ_m| ≤ ½ ‖G‖_2 ≤ ½ (‖Ψ‖_2 + ‖E𝓡_m‖_2 + ‖Step 1‖_2) ≤ C β_m^{-u+ε}` (Step 2, `abs_lambda_le_normD`, `gDeriv_eq`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **Step 1** (09:467-471): the difference of the two functions is of order `q + 1`, above a floor. -/
@[expose] def StepOneBound (Fd : PertFlow K q) (H : HaarChart N) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ β₀ C : ℝ, ∀ (F : Flow K) (m : ℕ) (_ : F.Def (m + 1)),
    β₀ ≤ F.βs m →
    normDOf (fun _ B es => coordDerivMax fun Xs => stepOneDeriv Fd F m H (2 * q + 1) B es Xs) (F.βs m) D ≤
      ENNReal.ofReal (C * F.βs m ^ (-((q : ℝ) + 1) + ε₁))

/-- **Step 3** (09:495-499): (e.coefficientchange) is `λ_m` times a function of order `1/2`, above a floor. -/
@[expose] def StepThreeBound (Fd : PertFlow K q) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ β₀ C : ℝ, ∀ (F : Flow K) (m : ℕ) (_ : F.Def (m + 1)),
    β₀ ≤ F.βs m →
    normDOf (fun _ B es => coordDerivMax fun Xs => stepThreeDeriv Fd F m B es Xs) (F.βs m) D ≤
      ENNReal.ofReal (C * |F.lambdaSeq q Fd.a m| * F.βs m ^ (-(1 : ℝ) / 2 + ε₁))

/-- **Bounded `β_m`** (09:456-458): below every floor the norm of (e.onestep) is bounded. -/
@[expose] def SmallBetaBound (Fd : PertFlow K q) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ β₀ : ℝ, ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
    IsCentredGaussianField P Z (scalarCov (Gseq K.params m)) → F.βs m ≤ β₀ →
    normDOf (fun _ B es => coordDerivMax fun Xs => onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs)
      (F.βs m) D ≤ ENNReal.ofReal C

/-- The norm (e.norm) is subadditive, with the domination only at the fields and orders it reads. -/
theorem normDOf_le_add3' {d d1 d2 d3 : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞} {β D : ℝ}
    (h : ∀ j ∈ Finset.range 3, ∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log β ^ D) →
      ∀ es : Fin (j + 1) → Link ℤ, d (j + 1) A es ≤ d1 (j + 1) A es + d2 (j + 1) A es + d3 (j + 1) A es) :
    normDOf d β D ≤ normDOf d1 β D + normDOf d2 β D + normDOf d3 β D := by
  unfold normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun A hA => iSup_le fun e₁ => ?_
  refine (ENNReal.tsum_le_tsum fun es => mul_le_mul_right (h j hj A hA _) _).trans ?_
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;>
    exact le_iSup₂_of_le j hj (le_iSup₂_of_le A hA (le_iSup_of_le e₁ le_rfl))

/-- `ofReal a + ofReal b + ofReal c ≤ ofReal (a + b + c)` for nonnegative numbers. -/
private theorem ofReal_add3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c = ENNReal.ofReal (a + b + c) := by
  rw [ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]

/-- **`|λ_m| ≤ C β_m^{-u+ε}`** (Step 2, 09:486), from p.comparison, l.gaussaverage and Step 1 at `D = 2`. -/
theorem abs_lambda_le_of (hN : 2 ≤ N) (hTM : TorusMoment.Stmt N ε K) (Fd : PertFlow K q) (H : HaarChart N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hΨ : psiNormD F m hm1 (Fd.W m) H (2 * q + 1) P Z 2 ≤ ENNReal.ofReal a)
    (hE : normDOf (fun _ B es => coordDerivMax fun Xs => ∑' p : F.RemIdx m q × (Fin _ → Link ℤ),
          remGaussTerm F m hm1.prev (Fd.W m) P Z (Jseq K.params m) B es Xs p.1 p.2) (F.βs m) 2 ≤
        ENNReal.ofReal b)
    (h1 : normDOf (fun _ B es => coordDerivMax fun Xs => stepOneDeriv Fd F m H (2 * q + 1) B es Xs)
        (F.βs m) 2 ≤ ENNReal.ofReal c) :
    |F.lambdaSeq q Fd.a m| ≤ (a + b + c) / 2 := by
  have hG : normDOf (gNormFn Fd F m hm1) (F.βs m) 2 ≤ ENNReal.ofReal (a + b + c) := by
    refine le_trans ?_ ((add_le_add (add_le_add hΨ hE) h1).trans_eq (ofReal_add3 ha hb hc))
    refine normDOf_le_add3 (fun j B es => coordDerivMax_add3 fun Xs => ?_) _ _
    exact gDeriv_eq hN Fd F m hm1 H (2 * q + 1) P Z B es Xs
  have hfin : normDOf (gNormFn Fd F m hm1) (F.βs m) 2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  have hl := abs_lambda_le_normD hTM Fd F m hm1 le_rfl hfin
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) hG
  linarith

end YMFlow.M2.Proofs.OneStep
