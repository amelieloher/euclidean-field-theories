module

public import SigmaModel.Proofs.Pin.Growth.Bound
public import SigmaModel.Proofs.Lift.ErrorApprox.Smooth
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra
public import SigmaModel.Proofs.Loc.History.Marginals

/-! Regularity and conversion of the mixed and lag moments for L4674–L4682. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinGrowthProof

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
  {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
  {p : ℝ}
variable (R X k A)

omit [NeZero L] in
/-- The conditional action is smooth in the input configuration. -/
theorem conditional_smooth (hn : 3 ≤ n) {Ag : ℕ → ℝ}
    (hr : ∀ j < J, (R.grid j).IsRegular Ag ∧ 0 < R.strength j)
    (i : Fin J) (V : Config (X.Grp (i.val+1)) n) :
    PinSmooth (X.pinConditionalAction R.grid R.strength R.beta i V) := by
  obtain ⟨F,hF,hEq⟩ := LiftErrorApproxProof.marginal_action_extension hn X
    R.grid R.strength R.beta Ag i.val (fun j hj => hr j (hj.trans i.isLt))
  let t := LocDerivative.ambientTransition (n := n) X (R.grid i) (R.strength i) i
  have ht := LocDerivative.ambientTransition_smooth (n := n) X BlockKernel.proof
    (by omega : 2 ≤ n) (hr i i.isLt).1 (hr i i.isLt).2 i
  have hp (z : (X.Grp (i.val+1) → Amb n) × (X.Grp i → Amb n)) : 0 < t z := by
    unfold t LocDerivative.ambientTransition
    exact Finset.prod_pos fun _ _ => LocDerivative.blockKernel_pos (by omega)
      (hr i i.isLt).1 _ _ _
  refine ⟨fun z => F z - Real.log (t (Bg.ambientConfig V,z)), ?_, ?_⟩
  · exact hF.sub ((ht.comp (contDiff_const.prodMk contDiff_id)).log
      (fun z => (hp (Bg.ambientConfig V,z)).ne'))
  · intro q
    dsimp only
    rw [hEq q]
    rfl

private theorem created_alternating {i : ℕ} (h : PinPatchCoefficients (R.lift i) R.order X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) (hT : PinPair (X.Grp (i+1)) n) :
    PinAlternating ((R.lift i).pinLocal R.order X i q V hT.1 hT.2) := by
  intro a b
  simp only [LiftStepData.pinLocal, Matrix.of_apply]
  have h₁ : (∑ x, hT.1 x * (R.lift i).pinLocalTensor R.order X i q V (.inl x) a b) =
      -(∑ x, hT.1 x * (R.lift i).pinLocalTensor R.order X i q V (.inl x) b a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [((h (.inl x)).1 q V).1 a b, mul_neg]
  have h₂ : (∑ x, ∑ y, hT.2 x y * (R.lift i).pinLocalTensor R.order X i q V (.inr (x,y)) a b) =
      -(∑ x, ∑ y, hT.2 x y * (R.lift i).pinLocalTensor R.order X i q V (.inr (x,y)) b a) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [((h (.inr (x,y))).1 q V).1 a b, mul_neg]
  rw [h₁,h₂]
  ring

/-- The tensor recursion preserves alternation, starting from the zero tensor. -/
theorem recursion_alternates (h : ∀ i < k.val, PinPatchCoefficients (R.lift i) R.order X i)
    : ∀ i ≤ k.val, ∀ q, PinAlternating (R.atLevel X k A i q).2 := by
  have aux : ∀ d i, i+d = k.val → ∀ q, PinAlternating (R.atLevel X k A i q).2 := by
    intro d
    induction d with
    | zero =>
      intro i hi q
      have he : i = k.val := by omega
      subst i
      rw [PinRun.atLevel_top]
      intro a b
      simp
    | succ d ih =>
      intro i hi q
      let j : Fin J := ⟨i, by omega⟩
      have hj : j.val < k.val := by dsimp [j]; omega
      have ha := ih (i+1) (by omega) q
      rw [PinRun.atLevel_step X R k A j hj q]
      let T := R.atLevel X k A (i+1) q
      let C := (R.lift i).pinLocal R.order X i (q j.castSucc) (q j.succ) T.1 T.2
      let U := (R.lift i).kernel X i (q j.castSucc) (q j.succ)
      have hC := created_alternating (R := R) (X := X) (h i (by omega)) (q j.castSucc) (q j.succ) T
      change PinAlternating C at hC
      have hT := CostLiftTwo.tensor_alternating U T.2 ha
      intro a b
      change C a b + liftTensor U T.2 a b = -(C b a + liftTensor U T.2 b a)
      rw [hC a b, hT a b]
      ring
  intro i hi
  exact aux (k.val-i) i (by omega)

variable {R X k A}

/-- At the last level the mixed gradient is the zero field. -/
theorem terminal_mixed :
    tensorGrad (R := R) (X := X) (k := k) (A := A) k = 0 := by
  funext e q
  unfold tensorGrad
  rw [PinRun.atLevel_top]
  simp [pinMixedGrad, pinBlock]

/-- Absorb division by the next stiffness using its adjacent ratio. -/
theorem next_mixed_bound {b b' M M' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hRatio : b/2 ≤ b') (hM : 0 ≤ M) (hM' : 2*M ≤ M')
    {P Q G : ℝ≥0∞} (hP : P ≤ Q) (hQ : Q ≠ ⊤)
    (hG : ENNReal.ofReal b' * G ≤ ENNReal.ofReal M * P) :
    G ≤ ENNReal.ofReal (M' * spinNoise b^2 * Q.toReal) := by
  have hbInv : b'⁻¹ ≤ 2*b⁻¹ := by
    have hl := inv_le_inv₀ hb' (by positivity : 0 < b/2)
    have ht := hl.mpr hRatio
    rw [inv_div] at ht
    simpa [div_eq_mul_inv] using ht
  have hInv : ENNReal.ofReal b'⁻¹ * ENNReal.ofReal b' = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb'.le), inv_mul_cancel₀ hb'.ne',
      ENNReal.ofReal_one]
  calc
    G = ENNReal.ofReal b'⁻¹ * (ENNReal.ofReal b' * G) := by rw [← mul_assoc,hInv,one_mul]
    _ ≤ ENNReal.ofReal b'⁻¹ * (ENNReal.ofReal M * Q) := by
      exact mul_le_mul_right (hG.trans (mul_le_mul_right hP _)) _
    _ = ENNReal.ofReal (b'⁻¹*M*Q.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hQ]
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb'.le)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [SpinPredictionBounds.noise_sq hb]
      exact mul_le_mul_of_nonneg_right
        (calc b'⁻¹*M ≤ 2*b⁻¹*M := mul_le_mul_of_nonneg_right hbInv hM
              _ = 2*M*b⁻¹ := by ring
              _ ≤ M'*b⁻¹ := mul_le_mul_of_nonneg_right hM' (inv_nonneg.mpr hb.le))
        ENNReal.toReal_nonneg

end SigmaModel.PinGrowthProof
