module

public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Statements.Exp.Prediction

/-!
# Prediction assemblies (x.s45.centre, l.exp.prediction/far, L1324–L1329, L1341–L1350,
L1361, L1378–L1395)

The estimates for sites and for rows can use separate thresholds. The assemblies make them
available at the same regular step.
-/

@[expose] public section

namespace SigmaModel

private theorem jetAt_mono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u N N' : ℝ} {f : Config G n → W} {V : Config G n}
    (h : JetAt r u f V N) (hle : N ≤ N') : JetAt r u f V N' :=
  ⟨h.1, fun m hm A hA => (h.2 m hm A hA).trans hle⟩

private theorem polynomial_mono {X K K' v : ℝ} {m m' : ℕ}
    (hX : 1 ≤ X) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') (hv : 0 ≤ v) :
    K * X ^ m * v ≤ K' * X ^ m' * v :=
  mul_le_mul_of_nonneg_right (mul_le_mul hKK' (pow_le_pow_right₀ hX hm)
    (pow_nonneg (zero_le_one.trans hX) _) (zero_le_one.trans (hK.trans hKK'))) hv

/-- Assemble the mean and row estimates at the same regular step. -/
theorem centreBounds (hMean : CentreMean.Stmt) (hRows : CentreRows.Stmt) :
    CentreBounds.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  refine (ForDiskSteps.and hn₂ (hMean n Cl hn hCl) (hRows n Cl hn hCl) ?_ ?_).mono hn₂ ?_
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hm hK hKK' h s o
    obtain ⟨hu, h⟩ := h s o
    exact ⟨hu, fun hB hGood x hx ho =>
      jetAt_mono (h hB hGood x hx ho) (polynomial_mono hX.big hm hK hKK' hu)⟩
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hm hK hKK' h s o
    obtain ⟨hu, h⟩ := h s o
    refine ⟨hu, fun hB hGood row hrow ho => ?_⟩
    obtain ⟨ha, hr⟩ := h hB hGood row hrow ho
    have hle := polynomial_mono hX.big hm hK hKK' hu
    exact ⟨jetAt_mono ha hle, jetAt_mono hr hle⟩
  · intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hData hR s o hB hGood
    obtain ⟨hm, hr⟩ := h 𝕜 G G' X r δ κ hData hR
    exact ⟨(hm s o).2 hB hGood, (hr s o).2 hB hGood⟩

private theorem farEnvelope_mono (X : StepData) {m m' : ℕ} {K K' : ℝ}
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') :
    K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) ≤
      K' * X.big ^ m' * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K')) := by
  refine (polynomial_mono hX hm hK hKK' (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.exp_le_exp.2 ?_))
      (mul_nonneg (zero_le_one.trans (hK.trans hKK')) (pow_nonneg (zero_le_one.trans hX) _)))
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hKK')

/-- Assemble the predictor comparison and the residual cancellation. -/
theorem farBounds (hPred : FarPrediction.Stmt) (hRes : FarResidual.Stmt) :
    FarBounds.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  refine (ForDiskSteps.and hn₂ (hPred n Cl hn hCl) (hRes n Cl hn hCl) ?_ ?_).mono hn₂ ?_
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hm hK hKK' h s o hB hg hfar
    dsimp only
    intro x hx
    obtain ⟨hs, hj⟩ := h s o hB hg hfar x hx
    have hle := farEnvelope_mono X.toStepData hX.big hm hK hKK'
    exact ⟨hs, hj.1, fun j hjr A hA => (hj.2.1 j hjr A hA).trans hle,
      fun j hjr A hA => (hj.2.2 j hjr A hA).trans hle⟩
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hm hK hKK' h s o hB hg hfar
    dsimp only
    intro row hr
    exact jetAt_mono (h s o hB hg hfar row hr) (farEnvelope_mono X.toStepData hX.big hm hK hKK')
  · intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hData hR s o hB hg hfar
    obtain ⟨hp, hr⟩ := h 𝕜 G G' X r δ κ hData hR
    exact ⟨hp s o hB hg hfar, hr s o hB hg hfar⟩

/-- Assemble the fourth-order square error (L1370–L1376) from the chart remainders and the
mixed product rule. -/
theorem squareError (hS : LargeStep.Stmt) (hT : SquareErrorTangent.Stmt)
    (hN : SquareErrorNormal.Stmt) (hC : SquareErrorContraction.Stmt) : SquareError.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨C, hC₀, hC⟩ := hC 8
  have h := ForDiskSteps.and hn₂ (hT n Cl hn hCl) (hN n Cl hn hCl) ?tangentMono ?normalMono
  case tangentMono =>
    intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hm hK hKK' h s o
    obtain ⟨hu, h⟩ := h s o
    refine ⟨hu, fun hB hg hs hf row hr ho => ?_⟩
    obtain ⟨h₁, h₂⟩ := h hB hg hs hf row hr ho
    exact ⟨jetAt_mono h₁ (polynomial_mono hX.big hm hK hKK' (pow_nonneg hu 3)),
      jetAt_mono h₂ (polynomial_mono hX.big hm hK hKK' hu)⟩
  case normalMono =>
    intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hm hK hKK' h s o
    obtain ⟨hu, h⟩ := h s o
    refine ⟨hu, fun hB hg hs hf row hr ho => ?_⟩
    obtain ⟨h₁, h₂⟩ := h hB hg hs hf row hr ho
    have hle := polynomial_mono hX.big hm hK hKK' (pow_nonneg hu 2)
    exact ⟨jetAt_mono h₁ hle, jetAt_mono h₂ hle⟩
  refine Uniformly.step hS hn h (fun _ => 0) (fun m => 2 * m)
    (fun _ _ => 1) (fun _ K => C * K ^ 2) ?_ ?_
  · intro m K hK
    exact one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hK)
  · intro m K X₀ hK hLarge h 𝕜 _ G G' _ _ X r δ κ hData hR s o
    dsimp only
    intro hB hg hs hf row hr ho
    have hKK' : K ≤ C * K ^ 2 :=
      (le_self_pow₀ hK (by decide : (2 : ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (sq_nonneg K) hC₀)
    obtain ⟨ht, hn'⟩ := h 𝕜 G G' X r δ κ hData (hR.mono hKK')
    obtain ⟨hu, ht⟩ := ht s o
    obtain ⟨h₁, h₂⟩ := ht hB hg hs hf row hr ho
    obtain ⟨h₃, h₄⟩ := (hn' s o).2 hB hg hs hf row hr ho
    have hbig : 1 ≤ X.big := hData.symm ▸ hLarge.normal.big
    have hb := mul_nonneg (zero_le_one.trans hK) (pow_nonneg (zero_le_one.trans hbig) m)
    have hSquare := hC n G' (s.V o) s.V _ _ X.u' X.u (K * X.big ^ m) hu hb h₁ h₂ h₃ h₄
    rw [mul_pow, ← pow_mul, mul_comm m 2, ← mul_assoc C (K ^ 2)] at hSquare
    exact hSquare

end SigmaModel

