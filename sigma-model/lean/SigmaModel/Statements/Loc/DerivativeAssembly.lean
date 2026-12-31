module

public import SigmaModel.Statements.Loc.Derivatives

/-! p.loc.derivatives/i–ii (L2858–L2870, L2873–L3021).
The two estimates give the proposition with a common side and decay exponent. -/

@[expose] public section

namespace SigmaModel

/-- Increasing the exponent strengthens the hypotheses on the two sides. -/
theorem LocDerivativeSides.of_le {D D' t w : ℕ} {b : ℝ} (hD : D ≤ D') (hb : 1 ≤ b)
    (h : LocDerivativeSides D' t w b) : LocDerivativeSides D t w b := by
  have hp := pow_le_pow_right₀ hb (Nat.add_le_add_right hD 2)
  exact ⟨h.1, h.2.1, hp.trans h.2.2.1, hp.trans h.2.2.2⟩

/-- The near estimate is monotone in its side exponent. -/
theorem LocDerivativeNear.mono {D D' : ℕ} (hD : D ≤ D') (near : LocDerivativeNear.AtExponent D) :
    LocDerivativeNear.AtExponent D' := by
  intro n L _ hn hL K φ A CL σ hK P Dlog hP
  obtain ⟨c, C, hc, hC, h⟩ := near n L hn hL K φ A CL σ hK P Dlog hP
  refine ⟨c, C, hc, hC, fun sites hsites => ?_⟩
  obtain ⟨Cs, b₀, hCs, hb₀, h⟩ := h sites hsites
  refine ⟨Cs, b₀, hCs, hb₀, ?_⟩
  intro s β b B Y i t w _ _ hb0 hb1 hrange hin hb hrem hB hs
  exact h s β b B Y i t w hb0 hb1 hrange hin hb hrem hB
    (LocDerivativeSides.of_le hD (hb₀.le.trans hb) hs)

/-- Increasing the distant exponent both raises the distance threshold and weakens the bound. -/
theorem LocDerivativeFar.mono {D D' : ℕ} (hD : D ≤ D') (far : LocDerivativeFar.AtExponent D) :
    LocDerivativeFar.AtExponent D' := by
  intro n L _ hn hL K φ A CL σ hK P Dlog hP r p hr hp
  obtain ⟨c, C, b₀, hc, hC, hb₀, h⟩ := far n L hn hL K φ A CL σ hK P Dlog hP r p hr hp
  refine ⟨c, C, b₀, hc, hC, hb₀, ?_⟩
  intro s β b Y i t w _ _ hb0 hb1 hrange hin hb hs X hav T μ U word l hw hu hdist hl
  have hb1' : 1 ≤ b i := hb₀.le.trans hb
  have hpow := pow_le_pow_right₀ hb1' (Nat.add_le_add_right hD 1)
  have hnorm := h s β b Y i t w hb0 hb1 hrange hin hb
    (LocDerivativeSides.of_le hD hb1' hs) hav word l hw hu hdist (hpow.trans hl)
  refine hnorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
  apply Real.exp_le_exp.mpr
  have hpos : 0 < b i ^ D := pow_pos (zero_lt_one.trans_le hb1') _
  have hpos' : 0 < b i ^ D' := pow_pos (zero_lt_one.trans_le hb1') _
  have hnum : -c * (l : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) (Nat.cast_nonneg l)
  apply (div_le_div_iff₀ hpos hpos').mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ hb1' hD) hnum

/-- Take the maximum of the two fixed exponents before choosing the derivative and moment orders. -/
theorem locDerivativesAssembly (near : LocDerivativeNear.Stmt) (far : LocDerivativeFar.Stmt) :
    LocDerivatives.Stmt := by
  obtain ⟨D, hD, hn⟩ := near
  obtain ⟨D', _, hf⟩ := far
  exact ⟨max D D', hD.trans (le_max_left _ _), LocDerivativeNear.mono (le_max_left _ _) hn,
    LocDerivativeFar.mono (le_max_right _ _) hf⟩

end SigmaModel
