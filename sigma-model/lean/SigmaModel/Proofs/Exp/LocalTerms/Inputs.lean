module

public import SigmaModel.Statements.Exp.PredictionAssembly
public import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-! # The three local estimates at common step constants (L1342–L1355, L1592–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

open SquareNormal

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] def SquareAt (m : ℕ) (K : ℝ) : Prop :=
  ∀ (s : StepState n G G') (o : G'),
    wide X.g X.T' X.M 1 {o} ⊆ s.B →
    X.IsGood s (wide X.g X.T' X.M 1 {o}) → X.IsSmall s (wide X.g X.T' X.M 1 {o}) →
      (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
        X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
      ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
        JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V (K * X.big ^ m * X.u ^ 4)

@[expose] def ResidualAt (m : ℕ) (K : ℝ) : Prop :=
  ∀ (s : StepState n G G') (o : G'),
    wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
    ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
      ∀ h, X.IsRowAt h o → JetAt 8 X.u' (fun V => X.resid {s with V := V} h) s.V
        (K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)))

@[expose] def OtherTermsAt (m : ℕ) (K : ℝ) : Prop :=
  ∀ (s : StepState n G G') (o : G'),
    wide X.g X.T' X.M 1 {o} ⊆ s.B →
    X.IsGood s (wide X.g X.T' X.M 1 {o}) → X.IsSmall s (wide X.g X.T' X.M 1 {o}) →
      (∀ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o ≠ 0 →
        JetAt 8 X.u' (fun V => X.bondFar {s with V := V} f) s.V
          (K * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K)))) ∧
      ∀ y : X.T'.plaquettesIn s.B, cornerWeight X.T' y.1 o ≠ 0 →
        JetAt 8 X.u' (fun V => X.plaquetteFar {s with V := V} y) s.V
          (K * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K)))

structure LocalInputs (m : ℕ) (K : ℝ) : Prop where
  square : SquareAt X m K
  residual : ResidualAt X m K
  other : OtherTermsAt X m K

private theorem envelope_mono (X : StepData) {m m' : ℕ} {K K' : ℝ}
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K')
    {v : ℝ} (hv : 0 ≤ v) :
    K * X.big ^ m * v ≤ K' * X.big ^ m' * v :=
  mul_le_mul_of_nonneg_right (mul_le_mul hKK' (pow_le_pow_right₀ hX hm)
    (pow_nonneg (zero_le_one.trans hX) _) (zero_le_one.trans (hK.trans hKK'))) hv

private theorem tail_envelope_mono (X : StepData) {m m' : ℕ} {K K' : ℝ}
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') {v : ℝ}
    (hv : 0 ≤ v) :
    K * X.big ^ m * (v + Real.exp (-(X.M : ℝ) / K)) ≤
      K' * X.big ^ m' * (v + Real.exp (-(X.M : ℝ) / K')) := by
  refine (envelope_mono X hX hm hK hKK' (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans (hK.trans hKK'))
    (pow_nonneg (zero_le_one.trans hX) _))
  apply add_le_add_right
  rw [Real.exp_le_exp, neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hKK')

theorem SquareAt.mono {m m' : ℕ} {K K' : ℝ} (h : SquareAt X m K)
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') :
    SquareAt X m' K' := by
  intro s o hB hG hS hfix h' hh ho
  exact jet_mono (h s o hB hG hS hfix h' hh ho)
    (envelope_mono X.toStepData hX hm hK hKK' (by positivity))

theorem ResidualAt.mono {m m' : ℕ} {K K' : ℝ} (h : ResidualAt X m K)
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') :
    ResidualAt X m' K' := by
  intro s o hB hG hn h' ho
  exact jet_mono (h s o hB hG hn h' ho)
    (tail_envelope_mono X.toStepData hX hm hK hKK' (by positivity))

theorem OtherTermsAt.mono {m m' : ℕ} {K K' : ℝ} (h : OtherTermsAt X m K)
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') :
    OtherTermsAt X m' K' := by
  intro s o hB hG hS
  have he := tail_envelope_mono X.toStepData hX hm hK hKK'
    (show 0 ≤ X.u ^ 4 by positivity)
  exact ⟨fun f hf => jet_mono ((h s o hB hG hS).1 f hf) he,
    fun y hy => jet_mono ((h s o hB hG hS).2 y hy) he⟩

theorem LocalInputs.mono {m m' : ℕ} {K K' : ℝ} (h : LocalInputs X m K)
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 1 ≤ K) (hKK' : K ≤ K') :
    LocalInputs X m' K' :=
  ⟨h.square.mono X hX hm hK hKK', h.residual.mono X hX hm hK hKK',
    h.other.mono X hX hm hK hKK'⟩

theorem common_inputs (hSquare : SquareError.Stmt) (hFar : FarBounds.Stmt)
    (hTerms : TermsSmall.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun m K _ _ _ X => LocalInputs X m K := by
  have hn₂ : 2 ≤ n := by omega
  have hS : ForDiskSteps n Cl fun m K _ _ _ X => SquareAt X m K :=
    hSquare n Cl hn hCl
  have hF : ForDiskSteps n Cl fun m K _ _ _ X => ResidualAt X m K := by
    refine (hFar n Cl hn hCl).mono hn₂ ?_
    intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR s o hB hG hn'
    exact (h 𝕜 G G' X r δ κ hX hR s o hB hG hn').2
  have hT : ForDiskSteps n Cl fun m K _ _ _ X => OtherTermsAt X m K :=
    hTerms n Cl hn hCl
  have hSm : IsMonotoneForDiskSteps n (fun m K _ _ _ X => SquareAt X m K) :=
    fun _ _ _ _ _ _ X _ _ _ _ _ _ _ hN _ hm hK hKK' h => h.mono X hN.big hm hK hKK'
  have hFm : IsMonotoneForDiskSteps n (fun m K _ _ _ X => ResidualAt X m K) :=
    fun _ _ _ _ _ _ X _ _ _ _ _ _ _ hN _ hm hK hKK' h => h.mono X hN.big hm hK hKK'
  have hTm : IsMonotoneForDiskSteps n (fun m K _ _ _ X => OtherTermsAt X m K) :=
    fun _ _ _ _ _ _ X _ _ _ _ _ _ _ hN _ hm hK hKK' h => h.mono X hN.big hm hK hKK'
  have hSF : ForDiskSteps n Cl fun m K _ _ _ X => SquareAt X m K ∧ ResidualAt X m K :=
    ForDiskSteps.and hn₂ hS hF hSm hFm
  have hSFT : ForDiskSteps n Cl fun m K _ _ _ X =>
      (SquareAt X m K ∧ ResidualAt X m K) ∧ OtherTermsAt X m K :=
    ForDiskSteps.and hn₂ hSF hT (IsMonotoneForDiskSteps.and hSm hFm) hTm
  exact hSFT.mono hn₂ (fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR =>
    let ⟨⟨hs, hf⟩, ht⟩ := h 𝕜 G G' X r δ κ hX hR
    ⟨hs, hf, ht⟩)

end SigmaModel.ExpLocalTerms
