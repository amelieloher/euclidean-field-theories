module

public import SigmaModel.Statements.Grad.Weights

/-!
# Division of `GradWeightStripStep`
P2:L3250–3297. Column replacement, mass defect, sigma defect and folding; the diagonal addition
is small for large strength.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

noncomputable section

/-- The hypotheses of `GradWeightStripStep.Stmt` on the kernels and the incoming weights. -/
def GradStripInput (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ)
    (a B A D α rate aW BW Bp s : ℝ) : Prop :=
  IsBump φ ∧ gb.L = g.L ∧ gb.remainder = 0 ∧ g.fine ≤ gb.fine ∧
  GradPlaneInput g φ (planeFold g.fine K) K C a B ∧
  GradPlaneInput gb φ (planeFold gb.fine Kb) Kb Cb a B ∧
  ((∀ x y z, Kb (x+z) (y+z) = Kb x y) ∧ Summable (fun z => |Kb 0 z|)) ∧
  (∀ x Y z, gb.liftP φ Cb (x+g.L • z) (Y+z) = gb.liftP φ Cb x Y) ∧
  (∀ x y, |K x y-Kb x y| ≤ A/(g.L : ℝ) *
    (Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x)/g.L) +
      D*Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x))) *
      Real.exp (-rate*stepNorm (x-y))) ∧
  Stiff.PredictionComparison g gb φ C Cb α a Bp ∧
  PlanePeriodic g W ∧ (∀ x y z, Wb (x+z) (y+z) = Wb x y) ∧
  (∀ x y, W x y = W y x ∧ Wb x y = Wb y x) ∧
  (∀ x, HasSum (Wb x) 1) ∧
  (∀ x, Summable (fun y => Real.exp (aW*stepNorm (x-y))*|Wb x y|) ∧
    (∑' y, Real.exp (aW*stepNorm (x-y))*|Wb x y|) ≤ BW) ∧
  ∀ x y, |W x y-Wb x y| ≤ (g.L : ℝ)^(-(1/4 : ℝ))*
    gradCutWeight g.fine x * Real.exp (-s*stepNorm (x-y))

/-- Replacement of both columns and of the incoming weights. P2:L3258–3272. -/
def GradStripColumns.Stmt : Prop :=
  ∀ a B A D α rate aW BW Bp : ℝ, 0 < a → 0 < B → 0 < A → 0 < D → 0 < α → 0 < rate →
    0 < aW → 0 < BW → 0 < Bp →
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < aW ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ), L₀ ≤ g.L →
      GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s →
      ∀ Y Z, |planeWeightPush g.L (g.liftP φ C) W Y Z-planeWeightPush g.L (gb.liftP φ Cb) Wb Y Z| ≤
        (g.L : ℝ)^(-(1/4 : ℝ))/2*gradCutWeight g.coarse Y*Real.exp (-s*stepNorm (Y-Z))

/-- The mass of the transported weights before the diagonal addition. P2:L3272. The constant may
depend on `L`, whereas the text has `C_s L^(-1/2)`. -/
def GradStripMass.Stmt : Prop :=
  ∀ a B A D α rate aW BW Bp : ℝ, 0 < a → 0 < B → 0 < A → 0 < D → 0 < α → 0 < rate →
    0 < aW → 0 < BW → 0 < Bp →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∃ Cm : ℝ, 0 < Cm ∧
    ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ), g.L = L →
      GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s →
      ∀ Y : Lattice, |rowMass (pushWeight g.L (g.P φ (planeFold g.fine K)) (planeFold g.fine W))
          ((Periods.square g.coarse g.coarse).proj Y)-1| ≤ Cm*gradCutWeight g.coarse Y

/-- The covariance term against the trace of the reference grid. P2:L3274–3292. -/
def GradStripSigma.Stmt : Prop :=
  ∀ a B A D α rate aW BW Bp : ℝ, 0 < a → 0 < B → 0 < A → 0 < D → 0 < α → 0 < rate →
    0 < aW → 0 < BW → 0 < Bp →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ), g.L = L →
      GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s →
      ∀ Y : Lattice, |sigma g (planeFold g.fine W) (planeFold g.fine C)
          ((Periods.square g.coarse g.coarse).proj Y)+
        traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb)| ≤ Cs*gradCutWeight g.coarse Y

/-- Folding of the products and of the periodic diagonal addition. P2:L3228–3229. -/
def GradStripFold.Stmt : Prop :=
  ∀ a B A D α rate aW BW Bp : ℝ, 0 < a → 0 < B → 0 < A → 0 < D → 0 < α → 0 < rate →
    0 < aW → 0 < BW → 0 < Bp →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ), L₀ ≤ g.L →
      GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s →
      planeFold gb.coarse (planeWeightPush g.L (gb.liftP φ Cb) Wb) =
        pushWeight g.L (gb.P φ (planeFold gb.fine Kb)) (planeFold gb.fine Wb) ∧
      ∀ δ : Matrix g.Y g.Y ℝ,
        planeFold g.coarse (fun Y Z => planeWeightPush g.L (g.liftP φ C) W Y Z + if Y = Z then
          δ ((Periods.square g.coarse g.coarse).proj Y)
            ((Periods.square g.coarse g.coarse).proj Y) else 0) =
          pushWeight g.L (g.P φ (planeFold g.fine K)) (planeFold g.fine W) +
            Matrix.diagonal fun Y => δ Y Y

/-- Assembly of one step of the strip induction. -/
theorem gradWeightStripStep_of (col : GradStripColumns.Stmt) (mass : GradStripMass.Stmt)
    (sig : GradStripSigma.Stmt) (fold : GradStripFold.Stmt) : GradWeightStripStep.Stmt := by
  intro n hn a B A D α rate aW BW Bp ha hB hA hD hα hr haW hBW hBp
  obtain ⟨s₁,hs₁,hs₁',col⟩ := col a B A D α rate aW BW Bp ha hB hA hD hα hr haW hBW hBp
  obtain ⟨s₂,hs₂,mass⟩ := mass a B A D α rate aW BW Bp ha hB hA hD hα hr haW hBW hBp
  obtain ⟨s₃,hs₃,sig⟩ := sig a B A D α rate aW BW Bp ha hB hA hD hα hr haW hBW hBp
  obtain ⟨s₄,hs₄,fold⟩ := fold a B A D α rate aW BW Bp ha hB hA hD hα hr haW hBW hBp
  let s := min s₁ (min s₂ (min s₃ s₄))
  have hs : 0 < s := by positivity
  obtain ⟨L₁,hL₁,col⟩ := col s hs (min_le_left _ _)
  obtain ⟨L₂,hL₂,mass⟩ := mass s hs ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨L₃,hL₃,sig⟩ := sig s hs
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨L₄,hL₄,fold⟩ := fold s hs
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨s,hs,(min_le_left _ _).trans_lt hs₁',max L₁ (max L₂ (max L₃ L₄)),by omega,
    fun L hL Ct hCt => ?_⟩
  obtain ⟨Cm,hCm,mass⟩ := mass L (by omega)
  obtain ⟨Cs,hCs,sig⟩ := sig L (by omega)
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hq : 0 < (L:ℝ)^(-(1/4 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hn2 : (1:ℝ) ≤ (n:ℝ)-2 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨max 1 (4*((n:ℝ)-2)*(Cs+Ct*Cm)/(L:ℝ)^(-(1/4 : ℝ))),le_max_left _ _,?_⟩
  intro g gb φ hφ hgL hgbL hrem hle K Kb C Cb W Wb h1 h2 h3 hs3 h4 h5 h6 h7 h8 h9 h10 h11 h12 b hb
    cf hc0 hc1 hlam W₀ Wb' D' W'
  subst hgL
  have hin : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s :=
    ⟨hφ,hgbL,hrem,hle,h1,h2,⟨h3,hs3⟩,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  have col := col g gb φ K Kb C Cb W Wb (by omega) hin
  have mass := mass g gb φ K Kb C Cb W Wb rfl hin
  have sig := sig g gb φ K Kb C Cb W Wb rfl hin
  obtain ⟨f1,f2⟩ := fold g gb φ K Kb C Cb W Wb (by omega) hin
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb2 : 4*((n:ℝ)-2)*(Cs+Ct*Cm) ≤ b*(g.L:ℝ)^(-(1/4 : ℝ)) :=
    (div_le_iff₀ hq).mp ((le_max_right _ _).trans hb)
  have hD' : ∀ Y, D' Y Y = ((n:ℝ)-2)/(b*lambda n b cf)*
      max 0 (sigma g (planeFold g.fine W) (planeFold g.fine C) Y+cf*rowMass
        (pushWeight g.L (g.P φ (planeFold g.fine K)) (planeFold g.fine W)) Y) := by
    intro Y
    simp only [D',correctedWeight,Matrix.diagonal_apply_eq,add_sub_cancel_left]
  have hDb : ∀ Y : Lattice, |D' ((Periods.square g.coarse g.coarse).proj Y)
      ((Periods.square g.coarse g.coarse).proj Y)| ≤
        (g.L : ℝ)^(-(1/4 : ℝ))/2*gradCutWeight g.coarse Y := by
    intro Y
    have hψ : 0 ≤ gradCutWeight g.coarse Y := by unfold gradCutWeight; positivity
    have m1 := abs_le.mp (mass Y)
    have m2 := abs_le.mp (sig Y)
    change _ ∧ sigma g (planeFold g.fine W) (planeFold g.fine C) _+cf ≤ _ at m2
    set σ := sigma g (planeFold g.fine W) (planeFold g.fine C)
      ((Periods.square g.coarse g.coarse).proj Y)
    set m := rowMass (pushWeight g.L (g.P φ (planeFold g.fine K)) (planeFold g.fine W))
      ((Periods.square g.coarse g.coarse).proj Y)
    have hmax : max 0 (σ+cf*m) ≤ (Cs+Ct*Cm)*gradCutWeight g.coarse Y := by
      refine max_le (by positivity) ?_
      have e1 : cf*(m-1) ≤ Ct*(Cm*gradCutWeight g.coarse Y) :=
        (mul_le_mul_of_nonneg_left m1.2 hc0).trans
          (mul_le_mul_of_nonneg_right hc1 (by positivity))
      nlinarith [m2.2]
    have hlb : 0 < b*lambda n b cf := by positivity
    have hpre : ((n:ℝ)-2)/(b*lambda n b cf) ≤ 2*((n:ℝ)-2)/b := by
      rw [div_le_div_iff₀ hlb (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ)-2) (by linarith : (0:ℝ) ≤ b)]
    rw [hD',abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) hlb.le) (le_max_left _ _))]
    calc _ ≤ 2*((n:ℝ)-2)/b*((Cs+Ct*Cm)*gradCutWeight g.coarse Y) :=
          mul_le_mul hpre hmax (le_max_left _ _) (div_nonneg (by linarith) (by linarith))
      _ = (2*((n:ℝ)-2)*(Cs+Ct*Cm)/b)*gradCutWeight g.coarse Y := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hψ
          rw [div_le_iff₀ (by linarith)]
          linarith
  refine ⟨fun Y Z => ?_,?_,f1⟩
  · have hψ : 0 ≤ gradCutWeight g.coarse Y := by unfold gradCutWeight; positivity
    have hsplit : W' Y Z-Wb' Y Z = (W₀ Y Z-Wb' Y Z)+(if Y = Z then
        D' ((Periods.square g.coarse g.coarse).proj Y)
          ((Periods.square g.coarse g.coarse).proj Y) else 0) := by
      simp only [W']
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have c1 : |W₀ Y Z-Wb' Y Z| ≤ _ := col Y Z
    by_cases hYZ : Y = Z
    · subst hYZ
      rw [ite_eq_left rfl]
      have h0 : Real.exp (-s*stepNorm (Y-Y)) = 1 := by simp [stepNorm]
      rw [h0] at c1 ⊢
      linarith [hDb Y]
    · rw [ite_eq_right hYZ,abs_zero,add_zero]
      refine c1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hψ)
        (Real.exp_pos _).le)
  · rw [show planeFold g.coarse W' = _ from f2 D']
    have : (Matrix.diagonal fun Y => D' Y Y) = Matrix.diagonal (fun Y => ((n : ℝ) - 2) /
        (b * lambda n b cf) * max 0 (sigma g (planeFold g.fine W) (planeFold g.fine C) Y + cf *
          rowMass (pushWeight g.L (g.P φ (planeFold g.fine K)) (planeFold g.fine W)) Y)) :=
      congrArg _ (funext hD')
    rw [this]
    rfl

end

end SigmaModel
