module

public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Obs.TorusStep.TorusStep
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Spin.Contraction.Precision

/-!
# The potential bound in SpinCentredContraction

L3322–L3329 and L3456. The chart's precision is determined by the folded
covariance, so the fixed-root estimate applies to a chart with any realized root.
-/

public section

namespace SigmaModel.SpinContraction

open scoped Matrix

theorem auxiliary_coarse (φ : ℝ → ℝ) (L r : ℕ) [NeZero L] :
    ((spinAux L r).per 0).IsCoarse (ordinaryGrid φ L) ((spinAux L r).per 1) := by
  let w := spinAuxSide L r
  change (Periods.square (towerSide L w 1 0) (towerSide L w 1 0)).IsCoarse
    (ordinaryGrid φ L) (Periods.square (towerSide L w 1 1) (towerSide L w 1 1))
  have e₀ : towerSide L w 1 0 = L * w := by simp [towerSide]
  have e₁ : towerSide L w 1 1 = w := by simp [towerSide]
  rw [e₀, e₁]
  exact ObsFold.square_coarse φ L w

theorem folded_exact {L r : ℕ} [NeZero L] {φ : ℝ → ℝ} {A : ℕ → ℝ}
    {F : FormClass} {c₀ c C : ℝ} (hc : 0 < c) {O : StepOps Lattice Lattice}
    {κ : Lattice → ℝ} {P : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (hO : O.IsRegularStep (ordinaryGrid φ L) A F c₀ c C κ P ε ε') :
    let X := spinAux L r
    (O.fold (X.per 0) (X.per 1)).IsExact (X.per 0).step (X.per 1).step c₀ := by
  obtain ⟨a, K, ha, hK⟩ := hO.cov.decay
  let X := spinAux L r
  exact (TorusStep.proof O (ordinaryGrid φ L) c₀ c C a K (X.Grp 0) (X.Grp 1)
    (X.per 0) (X.per 1) hc ha hO.grid.lawful hO.step.2.2.1 hO.exact hO.bounded
    hO.covariant ⟨P, ε, ε', hO.step, hK,
      fun x y Z => ObsFold.cov_translate hO.grid hO.form hO.cov Z x y⟩
    (auxiliary_coarse φ L r)).1

private theorem reducedPotential_congr {L r n : ℕ} [NeZero L]
    {D D' : SpinAuxiliary L r n} (hb : D.b = D'.b) (hσ : D.σ = D'.σ)
    (hA : D.action = D'.action) (hQ : D.ops.avg = D'.ops.avg)
    (hH : D.ops.gram ((spinAux L r).per 0).step D.c₀ =
      D'.ops.gram ((spinAux L r).per 0).step D'.c₀) (g : StepGrid) (e : Sph n) :
    D.reducedPotential g e = D'.reducedPotential g e := by
  funext p
  have hOut : D.outputAt e p.2 = D'.outputAt e p.2 := by
    funext y
    simp only [SpinAuxiliary.outputAt, hb, hσ]
  simp only [SpinAuxiliary.reducedPotential, hOut, SpinAuxiliary.potential,
    SpinAuxiliary.coords, hb, hσ, hA, hQ, hH]

/-- Transfer the fixed-root potential estimate to the realized charts of L3456. -/
theorem realized_potential_bound (hIso : Isometry.Stmt) (hPotential : SpinAuxPotentialBound.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (A : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ K₁ : ℝ) (d : ℕ),
        0 < C_L → 0 < A₀ → 0 < K₁ →
        ∃ (K b₀ : ℝ) (h : ℕ), 0 < K ∧ 1 < b₀ ∧
        ∀ (b : ℝ), b₀ ≤ b → let r := spinRadius 1 b
        ∀ (D : SpinAuxiliary L r n) (O : StepOps Lattice Lattice),
          SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
          let X := spinAux L r
          ∀ (e : Sph n) (w : X.Grp 1 × Fin n → ℝ), ‖w‖ ≤ K₁ * D.σ ^ 12 →
            ∀ (z : X.Grp 0 × Fin n → ℝ) (m : ℕ), m ≤ 4 →
              ‖iteratedFDeriv ℝ m (D.reducedPotential (ordinaryGrid φ L) e) (z, w)‖ ≤
                K * spinNoise b ^ 2 * D.σ ^ h := by
  obtain ⟨c₀, a, B, L₁, root, step, _, _, ha, hB, hroot, _, hstep, -⟩ := hIso A F
  obtain ⟨L₂, hL₂, hpot⟩ := hPotential n hn φ hφ A F c₀ a B ha hB
  refine ⟨max L₁ L₂, hL₂.trans (le_max_right _ _), ?_⟩
  intro L _ hL σpoly C_L A₀ K₁ d hC_L _ hK₁
  let K₂ := max A₀ K₁
  have hK₂ : 0 < K₂ := hK₁.trans_le (le_max_right _ _)
  obtain ⟨K, b₀, h, hK, hb₀, hbound⟩ :=
    hpot L ((le_max_right _ _).trans hL) σpoly C_L hC_L 1 K₂ d le_rfl hK₂
  refine ⟨K, b₀, h, hK, hb₀, ?_⟩
  intro b hb r D O hD
  obtain ⟨hbD, _, hσ₁, hσ₂, R, i, κ, P, ε, ε', hi, hpoly, hReal⟩ := hD
  obtain ⟨hO, hfold, f, hf, _, hjet, haction⟩ := hReal
  rw [hi] at hO
  let g := ordinaryGrid φ L
  let U := step false g κ P
  have hs : L₁ ≤ g.side := (le_max_left _ _).trans hL
  obtain ⟨hUstep, hUexact, hUbound, hUcov, _⟩ :=
    hstep g false κ P hO.grid hs hO.form hO.form' hO.cov (by simp)
  have hU : U.IsRegularStep g A F c₀ a B κ P (root κ) (root (g.nextForm P)) :=
    ⟨hO.grid, hO.form, hO.form', hO.cov, (hroot κ hO.form).1,
      (hroot _ hO.form').1, hUstep, hUexact, hUbound, hUcov⟩
  intro X e w hw z m hm
  let D' := spinLevelLaw L R i U κ b D.σ c₀ f 1
  have hcov : (O.fold (X.per 0) (X.per 1)).cov = D'.ops.cov := by
    change foldKernel (X.per 0).lift (X.per 0).proj O.cov =
      foldKernel (X.per 0).lift (X.per 0).proj U.cov
    rw [hO.step.1, hU.step.1]
  have hQ : D.ops.avg = D'.ops.avg := by
    rw [hfold]
    change foldKernel (X.per 1).lift (X.per 0).proj O.avg =
      foldKernel (X.per 1).lift (X.per 0).proj U.avg
    rw [hO.step.2.2.1, hU.step.2.2.1]
  have hH : D.ops.gram (X.per 0).step D.c₀ = D'.ops.gram (X.per 0).step D'.c₀ := by
    rw [hfold]
    exact gram_eq_of_cov_eq (folded_exact hc hO) (folded_exact ha hU) hcov
  have hA : D.action = D'.action := by rw [haction, hbD]; rfl
  have he : D.reducedPotential g e = D'.reducedPotential g e :=
    reducedPotential_congr (D := D) (D' := D') hbD rfl hA hQ hH g e
  rw [he]
  refine hbound b D.σ hb hσ₁ hσ₂ U κ P (root κ) (root (g.nextForm P)) hU R i hpoly f hf
    (fun v q hv hvd => ?_) e w (hw.trans ?_) z m hm
  · rw [← hbD]
    refine (hjet v q hv hvd).trans ?_
    have hσ : 0 ≤ D.σ := by
      have hlog := Real.log_nonneg ((le_of_lt hb₀).trans hb)
      linarith
    calc
      _ ≤ K₂ * spinNoise D.b ^ 6 * D.σ ^ d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (pow_nonneg hσ d)
      _ = K₂ * spinNoise D.b ^ 6 * D.σ ^ d := rfl
  · apply mul_le_mul_of_nonneg_right (le_max_right _ _)
    have hlog := Real.log_nonneg ((le_of_lt hb₀).trans hb)
    have hσ : 0 ≤ D.σ := by linarith
    exact pow_nonneg hσ _

end SigmaModel.SpinContraction
