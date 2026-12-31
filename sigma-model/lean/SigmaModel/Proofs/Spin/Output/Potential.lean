module

public import SigmaModel.Statements.Spin.Output
public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real

/-!
# The fixed-pole potential for SpinOutputRegular

Paper 1, L3322–L3328 and L5212–L5216. The chart's precision can be identified
from its covariance, so the fixed-root estimate applies to every realized root.
-/

public section

namespace SigmaModel.SpinOutput

open scoped Matrix

/-- The periods of the auxiliary input and output squares are compatible. -/
theorem auxiliary_coarse (φ : ℝ → ℝ) (L r : ℕ) [NeZero L] :
    ((spinAux L r).per 0).IsCoarse (ordinaryGrid φ L) ((spinAux L r).per 1) := by
  let w := spinAuxSide L r
  change (Periods.square (towerSide L w 1 0) (towerSide L w 1 0)).IsCoarse
    (ordinaryGrid φ L) (Periods.square (towerSide L w 1 1) (towerSide L w 1 1))
  have hin : towerSide L w 1 0 = L * w := by simp [towerSide]
  have hout : towerSide L w 1 1 = w := by simp [towerSide]
  rw [hin, hout]
  exact ObsFold.square_coarse φ L w

/-- The folded auxiliary step retains the normal equations. -/
theorem auxiliary_exact {L r : ℕ} [NeZero L] {φ : ℝ → ℝ} {A : ℕ → ℝ}
    {F : FormClass} {c₀ c C : ℝ} (hc : 0 < c) {O : StepOps Lattice Lattice}
    {κ : Lattice → ℝ} {P : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (hO : O.IsRegularStep (ordinaryGrid φ L) A F c₀ c C κ P ε ε') :
    (O.fold ((spinAux L r).per 0) ((spinAux L r).per 1)).IsExact
      ((spinAux L r).per 0).step ((spinAux L r).per 1).step c₀ := by
  obtain ⟨a, B, ha, hB⟩ := hO.cov.decay
  let X := spinAux L r
  exact (TorusStep.proof O (ordinaryGrid φ L) c₀ c C a B (X.Grp 0) (X.Grp 1)
    (X.per 0) (X.per 1) hc ha hO.grid.lawful hO.step.2.2.1 hO.exact hO.bounded
    hO.covariant ⟨P, ε, ε', hO.step, hB,
      fun x y Z => ObsFold.cov_translate hO.grid hO.form hO.cov Z x y⟩
    (auxiliary_coarse φ L r)).1

private theorem gram_eq_inverse {X Y : Type} [Fintype X] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] {O : StepOps X Y}
    {u : Fin 2 → X} {v : Fin 2 → Y} {c₀ : ℝ} (hO : O.IsExact u v c₀) :
    O.gram u c₀ = @Inv.inv (Matrix X X ℝ) Matrix.inv O.cov := by
  let P : Matrix X X ℝ := O.cov
  let H : Matrix X X ℝ := O.gram u c₀
  have hprod : P * H = 1 := by
    ext x y
    have h := congrFun (congrFun hO.cov_left x) y
    change (∑' z, O.cov x z * O.gram u c₀ z y) = kerOne x y at h
    rw [tsum_fintype] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases he : x = y <;> simpa only [P, H, kerOne, he, ite_true, ite_false] using h
  exact (Matrix.inv_eq_right_inv hprod).symm

private theorem reduced_potential_eq {L r n : ℕ} [NeZero L]
    {D E : SpinAuxiliary L r n} (hb : D.b = E.b) (hσ : D.σ = E.σ)
    (hact : D.action = E.action) (havg : D.ops.avg = E.ops.avg)
    (hgram : D.ops.gram ((spinAux L r).per 0).step D.c₀ =
      E.ops.gram ((spinAux L r).per 0).step E.c₀) (g : StepGrid) (e : Sph n) :
    D.reducedPotential g e = E.reducedPotential g e := by
  funext p
  have hout : D.outputAt e p.2 = E.outputAt e p.2 := by
    funext y
    simp only [SpinAuxiliary.outputAt, hb, hσ]
  simp only [SpinAuxiliary.reducedPotential, hout, SpinAuxiliary.potential,
    SpinAuxiliary.coords, hb, hσ, hact, havg, hgram]

/-- Use the potential estimate with the kernel bounds and radius of the output problem. -/
theorem realized_potential_estimate (hIso : Isometry.Stmt) (hPot : SpinAuxPotentialBound.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (A : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
      ∀ (a K : ℝ), 1 ≤ a → 0 < K →
      ∃ (B b₀ : ℝ) (j : ℕ), 0 < B ∧ 1 < b₀ ∧
      ∀ b : ℝ, b₀ ≤ b →
      ∀ (D : SpinAuxiliary L (spinRadius a b) n) (O : StepOps Lattice Lattice),
        SpinStepChart φ A F c C b σpoly C_L A₀ d D O a →
        let X := spinAux L (spinRadius a b)
        ∀ (e : Sph n) (w : X.Grp 1 × Fin n → ℝ), ‖w‖ ≤ K * D.σ ^ 12 →
          ∀ (z : X.Grp 0 × Fin n → ℝ) (m : ℕ), m ≤ 4 →
            ‖iteratedFDeriv ℝ m (D.reducedPotential (ordinaryGrid φ L) e) (z, w)‖ ≤
              B * spinNoise b ^ 2 * D.σ ^ j := by
  obtain ⟨c₀, c₁, C₁, L₁, root, step, _, _, hc₁, hC₁, hroot, _, hstep, -⟩ := hIso A F
  obtain ⟨L₂, hL₂, hpot⟩ := hPot n hn φ hφ A F c₀ c₁ C₁ hc₁ hC₁
  refine ⟨max L₁ L₂, hL₂.trans (le_max_right _ _), ?_⟩
  intro L _ hL σpoly C_L A₀ d hC_L _ a K ha hK
  let K₁ := max A₀ K
  obtain ⟨B, b₀, j, hB, hb₀, hbound⟩ :=
    hpot L ((le_max_right _ _).trans hL) σpoly C_L hC_L a K₁ d ha
      (hK.trans_le (le_max_right _ _))
  refine ⟨B, b₀, j, hB, hb₀, ?_⟩
  intro b hb D O hD X e w hw z m hm
  obtain ⟨hbD, _, hσ₁, hσ₂, R, i, κ, P, ε, ε', hi, hpoly, hReal⟩ := hD
  obtain ⟨hO, hfold, f, hf, _, hjet, haction⟩ := hReal
  rw [hi] at hO
  let g := ordinaryGrid φ L
  let O₁ := step false g κ P
  have hs : L₁ ≤ g.side := (le_max_left _ _).trans hL
  obtain ⟨hstep₁, hexact₁, hbound₁, hcov₁, _⟩ :=
    hstep g false κ P hO.grid hs hO.form hO.form' hO.cov (by simp)
  have hO₁ : O₁.IsRegularStep g A F c₀ c₁ C₁ κ P (root κ) (root (g.nextForm P)) :=
    ⟨hO.grid, hO.form, hO.form', hO.cov, (hroot κ hO.form).1,
      (hroot _ hO.form').1, hstep₁, hexact₁, hbound₁, hcov₁⟩
  let E := spinLevelLaw L R i O₁ κ b D.σ c₀ f a
  have hcov : (O.fold (X.per 0) (X.per 1)).cov = E.ops.cov := by
    change foldKernel (X.per 0).lift (X.per 0).proj O.cov =
      foldKernel (X.per 0).lift (X.per 0).proj O₁.cov
    rw [hO.step.1, hO₁.step.1]
  have havg : D.ops.avg = E.ops.avg := by
    rw [hfold]
    change foldKernel (X.per 1).lift (X.per 0).proj O.avg =
      foldKernel (X.per 1).lift (X.per 0).proj O₁.avg
    rw [hO.step.2.2.1, hO₁.step.2.2.1]
  have hgram : D.ops.gram (X.per 0).step D.c₀ = E.ops.gram (X.per 0).step E.c₀ := by
    rw [hfold, gram_eq_inverse (auxiliary_exact hc hO)]
    change _ = (O₁.fold (X.per 0) (X.per 1)).gram (X.per 0).step c₀
    rw [gram_eq_inverse (auxiliary_exact hc₁ hO₁), hcov]
    rfl
  have hact : D.action = E.action := by rw [haction, hbD]; rfl
  rw [reduced_potential_eq (D := D) (E := E) hbD rfl hact havg hgram g e]
  have hσ : 0 ≤ D.σ := by
    have hlog := Real.log_nonneg ((le_of_lt hb₀).trans hb)
    linarith
  refine hbound b D.σ hb hσ₁ hσ₂ O₁ κ P (root κ) (root (g.nextForm P))
    hO₁ R i hpoly f hf ?_ e w (hw.trans ?_) z m hm
  · intro v q hv hvd
    have hj := hjet v q hv hvd
    simp only [hbD] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (pow_nonneg hσ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hσ _)

end SigmaModel.SpinOutput
