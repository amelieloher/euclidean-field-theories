module

public import SigmaModel.Proofs.Step.Taylor.ExactData
public import SigmaModel.Proofs.Step.Taylor.OutputBounds
public import SigmaModel.Proofs.Step.Taylor.EnergyEval
public import SigmaModel.Proofs.Step.Taylor.PolyError
public import SigmaModel.Proofs.Step.Taylor.EvalMove
public import SigmaModel.Proofs.Step.Exact.EnergyRows

/-! Evaluation of the two matching identities, ModelTaylor (L1937–L1942, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical LowExpansionAux ObsFold ObsTorus

/-- The formal low-order value is the constant, matched energy coefficients and matched
polynomial value, with absolute evaluations throughout. -/
theorem matched_eval {n : ℕ} (X : StepData) (R : Restoration ℝ n) (Y : Lattice)
    (V : Config Lattice n) {K : ℝ} (hK : 1 ≤ K) (hb : 0 < X.b)
    (hD : ExactData n X) (hB : OutputBounds n X K)
    (hsym : R.sym = X.sym) (hpoly : R.poly = (X.formalOut n).poly) :
    let I := X.formalIn n
    X.eps ^ 2 * (I.second Y).eval (X.legs Y V 0) +
        X.eps ^ 4 * (I.fourth Y).eval (X.legs Y V 0) =
      X.drop n + X.increment n * (X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y V)) +
        (X.formalOut n).α * (X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y V)) +
        matchedPoly R X Y (X.formalOut n).α V := by
  let I := X.formalIn n
  let F := X.formalOut n
  let φ := originLegs X Y V
  have hg : 0 < X.eps := by unfold StepData.eps; positivity
  have hc : 0 ≤ K⁻¹ := by positivity
  have hA : AbsBound X.O.root' := AbsBound.of_weighted hc
    (fun e f => Tools.dist_nonneg _ _ _) hB.kernels.small.root'
  have hI : I.ops = X.O := by simp [I, StepData.formalIn, formalInput, StepOps.fold_plane]
  have hT : I.coarse = Periods.plane := rfl
  have hr : I.rows' = rowKer unitStep X.S.c₀ X.O.root' := by
    unfold FormalInput.rows'
    rw [hI, hT]
    rfl
  have hm (r : RowOf Lattice) : ∑' x, I.rows' r x = 0 := by
    rw [hr]
    exact ExactMatch.row_mass hA r
  have ha (r : RowOf Lattice) : Summable (fun x => |I.rows' r x|) := by
    rw [hr]
    simpa only [Real.norm_eq_abs] using (row_abs X.S.c₀ hA).row r
  have hφ := originLegs_bounded X Y V hg
  obtain ⟨hE₂, _, hE₄, _⟩ := energy_eval φ (le_max_left 1 X.eps⁻¹) hφ I ha hm
  have hP (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      (polySeries X.sym (F.poly p.1 p.2)).HasEval φ :=
    (polySeries_eval_sum X.sym _ hc (hB.families p hp) (le_max_left 1 X.eps⁻¹) φ hφ).1
  have h₁₁ := hP (1, 1) (by decide)
  have h₁₂ := hP (1, 2) (by decide)
  have h₂₁ := hP (2, 1) (by decide)
  have h₂₂ := hP (2, 2) (by decide)
  have h₂₃ := hP (2, 3) (by decide)
  have hα := hasEval_smul F.α hE₂
  have hζ := hasEval_smul F.ζ hE₂
  have hα₄ := hasEval_smul F.α hE₄
  have hαP := hasEval_smul F.α h₁₂
  have e₂ : (I.second 0).eval φ =
      F.d₂ + F.α * (I.energyCoef 2).eval φ +
        (polySeries X.sym (F.poly 1 1)).eval φ + (polySeries X.sym (F.poly 1 2)).eval φ := by
    have h₁ := hasEval_add (hasEval_C (φ := φ) F.d₂).1 hα.1
    have h₂ := hasEval_add h₁.1 h₁₁
    have h₃ := hasEval_add h₂.1 h₁₂
    rw [hD.match₂, h₃.2, h₂.2, h₁.2, hα.2, (hasEval_C (φ := φ) F.d₂).2]
  have e₄ : (I.fourth 0).eval φ =
      F.d₄ + F.ζ * (I.energyCoef 2).eval φ + F.α * (I.energyCoef 4).eval φ +
        (polySeries X.sym (F.poly 2 1)).eval φ + (polySeries X.sym (F.poly 2 2)).eval φ +
        F.α * (polySeries X.sym (F.poly 1 2)).eval φ +
        (polySeries X.sym (F.poly 2 3)).eval φ := by
    have h₁ := hasEval_add (hasEval_C (φ := φ) F.d₄).1 hζ.1
    have h₂ := hasEval_add h₁.1 hα₄.1
    have h₃ := hasEval_add h₂.1 h₂₁
    have h₄ := hasEval_add h₃.1 h₂₂
    have h₅ := hasEval_add h₄.1 hαP.1
    have h₆ := hasEval_add h₅.1 h₂₃
    rw [hD.match₄, h₆.2, h₅.2, h₄.2, h₃.2, h₂.2, h₁.2,
      hζ.2, hα₄.2, hαP.2, (hasEval_C (φ := φ) F.d₄).2]
  have ht₂ := Gram.IsMoved.eval_eq (Equiv.addRight Y) (hD.translate Y).1 (X.legs Y V 0)
  have ht₄ := Gram.IsMoved.eval_eq (Equiv.addRight Y) (hD.translate Y).2 (X.legs Y V 0)
  change (I.second Y).eval (X.legs Y V 0) = (I.second 0).eval φ at ht₂
  change (I.fourth Y).eval (X.legs Y V 0) = (I.fourth 0).eval φ at ht₄
  dsimp only
  rw [ht₂, ht₄, e₂, e₄]
  unfold StepData.drop StepData.increment matchedPoly polyRead
  rw [hsym, hpoly]
  change _ = _
  have h₂ : X.eps ^ 2 = X.b⁻¹ := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt hb.le]
  have hG : X.eps ^ 4 = X.eps ^ 2 / X.b := by
    rw [show X.eps ^ 4 = X.eps ^ 2 * X.eps ^ 2 by ring, h₂, div_eq_mul_inv]
  rw [hG]
  dsimp [F, I, φ]
  ring

end SigmaModel.ModelTaylorAux
