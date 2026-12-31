module

public import SigmaModel.Proofs.Step.Taylor.EnergyTranslate
public import SigmaModel.Proofs.Step.Taylor.EnergyGather
public import SigmaModel.Proofs.Step.Taylor.EvalMove
public import SigmaModel.Proofs.Step.Taylor.PolyRestore
public import SigmaModel.Proofs.Step.Exact.EnergyRows

/-! Exact identification of the quadratic and quartic energy coefficients with the clipped
bond sums (ModelTaylor, L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsFold ObsTorus

/-- The retained tangent part of each clipped energy atom. -/
@[expose] noncomputable def tangentAtom {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (V : Config Lattice n) : ℝ :=
  energyPairCoeff R Y l.1 l.2.1 l.2.2 *
    ((∑ γ ∈ R.sym, inner ℝ (edgeDifference (tangentTurn X Y γ V) l.2.1)
        (edgeDifference (tangentTurn X Y γ V) l.2.2)) / R.sym.card)

/-- The retained quadratic-normal part of each clipped energy atom. -/
@[expose] noncomputable def normalAtom {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (V : Config Lattice n) : ℝ :=
  energyPairCoeff R Y l.1 l.2.1 l.2.2 *
    ((∑ γ ∈ R.sym, inner ℝ (edgeDifference (normalTurn X Y γ V) l.2.1)
        (edgeDifference (normalTurn X Y γ V) l.2.2)) / R.sym.card)

/-- The two energy coefficients of the formal step restore the tangent and quadratic-normal
parts of the clipped energy, averaged over the square group. -/
theorem energy_match {n : ℕ} (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
    (V : Config Lattice n) (hg : 0 < X.eps)
    (hs : R.sym = X.sym) (hs' : X.sym.Nonempty)
    (hc : 0 ≤ X.S.c₀) (hc₀ : X.S.c₀ = R.geom.c₀)
    (hroot : ∀ e f : EdgeOf Lattice, X.O.root' e f =
      R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2)
    (hA : AbsBound X.O.root')
    (hSym : ∀ γ ∈ X.sym, ∀ j,
      Gram.IsMoved (symMap γ) ((X.formalIn n).energyCoef j) ((X.formalIn n).energyCoef j)) :
    let I := X.formalIn n
    let F := R.star Y ×ˢ (readEdges X Y ×ˢ readEdges X Y)
    X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y V) =
      ∑ l ∈ F, tangentAtom R X Y l V ∧
    X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y V) =
      ∑ l ∈ F, normalAtom R X Y l V := by
  let I := X.formalIn n
  let F := R.star Y ×ˢ (readEdges X Y ×ˢ readEdges X Y)
  have hI : I.ops = X.O := by simp [I, StepData.formalIn, formalInput, StepOps.fold_plane]
  have hT : I.coarse = Periods.plane := rfl
  have hr : I.rows' = rowKer unitStep X.S.c₀ X.O.root' := by
    unfold FormalInput.rows'
    rw [hI, hT]
    rfl
  have hmass (r : RowOf Lattice) : ∑' x, I.rows' r x = 0 := by
    rw [hr]
    exact ExactMatch.row_mass hA r
  have habs (r : RowOf Lattice) : Summable (fun x => |I.rows' r x|) := by
    rw [hr]
    simpa only [Real.norm_eq_abs] using (row_abs X.S.c₀ hA).row r
  have hγ (γ : Bool × Bool × Bool) (hγ : γ ∈ X.sym) :
      X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y V) =
        ∑ l ∈ F, energyPairCoeff R Y l.1 l.2.1 l.2.2 *
          inner ℝ (edgeDifference (tangentTurn X Y γ V) l.2.1)
            (edgeDifference (tangentTurn X Y γ V) l.2.2) ∧
      X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y V) =
        ∑ l ∈ F, energyPairCoeff R Y l.1 l.2.1 l.2.2 *
          inner ℝ (edgeDifference (normalTurn X Y γ V) l.2.1)
            (edgeDifference (normalTurn X Y γ V) l.2.2) := by
    let φ := originLegs X Y V ∘ Leg.mapOut (symMap γ)
    have hφ (l : Leg Lattice Lattice) : ‖φ l‖ ≤ max 1 X.eps⁻¹ :=
      originLegs_bounded X Y V hg _
    have hleg (x : Lattice) : φ (.out x) = X.eps⁻¹ • tangentTurn X Y γ V (Y + x) := by
      change X.legs Y V 0 (.out (symMap γ x + Y)) = _
      rw [clipped_leg, clipped_anchor]
      simp [tangentTurn, add_comm (symMap γ x) Y]
    have hE := energy_scaled I φ (fun x => tangentTurn X Y γ V (Y + x)) hg
      (le_max_left (1 : ℝ) X.eps⁻¹) hφ hleg habs hmass
    have ht (x : Lattice) : ‖tangentTurn X Y γ V x‖ ≤ 1 := by
      unfold tangentTurn
      exact (ExpSquareTangent.norm_tang_le _ _).trans (by simp)
    have hn (x : Lattice) : ‖normalTurn X Y γ V x‖ ≤ 1 := by
      unfold normalTurn
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by norm_num),
        abs_of_nonneg (by positivity)]
      nlinarith [ht x, norm_nonneg (tangentTurn X Y γ V x)]
    have hR : ∀ e f, I.ops.root' e f =
        R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 := by rw [hI]; exact hroot
    have h₂ := rowEnergy_eq_pair_at I R hT hc₀ hc hR (hI.symm ▸ hA) Y
      (tangentTurn X Y γ V) ht (readEdges X Y)
      (fun f hf => tangentTurn_diff_zero X Y V hγ hf)
    have h₄ := rowEnergy_eq_pair_at I R hT hc₀ hc hR (hI.symm ▸ hA) Y
      (normalTurn X Y γ V) hn (readEdges X Y)
      (fun f hf => normalTurn_diff_zero X Y V hγ hf)
    have he₂ := Gram.IsMoved.eval_eq (squareEquiv γ) (hSym γ hγ 2) (originLegs X Y V)
    have he₄ := Gram.IsMoved.eval_eq (squareEquiv γ) (hSym γ hγ 4) (originLegs X Y V)
    change (I.energyCoef 2).eval (originLegs X Y V) = (I.energyCoef 2).eval φ at he₂
    change (I.energyCoef 4).eval (originLegs X Y V) = (I.energyCoef 4).eval φ at he₄
    rw [he₂, he₄, hE.1, hE.2, ← show rowEnergy I (fun x => normalTurn X Y γ V (Y + x)) =
      rowEnergy I (fun x => -‖tangentTurn X Y γ V (Y + x)‖ ^ 2 / 2 : Lattice → ℝ) by rfl,
      h₂, h₄]
    simp only [F, Finset.sum_product, and_self_iff]
  have hcard : (R.sym.card : ℝ) ≠ 0 := by
    rw [hs]
    exact_mod_cast Finset.card_ne_zero.mpr hs'
  constructor
  · calc
      _ = (∑ _ ∈ R.sym, X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y V)) /
          R.sym.card := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard]; rfl
      _ = (∑ γ ∈ R.sym, ∑ l ∈ F, energyPairCoeff R Y l.1 l.2.1 l.2.2 *
          inner ℝ (edgeDifference (tangentTurn X Y γ V) l.2.1)
            (edgeDifference (tangentTurn X Y γ V) l.2.2)) / R.sym.card := by
        congr 1
        exact Finset.sum_congr rfl fun γ hg' => (hγ γ (hs ▸ hg')).1
      _ = _ := by
        unfold tangentAtom
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.mul_sum]
        ring
  · calc
      _ = (∑ _ ∈ R.sym, X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y V)) /
          R.sym.card := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard]; rfl
      _ = (∑ γ ∈ R.sym, ∑ l ∈ F, energyPairCoeff R Y l.1 l.2.1 l.2.2 *
          inner ℝ (edgeDifference (normalTurn X Y γ V) l.2.1)
            (edgeDifference (normalTurn X Y γ V) l.2.2)) / R.sym.card := by
        congr 1
        exact Finset.sum_congr rfl fun γ hg' => (hγ γ (hs ▸ hg')).2
      _ = _ := by
        unfold normalAtom
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.mul_sum]
        ring

end SigmaModel.ModelTaylorAux



