module

public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialWeights
public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialTerms
public import SigmaModel.Proofs.Spin.ActionExpansion.Geometry
import SigmaModel.Proofs.Lift.FlatCost.PolySupport
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Local polynomial supports for SpinActionExpansion

L1063–L1072 and L3477 bound each translated relative-projection template
by its displacements; the compensation uses only unit offsets.
-/

@[expose] public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

open ObsTorus LocSiteSums

abbrev ShapeComponent := (Bool × Bool × Bool) ⊕ (Fin 2 × Bool)

def shapeWeight {h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) : ShapeComponent → ℝ :=
  Sum.elim (fun j => if j ∈ sym then (sym.card : ℝ)⁻¹ else 0)
    (fun _ => if h = 1 then -(∑ i, dispInner (r i).1 (r i).2) / 4 else 0)

def shapeOffset {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent) :
    PolyLeg h → Lattice :=
  Sum.elim (fun _ => 0) (fun j => match c with
    | .inl g => toLattice (sqMap g (if j.2 = 0 then (r j.1).1 else (r j.1).2))
    | .inr (μ, b) => if b then unitStep μ else -unitStep μ)

def shapeSelect {G : Type} [AddCommGroup G] {n h : ℕ}
    (T : Periods G) (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent) (x : G)
    (i : PolyLeg h × Fin n) : G × Fin n :=
  (x + T.proj (shapeOffset r c i.1), i.2)

theorem shapeSelect_injective {G : Type} [AddCommGroup G] {n h : ℕ}
    (T : Periods G) (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent)
    (j : PolyLeg h × Fin n) : Function.Injective (fun x => shapeSelect T r c x j) :=
  fun _ _ h => add_right_cancel (congrArg Prod.fst h)

private theorem shapeOffset_bound {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (c : ShapeComponent) (i : PolyLeg h) :
    euclNorm (shapeOffset r c i) ≤ match c with
      | .inl _ => templateRadius r
      | .inr _ => 1 := by
  rcases i with _ | ⟨j,k⟩
  · cases c <;> simp [shapeOffset, euclNorm, templateRadius_nonneg]
  · rcases c with g | ⟨μ,b⟩
    · simp only [shapeOffset, Sum.elim_inr]
      rw [LiftFlat.euclNorm_sqMap]
      have hj : euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2) ≤ templateRadius r :=
        Finset.single_le_sum (f := fun j => euclNorm (toLattice (r j).1) +
          euclNorm (toLattice (r j).2))
          (fun _ _ => add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)) (Finset.mem_univ j)
      split_ifs <;> linarith [euclNorm_nonneg (toLattice (r j).1),
        euclNorm_nonneg (toLattice (r j).2)]
    · have hμ : euclNorm (unitStep μ) = 1 := by
        fin_cases μ <;> norm_num [euclNorm, unitStep, Pi.single_apply]
      cases b <;> simp [shapeOffset, euclNorm_neg, hμ]

theorem shapeSelect_diameter {G : Type} [AddCommGroup G] {n h : ℕ}
    (T : Periods G) (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent)
    (x : G) (i j : PolyLeg h × Fin n) :
    T.dist (shapeSelect T r c x i).1 (shapeSelect T r c x j).1 ≤
      2 * (match c with | .inl _ => templateRadius r | .inr _ => 1) := by
  refine (dist_le_offset_sub T x _ _).trans ?_
  have h := euclNorm_add_le (shapeOffset r c j.1) (-shapeOffset r c i.1)
  rw [← sub_eq_add_neg, euclNorm_neg] at h
  rw [two_mul]
  exact h.trans (add_le_add (shapeOffset_bound r c j.1) (shapeOffset_bound r c i.1))

theorem shapeWeight_abs_sum {h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (a : ℝ) (_ha : 0 ≤ a) :
    (∑ c : ShapeComponent, |shapeWeight sym r c| *
      Real.exp (a * (match c with | .inl _ => templateRadius r | .inr _ => 1))) ≤
      8 * Real.exp (a * templateRadius r) +
        Real.exp a * (if h = 1 then ∑ j, |dispInner (r j).1 (r j).2| else 0) := by
  classical
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · have hcard : (sym.card : ℝ)⁻¹ ≤ 1 := by
      rcases Nat.eq_zero_or_pos sym.card with hz | hz
      · simp [hz]
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast hz)
    calc
      _ ≤ ∑ _g : Bool × Bool × Bool, Real.exp (a * templateRadius r) := by
        refine Finset.sum_le_sum fun g _ => ?_
        have hnon : 0 ≤ (sym.card : ℝ)⁻¹ := by positivity
        simp only [shapeWeight, Sum.elim_inl]
        split_ifs <;> simp [abs_of_nonneg hnon, Real.exp_nonneg,
          mul_le_of_le_one_left (Real.exp_nonneg _) hcard]
      _ = _ := by norm_num [Fintype.card_prod]
  · by_cases hh : h = 1
    · simp only [shapeWeight, Sum.elim_inr, hh, ite_true, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      have hab := Finset.abs_sum_le_sum_abs
        (fun i : Fin h => dispInner (r i).1 (r i).2) Finset.univ
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_right hab (Real.exp_nonneg a)]
    · simp [shapeWeight, hh]

end

end SigmaModel.SpinActionExpansion
