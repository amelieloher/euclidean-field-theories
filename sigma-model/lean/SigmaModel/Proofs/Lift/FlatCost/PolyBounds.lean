module

public import SigmaModel.Proofs.Lift.FlatCost.PolyTermFold
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport
public import SigmaModel.Proofs.Lift.FlatCost.CostChart
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Exponential coefficient and displacement weights for LiftFlatPoly (L1063–L1072, L3896). -/

@[expose] public section

open scoped Matrix
open MvPolynomial

namespace SigmaModel.LiftFlat

noncomputable section

def displacementWeight {h : ℕ} (σ : ℝ) (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2

def compensationWeight {h : ℕ} (σ : ℝ) (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  if h = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight σ (1, 0) ^ 2 else 0

private theorem polyWeight_ge_exp (σ : ℝ) (v : Site 0 0) :
    Real.exp (σ * euclNorm (toLattice v)) ≤ polyWeight σ v := by
  rw [euclNorm_displacement, polyWeight]
  exact le_mul_of_one_le_left (Real.exp_pos _).le
    (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm v)]))

private theorem polyWeight_one_le {σ : ℝ} (hσ : 0 ≤ σ) (v : Site 0 0) :
    1 ≤ polyWeight σ v :=
  (Real.one_le_exp (mul_nonneg hσ (Real.sqrt_nonneg _))).trans
    (by rw [← euclNorm_displacement]; exact polyWeight_ge_exp σ v)

private theorem exp_le_displacementWeight {h : ℕ} {σ a : ℝ} (ha : 4 * a ≤ σ)
    (r : Fin h → Site 0 0 × Site 0 0) :
    Real.exp (4 * a * ∑ i, (euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2))) ≤
      displacementWeight σ r := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro i _
  rw [mul_add, Real.exp_add]
  apply mul_le_mul
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))).trans
      (polyWeight_ge_exp σ _)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))).trans
      (polyWeight_ge_exp σ _)
  · positivity
  · exact (Real.exp_pos _).le.trans (polyWeight_ge_exp σ _)

private theorem comp_abs_sum {h : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (r : Fin h → Site 0 0 × Site 0 0) :
    (∑ c : Fin 2 × Bool, |componentCoeff r (Sum.inr c)|) ≤ compensationWeight σ r := by
  unfold compensationWeight
  simp only [componentCoeff]
  split_ifs with hh
  · calc
      _ = |∑ i, dispInner (r i).1 (r i).2| := by
        simp [abs_neg, Fintype.card_prod, Fintype.card_fin, div_eq_mul_inv]
        ring
      _ ≤ ∑ i, |dispInner (r i).1 (r i).2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (one_le_pow₀ (polyWeight_one_le hσ (1, 0)))
  · simp

private theorem sym_abs_sum {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    (∑ c : Bool × Bool × Bool, |componentCoeff r (Sum.inl c)|) = 1 := by
  simp [componentCoeff, Fintype.card_prod, div_eq_mul_inv]

theorem component_abs_sum {h : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (r : Fin h → Site 0 0 × Site 0 0) :
    (∑ c, |componentCoeff r c|) ≤ displacementWeight σ r + compensationWeight σ r := by
  rw [Fintype.sum_sum_type, sym_abs_sum]
  refine add_le_add (Finset.one_le_prod₀ fun i _ => ?_) (comp_abs_sum hσ r)
  have h₁ := polyWeight_one_le hσ (r i).1
  have h₂ := polyWeight_one_le hσ (r i).2
  simpa using mul_le_mul h₁ h₂ zero_le_one (zero_le_one.trans h₁)

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem start_centreDist {g : StepGrid} (hg : g.IsLawful) (x : Fine D) :
    g.centreDist ((liftAux L D.strength).per 0 |>.lift x)
      (g.index ((liftAux L D.strength).per 0 |>.lift x)) ≤ costRadius g := by
  let v := (liftAux L D.strength).per 0 |>.lift x
  let k : g.block := ⟨v - g.mat *ᵥ g.index v, ObsEnergy.offset_mem hg v⟩
  have hv : v = (k : Lattice) + g.mat *ᵥ (g.index v) := by simp [k]
  change g.centreDist v (g.index v) ≤ _
  have he := centreDist_shift g k 0 (g.index v)
  rw [zero_add, ← hv] at he
  rw [he]
  exact Finset.single_le_sum (f := fun k : g.block => g.centreDist k 0)
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ k)

private theorem offset_length {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (c : PolyComponent) (i : PairLabels h) :
    euclNorm (toLattice (componentOffset r c i)) ≤
      c.elim (fun _ => ∑ j, (euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2)))
        (fun _ => 1) := by
  classical
  have h0 : euclNorm (toLattice (0 : Site 0 0)) = 0 := by
    change euclNorm (0 : Lattice) = 0
    simp [euclNorm]
  have hstep (μ : Fin 2) : euclNorm (toLattice (step 0 0 μ)) = 1 := by
    have he : toLattice (step 0 0 μ) = unitStep μ := by
      funext j
      fin_cases μ <;> fin_cases j <;>
        simp [toLattice, step, coordInt, unitStep]
    rw [he]
    fin_cases μ <;> norm_num [unitStep, euclNorm, Pi.single_apply]
  have hnstep (μ : Fin 2) : euclNorm (toLattice (-step 0 0 μ)) = 1 := by
    have he : toLattice (-step 0 0 μ) = -toLattice (step 0 0 μ) := by
      have hn (x : ZMod 0) : coordInt (-x) = -coordInt x := rfl
      funext j
      fin_cases j <;> simp [toLattice, hn]
    rw [he, ObsTorus.euclNorm_neg, hstep]
  cases c with
  | inl g =>
    cases i with
    | none =>
      rw [componentOffset, h0]
      exact Finset.sum_nonneg fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    | some i =>
      obtain ⟨i, f⟩ := i
      have hi := Finset.single_le_sum (f := fun j =>
        euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))
        (fun j _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i)
      simp only [componentOffset, euclNorm_sqMap, Sum.elim_inl]
      cases f
      · exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hi
      · exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hi
  | inr j =>
    cases i with
    | none => rw [componentOffset, h0]; exact zero_le_one
    | some i =>
      obtain ⟨μ, sg⟩ := j
      cases sg
      · exact (hnstep μ).le
      · exact (hstep μ).le

theorem polyLeading_norm {g : StepGrid} (hg : g.IsLawful) (hgrid : D.grid = g)
    (hT : ((liftAux L D.strength).per 0).IsCoarse g ((liftAux L D.strength).per 1))
    {a σ : ℝ} (ha : 0 < a) (hσ : 4 * a ≤ σ) {h : ℕ} (hh : 2 * h ≤ 4)
    (x : Fine D) (r : Fin h → Site 0 0 × Site 0 0) :
    (∑ c, liftPolyNorm (D.polyWeight a (D.chart.parent x))
      (C (componentCoeff r c) * polyLeading D x r c)) ≤
      liftPolyNorm (fun _ => 1) (leadingPairPoly h n) *
        Real.exp (4 * a * (costRadius g + 1)) *
          (displacementWeight σ r + compensationWeight σ r) := by
  let w := D.polyWeight a (D.chart.parent x)
  have hw (i : D.InputCoord ⊕ D.OutputCoord) : 0 ≤ w i := by
    cases i <;> exact (Real.exp_pos _).le
  let M := liftPolyNorm (fun _ => 1) (leadingPairPoly h n)
  have hM : 0 ≤ M := polyNorm_nonneg _ (fun _ => zero_le_one) _
  let B := Real.exp (4 * a * (costRadius g + 1))
  let len := ∑ i, (euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2))
  have hlen : 0 ≤ len :=
    Finset.sum_nonneg fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn (c : PolyComponent) :
      liftPolyNorm w (polyLeading D x r c) ≤
        M * Real.exp (4 * a * (costRadius g + c.elim (fun _ => len) (fun _ => 1))) := by
    let d := costRadius g + c.elim (fun _ => len) (fun _ => 1)
    let W := Real.exp (a * d)
    have hd : 0 ≤ d := by
      cases c
      · exact add_nonneg (costRadius_nonneg _) hlen
      · exact add_nonneg (costRadius_nonneg _) zero_le_one
    have hW : 1 ≤ W := Real.one_le_exp (mul_nonneg ha.le hd)
    have hw' (i : PairLabels h × Fin n) :
        w (Sum.inl (polySites D x r c i.1, i.2)) ≤ W := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha.le
      let T := liftAux L D.strength
      change T.liftParentDist D.grid 0 _ ((T.per 0).blockOf D.grid (T.per 1) x) ≤ _
      rw [hgrid]
      exact (parentDist_add_le (liftAux L D.strength) 0 hT x _).trans
        (add_le_add (start_centreDist D hg x) (offset_length r c i.1))
    rw [show Real.exp (4 * a * d) = W ^ 4 by
      change _ = Real.exp (a * d) ^ 4
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact (polyNorm_rename w hw _ _).trans ((polyNorm_mono
      (fun i => hw _) hw' _).trans (polyNorm_constWeight W hW _ 4
      ((leadingPairPoly_degree h n).trans hh)))
  rw [Fintype.sum_sum_type, mul_add]
  apply add_le_add
  · calc
      _ ≤ ∑ c : Bool × Bool × Bool, |componentCoeff r (Sum.inl c)| *
            (M * (B * displacementWeight σ r)) := by
        refine Finset.sum_le_sum fun c _ => (polyNorm_C_mul_le w hw _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (hn (Sum.inl c)).trans (mul_le_mul_of_nonneg_left ?_ hM)
        change Real.exp (4 * a * (costRadius g + len)) ≤ B * _
        rw [mul_add, Real.exp_add]
        exact mul_le_mul
          (Real.exp_le_exp.mpr (by nlinarith [costRadius_nonneg g]))
          (exp_le_displacementWeight hσ r)
          (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Finset.sum_mul, sym_abs_sum, one_mul]; ring
  · calc
      _ ≤ ∑ c : Fin 2 × Bool, |componentCoeff r (Sum.inr c)| * (M * B) := by
        refine Finset.sum_le_sum fun c _ => (polyNorm_C_mul_le w hw _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (hn (Sum.inr c)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm (M * B)]
        exact mul_le_mul_of_nonneg_right (comp_abs_sum (by linarith) r)
          (mul_nonneg hM (Real.exp_pos _).le)

end

end SigmaModel.LiftFlat
