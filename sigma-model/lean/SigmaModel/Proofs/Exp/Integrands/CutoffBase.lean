module

public import SigmaModel.Proofs.Exp.Integrands.Fields
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Compulsory factors and cutoffs for IntegrandBounded (L1435–L1444, L1467–L1469)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

theorem cutoff_continuous (a b : ℝ) : Continuous (Bg.descendingCutoff a b) :=
  continuous_const.sub
    (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))

theorem cutoff_range (a b v : ℝ) : 0 ≤ Bg.descendingCutoff a b v ∧
    Bg.descendingCutoff a b v ≤ 1 := by
  unfold Bg.descendingCutoff
  constructor <;> linarith [Real.smoothTransition.nonneg ((v-a)/(b-a)),
    Real.smoothTransition.le_one ((v-a)/(b-a))]

theorem cutoff_zero {a b v : ℝ} (hab : a < b) (hv : b ≤ v) :
    Bg.descendingCutoff a b v = 0 := by
  unfold Bg.descendingCutoff
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · exact (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)

theorem bm_profile (A : G' → Option Lattice) (a : EdgeOf G ⊕ G') :
    BoundedMeasurable (fun q => X.profile q V (X.chosen A q) a) := by
  cases a with
  | inl e =>
    exact ((bounded_diff (n := n) X.T e).norm.pow 2).comp_continuous (cutoff_continuous _ _)
  | inr Y =>
    exact (((const (V Y : Amb n)).sub (bounded_chosen X A Y)).norm.pow 2).comp_continuous
      (cutoff_continuous _ _)

theorem bm_choiceWeight (A : G' → Option Lattice) (Y : G') :
    BoundedMeasurable (fun q => X.choiceWeight A q Y) := by
  let v (q : Config G n) := X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)
  have hv : BoundedMeasurable v :=
    BoundedMeasurable.finsetSum _ fun k _ => (const (X.g.weight k)).smul (bounded_spin _)
  have hs := hv.norm.comp_continuous (Bg.SelectorFlatDeriv.proof.1.continuous)
  cases h : A Y with
  | none => simpa only [StepOn.choiceWeight, h] using hs
  | some k =>
    simpa only [StepOn.choiceWeight, h] using
      (((const (1 : ℝ)).sub hs).mul (const (X.g.weight k)))

open Classical in
private noncomputable def fineTest (act : Finset (EdgeOf G)) (A : G' → Option Lattice)
    (e : EdgeOf G) (q : Config G n) : ℝ :=
  if Sum.inl e ∈ m then (1 - X.profile q V (X.chosen A q) (Sum.inl e)) *
    (if (e ∈ act ↔ X.u < ‖X.T.diff q e‖) then 1 else 0)
  else X.profile q V (X.chosen A q) (Sum.inl e)

private theorem bm_fineTest (act : Finset (EdgeOf G)) (A : G' → Option Lattice)
    (e : EdgeOf G) : BoundedMeasurable (fineTest X m V act A e) := by
  classical
  change BoundedMeasurable (fun q => fineTest X m V act A e q)
  by_cases he : Sum.inl e ∈ m
  · simp only [fineTest, he, ite_true]
    have hi : BoundedMeasurable (fun q : Config G n =>
        if (e ∈ act ↔ X.u < ‖X.T.diff q e‖) then (1 : ℝ) else 0) := by
      apply BoundedMeasurable.ite _ (const _) (const _)
      have hh := (bounded_diff (n := n) X.T e).1.norm
      by_cases h : e ∈ act
      · simpa only [h, true_iff] using measurableSet_lt (measurable_const (a := X.u)) hh
      · simpa only [h, false_iff, not_lt] using measurableSet_le hh
          (measurable_const (a := X.u))
    exact ((const (1 : ℝ)).sub (bm_profile X V A (.inl e))).mul hi
  · simpa [fineTest, he] using bm_profile X V A (Sum.inl e)

open Classical in
private noncomputable def blockTest (A : G' → Option Lattice) (Y : G') (q : Config G n) : ℝ :=
  (if Sum.inr (Sum.inl Y) ∈ m then 1 - X.profile q V (X.chosen A q) (Sum.inr Y)
    else X.profile q V (X.chosen A q) (Sum.inr Y)) * X.choiceWeight A q Y

private theorem bm_blockTest (A : G' → Option Lattice) (Y : G') :
    BoundedMeasurable (blockTest X m V A Y) := by
  classical
  change BoundedMeasurable (fun q => blockTest X m V A Y q)
  have h := bm_profile X V A (Sum.inr Y)
  by_cases hY : Sum.inr (Sum.inl Y) ∈ m
  · simpa [blockTest, hY] using ((const (1 : ℝ)).sub h).mul (bm_choiceWeight X A Y)
  · simpa [blockTest, hY] using h.mul (bm_choiceWeight X A Y)

theorem bm_markTests (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => X.markTests ⟨B, m, V, q⟩ act A) := by
  classical
  let f := (X.edges B).filter fun e => X.Near m 14 (X.T.bondPlace e)
  let g := B.filter fun Y => X.Near m 14 (X.g.blockPlace (X.T'.lift Y))
  let h := ∏ e ∈ X.T'.bondsIn B, if Sum.inr (Sum.inr e) ∈ m ∧
    ‖X.T'.diff V e‖ ≤ X.u' then (0 : ℝ) else 1
  exact ((BoundedMeasurable.finsetProd f (fun e _ => bm_fineTest X m V act A e)).mul
    (BoundedMeasurable.finsetProd g (fun Y _ => bm_blockTest X m V A Y))).mul (const h)

theorem inner_parent (q : Config G n) (x : G) :
    inner ℝ (X.parent V x : Amb n) (q x) = 1 - X.turnSq V q x / 2 := by
  unfold StepOn.turnSq
  rw [norm_sub_sq_real]
  have h₁ : ‖(X.parent V x : Amb n)‖ = 1 := by simp
  have h₂ : ‖(q x : Amb n)‖ = 1 := by simp
  rw [h₁, h₂, real_inner_comm]
  ring

theorem bm_jacobian (hK : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4) (x : G) :
    BoundedMeasurable (fun q => X.cutA (X.turnSq V q x) *
      (inner ℝ (X.parent V x : Amb n) (q x))⁻¹) := by
  have hm := (const (X.parent V x : Amb n)).inner (bounded_spin (n := n) x)
  refine ⟨(bounded_cutA X V x).1.mul hm.1.inv, 2, fun q => ?_⟩
  by_cases h : X.cutA (X.turnSq V q x) = 0
  · simp [h]
  have hlt : X.turnSq V q x < (2 * X.Kc * X.u) ^ 2 := by
    by_contra! hh
    apply h
    exact cutoff_zero (by
      apply (sq_lt_sq₀ hK.le (by linarith)).2
      linarith) hh
  have hinner : (1 / 2 : ℝ) ≤ inner ℝ (X.parent V x : Amb n) (q x) := by
    rw [inner_parent X V q x]
    have hsq : (2 * X.Kc * X.u) ^ 2 ≤ 1 := by
      have h₂ : 0 ≤ 2 * X.Kc * X.u := by linarith
      have h₃ : 2 * X.Kc * X.u ≤ 1 := by linarith
      simpa only [one_pow] using (sq_le_sq₀ h₂ (zero_le_one : (0 : ℝ) ≤ 1)).2 h₃
    linarith
  have hcut : 0 ≤ X.cutA (X.turnSq V q x) ∧ X.cutA (X.turnSq V q x) ≤ 1 :=
    cutoff_range _ _ _
  have hi : 0 < inner ℝ (X.parent V x : Amb n) (q x) := by linarith
  have hInv := inv_nonneg.mpr hi.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcut.1, abs_of_nonneg hInv]
  calc
    _ ≤ 1 * (inner ℝ (X.parent V x : Amb n) (q x))⁻¹ :=
      mul_le_mul_of_nonneg_right hcut.2 hInv
    _ ≤ 2 := by
      rw [one_mul]
      have hh := (inv_le_inv₀ hi (by norm_num : (0 : ℝ) < 1 / 2)).2 hinner
      norm_num at hh
      exact hh

theorem bm_att (P : Finset G') :
    BoundedMeasurable (fun q => X.att ⟨B, m, V, q⟩ P) := by
  classical
  exact BoundedMeasurable.finsetProd ((X.free B m).filter fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P) fun x _ => bounded_cutB X V x

theorem att_range (P : Finset G') (q : Config G n) :
    0 ≤ X.att ⟨B, m, V, q⟩ P ∧ X.att ⟨B, m, V, q⟩ P ≤ 1 := by
  classical
  unfold StepOn.att
  exact ⟨Finset.prod_nonneg fun _ _ => (cutoff_range _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (cutoff_range _ _ _).1)
      (fun _ _ => (cutoff_range _ _ _).2)⟩

theorem att_small (hK : 0 < X.Kc * X.u) {P : Finset G'} {q : Config G n}
    (h : X.att ⟨B, m, V, q⟩ P ≠ 0) :
    X.IsSmall ⟨B, m, V, q⟩ (wide X.g X.T' X.M 10 P) := by
  classical
  intro x hx hblock
  by_contra! hh
  apply h
  unfold StepOn.att
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hx, hblock⟩)
  exact cutoff_zero (by
    apply (sq_lt_sq₀ (by linarith) (by linarith)).2
    linarith) hh.le

end SigmaModel.IntegrandBounded


