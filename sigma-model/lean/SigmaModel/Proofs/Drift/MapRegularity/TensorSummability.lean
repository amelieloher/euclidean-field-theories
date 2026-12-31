module

public import SigmaModel.Statements.Drift.MapRegularity
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Absolute summability for `DriftMapRegularity`

The exponential bounds in L2274–2277 justify the sums over lifts in L2343.
Adapted from sigma-model, `SigmaModel/Proofs/Drift/Ward/Localization.lean`.

-/

public section

namespace SigmaModel.DriftMapRegularity

noncomputable section

open scoped ENNReal

private theorem summable_exp_int {b : ℝ} (hb : 0 < b) :
    Summable (fun x : ℤ => Real.exp (-b * |(x : ℝ)|)) := by
  have hn := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hb)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [mul_comm b] using hn

private theorem coord_abs_eucl (x : Lattice) (i : Fin 2) : |(x i : ℝ)| ≤ euclNorm x := by
  unfold euclNorm
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem summable_exp_lattice {b : ℝ} (hb : 0 < b) (p : Lattice) :
    Summable (fun x : Lattice => Real.exp (-b * euclNorm (x - p))) := by
  let e : ℤ × ℤ ≃ Lattice :=
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.funUnique (Fin 1) ℤ).symm).trans
      (Fin.consEquiv (fun _ => ℤ))
  have h := (summable_exp_int (half_pos hb)).mul_of_nonneg (summable_exp_int (half_pos hb))
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h' : Summable (fun x : Lattice =>
      Real.exp (-(b / 2) * |(x 0 : ℝ)|) * Real.exp (-(b / 2) * |(x 1 : ℝ)|)) := by
    apply e.summable_iff.mp
    simpa [e, Fin.consEquiv, Function.comp_def] using h
  change Summable ((fun x => Real.exp (-b * euclNorm x)) ∘ ⇑(Equiv.subRight p))
  apply (Equiv.subRight p).summable_iff.mpr
  refine h'.of_norm_bounded fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (coord_abs_eucl x 0) (half_pos hb).le,
    mul_le_mul_of_nonneg_left (coord_abs_eucl x 1) (half_pos hb).le]

private theorem summable_exp_slots {b : ℝ} (hb : 0 < b) (p : Lattice) (n : ℕ) :
    Summable (fun z : Fin n → Lattice => ∏ i, Real.exp (-b * euclNorm (z i - p))) := by
  induction n with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => Lattice)).summable_iff.mp
    have h := (summable_exp_lattice hb p).mul_of_nonneg ih (fun _ => Real.exp_nonneg _)
      (fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    simpa [Fin.consEquiv, Fin.prod_univ_succ, Function.comp_def] using h

private theorem dist_le_diameter {m : ℕ} (I : Fin m → Lattice) (a b : Fin m) :
    euclNorm (I b - I a) ≤ ⨆ (i : Fin m) (j : Fin m), euclNorm (I j - I i) :=
  calc
    euclNorm (I b - I a) ≤ ⨆ j : Fin m, euclNorm (I j - I a) :=
      le_ciSup (Set.finite_range (fun j : Fin m => euclNorm (I j - I a))).bddAbove b
    _ ≤ _ := le_ciSup
      (Set.finite_range (fun i : Fin m => ⨆ j : Fin m, euclNorm (I j - I i))).bddAbove a

private theorem entry_bound {d m : ℕ} {h : ℝ} {T : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (I : Fin m → Lattice) (w : Fin m → Amb d) :
    |T I w| ≤
      ((driftTensorNorm (fun x y => euclNorm (y - x)) h T).toReal *
        ∏ i, (1 + ‖w i‖)) *
      Real.exp (-h * ⨆ (a : Fin m) (b : Fin m), euclNorm (I b - I a)) := by
  let c (i : Fin m) : ℝ := 1 + ‖w i‖
  let u (i : Fin m) : Amb d := (c i)⁻¹ • w i
  let D := ⨆ (a : Fin m) (b : Fin m), euclNorm (I b - I a)
  have hc (i : Fin m) : 0 < c i := by dsimp [c]; positivity
  have hu (i : Fin m) : ‖u i‖ ≤ 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hc i)]
    exact inv_mul_le_one_of_le₀ (by dsimp [c]; linarith [norm_nonneg (w i)]) (hc i).le
  have he : ENNReal.ofReal (Real.exp (h * D) * |T I u|) ≤
      driftTensorNorm (fun x y => euclNorm (y - x)) h T :=
    le_iSup_of_le I (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
  have hr := (ENNReal.ofReal_le_iff_le_toReal hT.1.ne).mp he
  have hb : |T I u| ≤ (driftTensorNorm (fun x y => euclNorm (y - x)) h T).toReal *
      Real.exp (-h * D) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_comm _ _).trans_le hr
  obtain ⟨A, hA⟩ := hT.2.1 I
  have hw : (fun i => c i • u i) = w := by
    funext i
    simp [u, smul_smul, ne_of_gt (hc i)]
  have hmul : T I w = (∏ i, c i) * T I u := by
    rw [hA, hA, ← hw, A.map_smul_univ, smul_eq_mul]
  rw [hmul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hc i).le)]
  refine (mul_le_mul_of_nonneg_left hb
    (Finset.prod_nonneg (s := Finset.univ) fun i _ => (hc i).le)).trans ?_
  change (∏ i, c i) * (_ * Real.exp (-h * D)) ≤ _ * Real.exp (-h * D)
  dsimp only [c]
  ring_nf
  exact le_rfl

theorem summable_anchored {d m n : ℕ} {h : ℝ} {T : DriftTensor d Lattice m}
    (hh : 0 < h) (hT : IsDriftTensor h T) (w : Fin m → Amb d)
    (slots : (Fin n → Lattice) → Fin m → Lattice)
    (a : Fin m) (p : Lattice) (j : Fin n → Fin m)
    (ha : ∀ z, slots z a = p) (hj : ∀ z i, slots z (j i) = z i) :
    Summable (fun z => |T (slots z) w|) := by
  let C := (driftTensorNorm (fun x y => euclNorm (y - x)) h T).toReal *
    ∏ i, (1 + ‖w i‖)
  let b := h / (n + 1 : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ((summable_exp_slots hb p n).mul_left C).of_norm_bounded fun z => ?_
  let D := ⨆ (a : Fin m) (b : Fin m), euclNorm (slots z b - slots z a)
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans (dist_le_diameter (slots z) a a)
  have hsum : (∑ i, euclNorm (z i - p)) ≤ (n : ℝ) * D := by
    calc
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum fun i _ => by
        simpa only [ha, hj] using dist_le_diameter (slots z) a (j i)
      _ = _ := by simp
  rw [Real.norm_eq_abs, abs_abs]
  refine (entry_bound hT (slots z) w).trans ?_
  change C * Real.exp (-h * D) ≤ C * ∏ i, Real.exp (-b * euclNorm (z i - p))
  apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
  rw [← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have hbn : b * n ≤ h := by
    dsimp [b]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc
    -h * D ≤ -(b * n) * D := by gcongr
    _ ≤ -b * ∑ i, euclNorm (z i - p) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hb.le

end

end SigmaModel.DriftMapRegularity

