module

public import SigmaModel.Proofs.Drift.MapContraction.FoldLimit
public import SigmaModel.Proofs.Drift.MapContraction.Norms
public import SigmaModel.Proofs.Drift.MapContraction.MatchJets
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DriftMapContraction, L2181–L2192 and L2416

With the microscopic nearest-neighbour form and zero polynomial corrections,
the energy on every square is fixed. Its jets determine a single localized
initial jet, so the initial bound is uniform.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapContraction

private theorem iteratedDeriv_linear (a b : ℝ) (j : Fin 2) :
    iteratedDeriv j.val (fun t : ℝ => a + t ^ 1 * b) 0 =
      (![a, b] j) := by
  have h := quadratic_jet a b 0 (j.castLE (by decide))
  fin_cases j <;> simp_all

private theorem scalar_fold_summable {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (j : Fin 3) (x : Lattice) :
    Summable (fun y => T.K j x y) := by
  obtain ⟨κ, hK, hs, _⟩ := hT.1 j
  have ha : Summable (fun z => |κ z|) := hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  simpa only [hK, convKer, Function.comp_def, Equiv.subRight_apply] using
    (Equiv.subRight x).summable_iff.mpr ha.of_abs

private theorem fold_eval_K {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (s : ℕ) (t : ℝ)
    (x y : Site (s + 3) (s + 3)) :
    ((T.eval t).fold (jetPeriods s)).K x y =
      ∑ j : Fin 3, t ^ j.val * foldKernel (jetPeriods s).lift (jetPeriods s).proj (T.K j) x y := by
  let P := jetPeriods s
  change (∑' z : {z : Lattice // P.proj z = y}, ∑ j : Fin 3,
    t ^ j.val * T.K j (P.lift x) z) = _
  rw [Summable.tsum_finsetSum]
  · simp only [foldKernel, tsum_mul_left, P]
  · intro j _
    exact (((scalar_fold_summable hh hT j (P.lift x)).subtype
      {z | P.proj z = y}).mul_left _)

private theorem fold_eval_F {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (s : ℕ) (t : ℝ)
    (I : Fin 4 → Site (s + 3) (s + 3)) (w : Fin 4 → Amb d) :
    ((T.eval t).fold (jetPeriods s)).F I w =
      ∑ j : Fin 2, t ^ j.val * driftFoldTensor (jetPeriods s) (T.F j) I w := by
  let P := jetPeriods s
  let f (j : Fin 2) (z : Fin 3 → Lattice) := T.F j (Fin.cons (P.lift (I 0)) z) w
  let e : (∀ i : Fin 3, {z : Lattice // P.proj z = I i.succ}) ≃
      {z : Fin 3 → Lattice // ∀ i, P.proj (z i) = I i.succ} :=
    { toFun := fun z => ⟨fun i => (z i).val, fun i => (z i).property⟩
      invFun := fun z i => ⟨z.val i, z.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' z : ∀ i : Fin 3, {z : Lattice // P.proj z = I i.succ},
    ∑ j : Fin 2, t ^ j.val * f j (e z).val) = _
  rw [Summable.tsum_finsetSum]
  · simp only [driftFoldTensor, tsum_mul_left, P]
    rfl
  · intro j _
    have hj : Summable (f j) := (summable_tensor_anchor hh (hT.2.1 j) (P.lift (I 0)) w).of_abs
    exact ((e.summable_iff.mpr (hj.subtype {z | ∀ i, P.proj (z i) = I i.succ})).mul_left _)

private theorem fold_deriv_F {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (s : ℕ) (j : Fin 2)
    (I : Fin 4 → Site (s + 3) (s + 3)) (w : Fin 4 → Amb d) :
    iteratedDeriv j.val (fun t => ((T.eval t).fold (jetPeriods s)).entry 4 I w) 0 =
      driftFoldTensor (jetPeriods s) (T.F j) I w := by
  simp only [DriftTensors.entry, fold_eval_F hh hT, Fin.sum_univ_two, Fin.val_zero, pow_zero,
    one_mul, Fin.val_one]
  have he := iteratedDeriv_linear (driftFoldTensor (jetPeriods s) (T.F 0) I w)
    (driftFoldTensor (jetPeriods s) (T.F 1) I w) j
  fin_cases j <;> simp_all

private theorem fold_deriv_K {d : ℕ} (hd : 0 < d) {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (s : ℕ) (j : Fin 3)
    (x y : Site (s + 3) (s + 3)) :
    let P := jetPeriods s
    let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0, hd⟩ 1
    iteratedDeriv j.val (fun t => ((T.eval t).fold P).entry 2 (![x, y]) w) 0 =
      j.val.factorial * foldKernel P.lift P.proj (T.K j) x y := by
  dsimp only
  have hw : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : Amb d)‖ = 1 := by
    simp
  simp only [DriftTensors.entry, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one, fold_eval_K hh hT,
    Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, Fin.val_two]
  have he := quadratic_jet
    (foldKernel (jetPeriods s).lift (jetPeriods s).proj (T.K 0) x y)
    (foldKernel (jetPeriods s).lift (jetPeriods s).proj (T.K 1) x y)
    (foldKernel (jetPeriods s).lift (jetPeriods s).proj (T.K 2) x y) j
  fin_cases j <;> simp_all [add_assoc]

private theorem same_fold_K {d : ℕ} (hd : 0 < d) {h : ℝ} {T U : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    {κ : Lattice → ℝ} {a : PolyCoef}
    (hET : IsDriftEnergyJet Finset.univ κ a T) (hEU : IsDriftEnergyJet Finset.univ κ a U)
    (s : ℕ) (j : Fin 3) (x y : Site (s + 3) (s + 3)) :
    let P := jetPeriods s
    foldKernel P.lift P.proj (T.K j) x y = foldKernel P.lift P.proj (U.K j) x y := by
  let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0, hd⟩ 1
  have hm : (2 : ℕ) = 2 ∨ (2 : ℕ) = 4 ∨ (2 : ℕ) = 6 := Or.inl rfl
  have hj : j.val < 4 - 2 / 2 := j.isLt
  have he := (hET (s + 3) (by omega) 2 hm ![x, y] w j.val hj).trans
    (hEU (s + 3) (by omega) 2 hm ![x, y] w j.val hj).symm
  change iteratedDeriv j.val (fun t => ((T.eval t).fold (jetPeriods s)).entry 2 ![x, y] w) 0 =
    iteratedDeriv j.val (fun t => ((U.eval t).fold (jetPeriods s)).entry 2 ![x, y] w) 0 at he
  rw [fold_deriv_K hd hh hT, fold_deriv_K hd hh hU] at he
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j.val) he

private theorem same_K {d : ℕ} (hd : 0 < d) {h : ℝ} {T U : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    {κ : Lattice → ℝ} {a : PolyCoef}
    (hET : IsDriftEnergyJet Finset.univ κ a T) (hEU : IsDriftEnergyJet Finset.univ κ a U) :
    T.K = U.K := by
  funext j x y
  obtain ⟨k, hTk, hks, _⟩ := hT.1 j
  obtain ⟨l, hUl, hls, _⟩ := hU.1 j
  have hka : Summable (fun z => |k z|) := hks.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hla : Summable (fun z => |l z|) := hls.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  rw [hTk, hUl]
  refine tendsto_nhds_unique (tendsto_square_foldKernel k hka x y) ?_
  refine (tendsto_square_foldKernel l hla x y).congr fun s => ?_
  rw [← hTk, ← hUl]
  exact (same_fold_K hd hh hT hU hET hEU s j ((jetPeriods s).proj x)
    ((jetPeriods s).proj y)).symm

private theorem same_F {d : ℕ} {h : ℝ} {T U : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    {κ : Lattice → ℝ} {a : PolyCoef}
    (hET : IsDriftEnergyJet Finset.univ κ a T) (hEU : IsDriftEnergyJet Finset.univ κ a U) :
    T.F = U.F := by
  funext j I w
  have hTj := hT.2.1 j
  have hUj := hU.2.1 j
  have ht := tendsto_square_foldTensor (T.F j) hTj.2.2 I w
    (summable_tensor_anchor hh hTj (I 0) w)
  have hu := tendsto_square_foldTensor (U.F j) hUj.2.2 I w
    (summable_tensor_anchor hh hUj (I 0) w)
  refine tendsto_nhds_unique ht (hu.congr fun s => ?_)
  let J := (jetPeriods s).proj ∘ I
  have hm : (4 : ℕ) = 2 ∨ (4 : ℕ) = 4 ∨ (4 : ℕ) = 6 := Or.inr (Or.inl rfl)
  have hj : j.val < 4 - 4 / 2 := j.isLt
  have he := (hEU (s + 3) (by omega) 4 hm J w j.val hj).trans
    (hET (s + 3) (by omega) 4 hm J w j.val hj).symm
  change iteratedDeriv j.val (fun t => ((U.eval t).fold (jetPeriods s)).entry 4 J w) 0 =
    iteratedDeriv j.val (fun t => ((T.eval t).fold (jetPeriods s)).entry 4 J w) 0 at he
  simpa only [fold_deriv_F hh hT, fold_deriv_F hh hU] using he

private theorem same_G {d : ℕ} {h : ℝ} {T U : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    {κ : Lattice → ℝ} {a : PolyCoef}
    (hET : IsDriftEnergyJet Finset.univ κ a T) (hEU : IsDriftEnergyJet Finset.univ κ a U) :
    T.G = U.G := by
  funext I w
  have ht := tendsto_square_foldTensor T.G hT.2.2.2.2 I w
    (summable_tensor_anchor hh hT.2.2 (I 0) w)
  have hu := tendsto_square_foldTensor U.G hU.2.2.2.2 I w
    (summable_tensor_anchor hh hU.2.2 (I 0) w)
  refine tendsto_nhds_unique ht (hu.congr fun s => ?_)
  let J := (jetPeriods s).proj ∘ I
  have hm : (6 : ℕ) = 2 ∨ (6 : ℕ) = 4 ∨ (6 : ℕ) = 6 := Or.inr (Or.inr rfl)
  have he := (hEU (s + 3) (by omega) 6 hm J w 0 (by decide)).trans
    (hET (s + 3) (by omega) 6 hm J w 0 (by decide)).symm
  simpa only [iteratedDeriv_zero, DriftTensors.entry, DriftTensors.fold, DriftSeries.eval] using he

theorem energyJet_unique {d : ℕ} (hd : 0 < d) {h : ℝ} {T U : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    {κ : Lattice → ℝ} {a : PolyCoef}
    (hET : IsDriftEnergyJet Finset.univ κ a T) (hEU : IsDriftEnergyJet Finset.univ κ a U) :
    T = U := by
  cases T
  cases U
  cases same_K hd hh hT hU hET hEU
  cases same_F hh hT hU hET hEU
  cases same_G hh hT hU hET hEU
  rfl

theorem initial_bound (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : DriftSeries d Lattice,
      IsDriftJetLocal h T → IsDriftEnergyJet Finset.univ laplaceForm 0 T →
      ∀ j, driftJetPartDistance h T ⟨0, 0, 0⟩ j ≤ ENNReal.ofReal B := by
  classical
  by_cases he : ∃ T : DriftSeries d Lattice,
      IsDriftJetLocal h T ∧ IsDriftEnergyJet Finset.univ laplaceForm 0 T
  · obtain ⟨T, hT, hE⟩ := he
    let N j := driftJetPartDistance h T ⟨0, 0, 0⟩ j
    let B := 1 + ∑ j, (N j).toReal
    have hB : 0 < B := by positivity
    refine ⟨B, hB, fun U hU hEU j => ?_⟩
    rw [energyJet_unique hd hh hU hT hEU hE]
    change N j ≤ ENNReal.ofReal B
    rw [← ENNReal.ofReal_toReal (show N j ≠ ∞ from (jetPart_lt_top hT j).ne)]
    apply ENNReal.ofReal_le_ofReal
    exact (Finset.single_le_sum (fun k _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (by norm_num))
  · exact ⟨1, by norm_num, fun T hT hE => (he ⟨T, hT, hE⟩).elim⟩

end SigmaModel.DriftMapContraction
