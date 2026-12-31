module

public import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs
import SigmaModel.Proofs.Obs.EdgeLift.Geometry
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Folded input distances for `DriftMapRegularity`, L2341–2348

Adapted from sigma-model, `SigmaModel/Proofs/Drift/OneStep/FoldNorms.lean`
and `SigmaModel/Proofs/Drift/OneStep/KernelNorm.lean`.

-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

open FreeStep

/-- Folded tensor norms have a bound independent of the quotient. -/
theorem foldNorm_le {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) {T : DriftTensor d Lattice (n + 1)}
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B) :
    let S := ∑' z : Lattice, Real.exp (-(h / (2 * (n + 1))) * euclNorm z)
    driftTensorNorm P.dist (h / 2) (driftFoldTensor P T) ≤ ENNReal.ofReal (B * S ^ n) := by
  dsimp only
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let D := ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), P.dist (I i) (I j)
  let S := ∑' z : Lattice, Real.exp (-(h / (2 * (n + 1))) * euclNorm z)
  have he := (folded_tensor_bound P hh hB hT I w hw).2
  change Real.exp (h / 2 * D) * |driftFoldTensor P T I w| ≤ B * S ^ n
  calc
    _ ≤ Real.exp (h / 2 * D) * (B * S ^ n * Real.exp (-(h / 2) * D)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- The period-independent cost of summing the (n) free lifts at half the input rate. -/
@[expose] noncomputable def foldFactor (n : ℕ) (h : ℝ) : ℝ :=
  (∑' z : Lattice, Real.exp (-(h / (2 * (n + 1))) * euclNorm z)) ^ n

/-- The binary entry of a folded triple agrees with the one-lift tensor fold. -/
theorem fold_binary_entry {d : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) (T : DriftTensors d Lattice) :
    (T.fold P).entry 2 = driftFoldTensor P (T.entry 2) := by
  funext I w
  simp only [DriftTensors.entry, DriftTensors.fold, driftFoldTensor, foldKernel, Fin.cons_zero]
  let e := Equiv.piUnique (fun i : Fin 1 => {z : Lattice // P.proj z = I i.succ})
  rw [← tsum_mul_right]
  exact (e.tsum_eq (fun z => T.K (P.lift (I 0)) z.val * inner ℝ (w 0) (w 1))).symm

/-- The entry norm used for the Hessian in the Ward estimate is controlled
by the strip norm at twice the rate. -/
theorem scalar_entry_le {d : ℕ} {h B : ℝ} {κ : Lattice → ℝ}
    (hh : 0 < h) (hB : 0 ≤ B)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (hN : driftStripNorm κ h ≤ ENNReal.ofReal B) :
    driftTensorNorm (fun x y : Lattice => euclNorm (y - x)) (h / 2)
      (fun (I : Fin 2 → Lattice) (w : Fin 2 → Amb d) =>
        κ (I 1 - I 0) * inner ℝ (w 0) (w 1)) ≤ ENNReal.ofReal B := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let x := I 1 - I 0
  have hdiam : (⨆ (a : Fin 2) (b : Fin 2), euclNorm (I b - I a)) ≤ euclNorm x := by
    refine ciSup_le fun a => ciSup_le fun b => ?_
    fin_cases a <;> fin_cases b
    · simp [euclNorm]
    · exact le_rfl
    · change euclNorm (I 0 - I 1) ≤ euclNorm (I 1 - I 0)
      rw [← neg_sub (I 1) (I 0), ObsEdgeLift.euclNorm_neg]
    · simp [euclNorm]
  have hi : |inner ℝ (w 0) (w 1)| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hK := DriftSchur.stripKernelDecay hh hB hs he hN x
  have hE := mul_le_mul_of_nonneg_left
    (hdiam.trans (euclNorm_le_latticeSize x)) (show 0 ≤ h / 2 by positivity)
  rw [abs_mul]
  calc
    _ ≤ Real.exp (h / 2 * latticeSize x) * (B * Real.exp (-(h / 2) * latticeSize x)) :=
      mul_le_mul (Real.exp_le_exp.mpr hE)
        ((mul_le_of_le_one_right (abs_nonneg _) hi).trans hK) (by positivity) (by positivity)
    _ = B := by
      rw [mul_left_comm, ← Real.exp_add]
      have hzero : h / 2 * latticeSize x + -(h / 2) * latticeSize x = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one]

theorem folded_scalar_variation {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} (hh : 0 < h) {κ κ' : Lattice → ℝ}
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hs' : Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (he' : ∀ x, κ' (-x) = κ' x)
    {δ : ℝ} (hδ : 0 ≤ δ) (hN : driftStripNorm (κ - κ') h ≤ ENNReal.ofReal δ)
    {d : ℕ} (T T' : DriftTensors d Lattice) (hT : T.K = convKer κ) (hT' : T'.K = convKer κ') :
    driftTensorNorm P.dist (h / 4) ((T.fold P).entry 2 - (T'.fold P).entry 2) ≤
      ENNReal.ofReal (δ * foldFactor 1 (h / 2)) := by
  let D : DriftTensor d Lattice 2 := fun I w => (κ - κ') (I 1 - I 0) * inner ℝ (w 0) (w 1)
  have hD : driftTensorNorm (fun x y => euclNorm (y - x)) (h / 2) D ≤ ENNReal.ofReal δ :=
    scalar_entry_le hh hδ (DriftSchur.weighted_sub hs hs')
      (fun x => congrArg₂ (· - ·) (he x) (he' x)) hN
  have hb := foldNorm_le P (half_pos hh) hδ hD
  have hEq : driftFoldTensor P D = (T.fold P).entry 2 - (T'.fold P).entry 2 := by
    funext I w
    let H : DriftTensors d Lattice := ⟨convKer (κ - κ'), T.F, T.G⟩
    change (driftFoldTensor P (H.entry 2)) I w = _
    rw [← fold_binary_entry]
    have h_abs {k : Lattice → ℝ}
        (ht : Summable (fun x => |k x| * Real.exp (h * latticeSize x))) :
        Summable (fun x => |k x|) :=
      ht.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    have hf (x y : X) : foldKernel P.lift P.proj (convKer (κ - κ')) x y =
        foldKernel P.lift P.proj (convKer κ) x y - foldKernel P.lift P.proj (convKer κ') x y := by
      let e (z : {z : Lattice // P.proj z = y}) := z.val - P.lift x
      have hinj : Function.Injective e := fun z z' hz => Subtype.ext (sub_left_inj.mp hz)
      exact ((h_abs hs).of_abs.comp_injective hinj).tsum_sub
        ((h_abs hs').of_abs.comp_injective hinj)
    simp only [H, DriftTensors.fold, DriftTensors.entry, hT, hT', Pi.sub_apply, hf, sub_mul]
  rw [← hEq]
  dsimp only at hb
  rw [show h / 2 / 2 = h / 4 by ring] at hb
  exact hb

end SigmaModel.DriftMapRegularity
