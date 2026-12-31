module

public import SigmaModel.Proofs.Drift.OneStep.StripLimit
public import SigmaModel.Statements.Drift.MapRegularity

/-!
# Converting the correction entry norm to scalar strip bounds

L2387 and L2406. The output rate of the correction is chosen
before the smaller strip rate, allowing the entry bound to be
summed into a scalar strip bound.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

/-- The scalar row obtained from a two-slot tensor by a unit colour. -/
@[expose] noncomputable def scalarCorrectionRow {d : ℕ} (hd : 0 < d)
    (T : DriftTensor d Lattice 2) : Lattice → ℝ :=
  fun x => T ![0, x] (fun _ => EuclideanSpace.single ⟨0, hd⟩ 1)

theorem scalarCorrectionRow_decay {d : ℕ} (hd : 0 < d)
    {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (T : DriftTensor d Lattice 2)
    (hn : driftTensorNorm (fun x y => euclNorm (y - x)) c T ≤ ENNReal.ofReal B) :
    ∀ x, |scalarCorrectionRow hd T x| ≤ B * Real.exp (-c * euclNorm x) := by
  intro x
  let I : Fin 2 → Lattice := ![0,x]
  let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0,hd⟩ 1
  have hw : ∀ i, ‖w i‖ ≤ 1 := by intro i; simp [w]
  let D := ⨆ i : Fin 2, ⨆ j : Fin 2, euclNorm (I j - I i)
  have hd' : euclNorm x ≤ D := by
    have h₁ : euclNorm (I 1 - I 0) ≤ ⨆ j : Fin 2, euclNorm (I j - I 0) :=
      le_ciSup (Finite.bddAbove_range (fun j : Fin 2 => euclNorm (I j - I 0))) 1
    have h₂ : (⨆ j : Fin 2, euclNorm (I j - I 0)) ≤ D :=
      le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => ⨆ j : Fin 2, euclNorm (I j - I i))) 0
    simpa [I] using h₁.trans h₂
  have hb : ENNReal.ofReal (Real.exp (c * D) * |T I w|) ≤
      driftTensorNorm (fun x y => euclNorm (y - x)) c T := by
    unfold driftTensorNorm
    exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  have h : Real.exp (c * D) * |T I w| ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp (hb.trans hn)
  have h' := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd' hc)) (abs_nonneg (T I w))).trans h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [scalarCorrectionRow, I, w, mul_comm] using h')

/-- A row with exponential decay is localized at a sufficiently small
strip width. -/
theorem scalar_weighted_of_decay {c h B : ℝ} (hh : 0 ≤ h) (hc : 2 * h < c) (hB : 0 ≤ B)
    {k : Lattice → ℝ} (hk : ∀ x, |k x| ≤ B * Real.exp (-c * euclNorm x)) :
    Summable (fun x => |k x| * Real.exp (h * latticeSize x)) := by
  have hs := (DriftHighPrediction.lattice_exp_summable (sub_pos.mpr hc)).mul_left B
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  refine (mul_le_mul_of_nonneg_right (hk x) (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  linarith [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x) hh]

theorem scalarCorrectionRow_strip {d : ℕ} (hd : 0 < d)
    {c h B : ℝ} (hh : 0 < h) (hc : 2 * h < c) (hB : 0 ≤ B)
    (T : DriftTensor d Lattice 2)
    (hn : driftTensorNorm (fun x y => euclNorm (y - x)) c T ≤ ENNReal.ofReal B) :
    let k := scalarCorrectionRow hd T
    Summable (fun x => |k x| * Real.exp (h * latticeSize x)) ∧
      driftStripNorm k h ≤ ENNReal.ofReal (B * DriftHighPrediction.latticeExpSum (c - 2 * h)) := by
  have hd' := scalarCorrectionRow_decay hd (by linarith : 0 ≤ c) hB T hn
  exact ⟨scalar_weighted_of_decay hh.le hc hB hd', stripNorm_of_decay hh hc hB hd'⟩

end SigmaModel.DriftMapOneStepBounds
