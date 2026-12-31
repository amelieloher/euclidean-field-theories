module

public import SigmaModel.Proofs.Spin.Contraction.ScaledRows
public import SigmaModel.Proofs.Spin.Contraction.ChartGeometry
public import SigmaModel.Proofs.Spin.Contraction.UniformRowMass
public import SigmaModel.Proofs.Spin.Contraction.FixedPolePrediction

/-!
# Bounds for the mean and translated direction in the actual chart

L3439–L3445. The lifted output size controls the centered mean, admissible
output directions give the contracted velocity, and the absolute row
sum supplies polynomial sup-norm bounds.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- The coordinate representation agrees with the vector-valued row action. -/
theorem coordinatePrediction_vector {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (w : (spinAux L r).Grp 1 → Amb n)
    (x : (spinAux L r).Grp 0) :
    (WithLp.toLp 2 fun j => coordinatePrediction D (fun p => w p.1 p.2) (x,j) : Amb n) =
      ∑ y, D.ops.pred x y • w y := by
  ext j
  change coordinatePrediction D (fun p => w p.1 p.2) (x,j) = _
  rw [coordinatePrediction_apply]
  simp [smul_eq_mul]

theorem mean_vector {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n) (x : (spinAux L r).Grp 0) :
    (WithLp.toLp 2 fun j => D.mean V (x,j) : Amb n) =
      ∑ y, D.ops.pred x y • D.coords V y := by
  ext j
  simp [SpinAuxiliary.mean, smul_eq_mul]

/-- Input and derivative means satisfy the exact normalized quadratic estimates
and polynomial sup-norm bounds used by the moment and tail arguments. -/
theorem step_mean_bounds {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (o : Lattice) {S' : Finset Lattice} (Y : S') (hY : Y.1 = g.index o)
    (hS : ∀ y : (spinAux L r).Grp 1, g.index o + ((spinAux L r).per 1).lift y ∈ S')
    (V : Config S' n) (b J : ℝ) (hb : 0 < spinNoise b) (hJ : 0 < J)
    (hg : 0 < spinNoise D.b) (hRatio : spinNoise b / spinNoise D.b ≤ 2)
    (u : S' → Amb n) (hu : SpinVelocity Y b V u) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ (w : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L r).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, D.ops.pred (inputLabel g o x) y • w y
      ‖v o‖ ≤ B ∧ ∀ x, ‖v x - v o‖ ≤ B / L * euclNorm (x - o) ^ 2) :
    let p := liftedOutputLabel (g.index o) hS
    let v := V ∘ p
    let h := fun y => (spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (u (p y))
    let m := D.mean v
    let h₀ : FixedPoleOut L r n := fun j => h j.1 j.2
    let U := coordinatePrediction D h₀
    let a := (spinSize Y b J V).toReal
    let m' := fun x : Lattice => (WithLp.toLp 2 fun j => m (inputLabel g o x,j) : Amb n)
    let U' := fun x : Lattice => (WithLp.toLp 2 fun j => U (inputLabel g o x,j) : Amb n)
    ‖m' o‖ ≤ 2 * J * (a - 1) * B ∧ ‖U' o‖ ≤ 2 * B ∧
    (∀ x, ‖m' x - m' o‖ ≤ (2 * B / L) * J * (a - 1) * euclNorm (x - o) ^ 2) ∧
    ∀ x, ‖U' x - U' o‖ ≤ (2 * B / L) * euclNorm (x - o) ^ 2 := by
  intro p v h m h₀ U a m' U'
  obtain ⟨hW, hH⟩ := liftedOutput_weights D (g.index o) Y hY hS V b J hb hJ hg u hu
  have hA : 1 ≤ a := (spinSize_chord_weight Y hb hJ V).1
  let Sw := J * (a - 1) * (spinNoise b / spinNoise D.b)
  let Sh := spinNoise b / spinNoise D.b
  have hSw : 0 ≤ Sw := mul_nonneg (mul_nonneg hJ.le (sub_nonneg.mpr hA)) (div_nonneg hb.le hg.le)
  have hSh : 0 ≤ Sh := div_nonneg hb.le hg.le
  obtain ⟨⟨hm₀, hmd⟩, hU₀, hUd⟩ :=
    lifted_mean_velocity_weights D g o (D.coords v) h hB hSw hSh hW hH hrow
  have hmEq (x : Lattice) : m' x = ∑ y, D.ops.pred (inputLabel g o x) y • D.coords v y :=
    mean_vector D v _
  have hUEq (x : Lattice) : U' x = ∑ y, D.ops.pred (inputLabel g o x) y • h y :=
    coordinatePrediction_vector D h _
  have hSw2 : Sw ≤ 2 * J * (a - 1) := by
    dsimp only [Sw]
    nlinarith only [mul_le_mul_of_nonneg_left hRatio
      (mul_nonneg hJ.le (sub_nonneg.mpr hA))]
  have hLp : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmEq]
    exact hm₀.trans (mul_le_mul_of_nonneg_right hSw2 hB)
  · rw [hUEq]
    exact hU₀.trans (mul_le_mul_of_nonneg_right hRatio hB)
  · intro x
    rw [hmEq, hmEq]
    exact (hmd x).trans ((mul_le_mul_of_nonneg_right hSw2 (by positivity)).trans_eq (by ring))
  · intro x
    rw [hUEq, hUEq]
    exact (hUd x).trans ((mul_le_mul_of_nonneg_right hRatio (by positivity)).trans_eq (by ring))

end SigmaModel.SpinContraction
