module

public import SigmaModel.Proofs.Spin.Contraction.PointGeometry

/-!
# Realized mean and direction bounds
L3441–L3445. The mean and its translated velocity obey the same
quadratic estimate, and the absolute row sum controls the global norms.
-/

@[expose] public section

namespace SigmaModel.SpinContraction

open Bg

noncomputable section

namespace PredictionPoint

variable {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
variable (P : PredictionPoint L r n S S')

def meanAt (x : (spinAux L r).Grp 0) : Amb n :=
  WithLp.toLp 2 fun j => P.mean (x,j)
def dirAt (u : S' → Amb n) (y : (spinAux L r).Grp 1) : Amb n :=
  (spinNoise P.D.b)⁻¹ • spinProj (P.pole : Amb n) (u (P.outLabel y))
def translatedAt (u : S' → Amb n) (x : (spinAux L r).Grp 0) : Amb n :=
  WithLp.toLp 2 fun j => P.translated u (x,j)

/-- Bounds coming exclusively from the prediction rows. -/
structure RowBounds (B Babs : ℝ) : Prop where
  meanCentre : ‖P.meanAt (P.inLabel P.x)‖ ≤ 2 * P.J * (P.outputSize - 1) * B
  meanDiff : ∀ y : S, ‖P.meanAt (P.inLabel y) - P.meanAt (P.inLabel P.x)‖ ≤
    (2 * B / L) * P.J * (P.outputSize - 1) * euclNorm (y.1 - P.x.1) ^ 2
  meanSup : ∀ x, ‖P.meanAt x‖ ≤ Babs * (48 * 4 ^ 12) * P.D.σ ^ 12
  dirSup : ∀ u, SpinVelocity P.Y P.b' P.V u →
    ∀ y, ‖P.dirAt u y‖ ≤ (32 * 4 ^ 20) * P.D.σ ^ 20
  translatedSup : ∀ u, SpinVelocity P.Y P.b' P.V u →
    ∀ x, ‖P.translatedAt u x‖ ≤ Babs * (32 * 4 ^ 20) * P.D.σ ^ 20
  translatedCentre : ∀ u, SpinVelocity P.Y P.b' P.V u →
    ‖P.translatedAt u (P.inLabel P.x)‖ ≤ 2 * B
  translatedDiff : ∀ u, SpinVelocity P.Y P.b' P.V u → ∀ y : S,
    ‖P.translatedAt u (P.inLabel y) - P.translatedAt u (P.inLabel P.x)‖ ≤
      (2 * B / L) * euclNorm (y.1 - P.x.1) ^ 2
  translatedTangent : ∀ u x, inner ℝ (P.pole : Amb n) (P.translatedAt u x) = 0

end PredictionPoint

/-- Instantiate the fixed-centre and absolute row estimates at the actual point. -/
theorem point_row_bounds {L n : ℕ} [NeZero L] {b b' J : ℝ}
    (D : SpinAuxiliary L (spinRadius 1 b) n) (φ : ℝ → ℝ) (o : Lattice)
    (x : spinWindow o (spinRadius 1 b)) (hx : x.1 = o)
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (hY : Y.1 = (ordinaryGrid φ L).index o)
    (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n)
    (hV : spinGood b' 3 V) (hb' : 1 < b') (hJ : 1 ≤ J)
    (hlog : 1 ≤ Real.log b') (hlog' : Real.log b' ≤ 4 * D.σ)
    (hσ : 1 ≤ D.σ) (hg : 0 < spinNoise D.b)
    (hRatio : spinNoise b' / spinNoise D.b ≤ 2)
    {B Babs : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ (w : (spinAux L (spinRadius 1 b)).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L (spinRadius 1 b)).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, D.ops.pred (inputLabel (ordinaryGrid φ L) o x) y • w y
      ‖v o‖ ≤ B ∧ ∀ x, ‖v x - v o‖ ≤ B / L * euclNorm (x - o) ^ 2)
    (habs : ∀ x, ∑ y, |D.ops.pred x y| ≤ Babs) :
    (stepPoint b b' J D φ o x Y hS V).RowBounds B Babs := by
  let P := stepPoint b b' J D φ o x Y hS V
  change P.RowBounds B Babs
  have hb : 0 < spinNoise b' := by unfold spinNoise; positivity
  have hz : SpinVelocity Y b' V (fun _ => 0) := fun y => by
    simp only [inner_zero_right, norm_zero, true_and]
    positivity
  have hmean (u : _ → Amb n) (hu : SpinVelocity Y b' V u) :=
    step_mean_bounds D (ordinaryGrid φ L) o Y hY hS V b' J hb (zero_lt_one.trans_le hJ)
      hg hRatio u hu hB hrow
  have hpoly (u : _ → Amb n) (hu : SpinVelocity Y b' V u) :=
    lifted_output_polynomial D hb' hlog hlog' hσ hg hRatio
      ((ordinaryGrid φ L).index o) Y hY hS V hV u hu
  have hcentre := P.pole_eq hY
  have hdir (u : _ → Amb n) (hu : SpinVelocity Y b' V u) (y : _) :
      ‖P.dirAt u y‖ ≤ (32 * 4 ^ 20) * D.σ ^ 20 := by
    unfold PredictionPoint.dirAt
    rw [hcentre]
    exact (hpoly u hu).2 y
  have hpred (u : _ → Amb n) (x : _) :
      P.translatedAt u x = ∑ y, D.ops.pred x y • P.dirAt u y :=
    coordinatePrediction_vector D (P.dirAt u) x
  have hmx (x : _) : P.meanAt x = ∑ y, D.ops.pred x y • D.coords P.output y :=
    mean_vector D _ _
  have hm₀ := hmean _ hz
  refine ⟨?_, ?_, ?_, hdir, ?_, ?_, ?_, ?_⟩
  · change ‖(WithLp.toLp 2 fun j => P.mean (inputLabel P.grid P.o x.1,j) : Amb n)‖ ≤ _
    rw [hx]
    exact hm₀.1
  · intro y
    change ‖P.meanAt (inputLabel P.grid P.o y.1) -
      P.meanAt (inputLabel P.grid P.o x.1)‖ ≤
      (2 * B / L) * J * (P.outputSize - 1) * euclNorm (y.1 - x.1) ^ 2
    rw [hx]
    exact hm₀.2.2.1 y.1
  · intro x
    rw [hmx]
    exact (row_sup_norm (D.ops.pred x) (D.coords P.output) (by positivity)
      (habs x) (hpoly _ hz).1).trans_eq (by change _ = Babs * (48 * 4 ^ 12) * D.σ ^ 12; ring)
  · intro u hu x
    rw [hpred]
    exact (row_sup_norm (D.ops.pred x) (P.dirAt u) (by positivity)
      (habs x) (hdir u hu)).trans_eq (by change _ = Babs * (32 * 4 ^ 20) * D.σ ^ 20; ring)
  · intro u hu
    change ‖P.translatedAt u (inputLabel P.grid P.o x.1)‖ ≤ _
    rw [hx]
    have H := (hmean u hu).2.1
    change ‖(WithLp.toLp 2 fun j => coordinatePrediction D (fun j =>
      ((spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (u (P.outLabel j.1)) : Amb n) j.2)
      (inputLabel P.grid P.o o,j) : Amb n)‖ ≤ _ at H
    unfold PredictionPoint.translatedAt PredictionPoint.translated PredictionPoint.dir
    rw [hcentre]
    exact H
  · intro u hu y
    have H := (hmean u hu).2.2.2 y.1
    change ‖P.translatedAt u (inputLabel P.grid P.o y.1) -
      P.translatedAt u (inputLabel P.grid P.o x.1)‖ ≤
      2 * B / L * euclNorm (y.1 - x.1) ^ 2
    rw [hx]
    unfold PredictionPoint.translatedAt PredictionPoint.translated PredictionPoint.dir
    rw [hcentre]
    exact H
  · intro u x
    rw [hpred, inner_sum]
    apply Finset.sum_eq_zero
    intro y _
    rw [real_inner_smul_right]
    have h : inner ℝ (P.pole : Amb n) (P.dirAt u y) = 0 := by
      unfold PredictionPoint.dirAt
      simp [spinProj, real_inner_smul_right, inner_sub_right]
    rw [h, mul_zero]

end

end SigmaModel.SpinContraction

