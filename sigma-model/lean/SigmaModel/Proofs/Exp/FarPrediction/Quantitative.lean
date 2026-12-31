module

public import SigmaModel.Proofs.Exp.FarPrediction.LocalComparison
public import SigmaModel.Proofs.Exp.FarPrediction.TailJets
public import SigmaModel.Proofs.Exp.FarPrediction.Scales
public import SigmaModel.Proofs.Exp.FarPrediction.SmoothPrediction

/-! Combining the local comparison and the full predictor tail (L1390–L1402). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof ObsFold ExpCentreMean
open scoped Matrix

@[expose] def comparisonConstant (R C Cchart : ℝ) : ℝ :=
  (Cchart * (muConstant R) ^ 2 + meanConstant R + R * 32768) * (128 * C) ^ 2 + 1

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G') (x : G)

open Classical in
theorem quantitative {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hc₀ : X.S.c₀ ≤ 1)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hx : x ∈ X.free s.B s.m) (ho : X.T.blockOf X.g X.T' x = o)
    {R C Cchart c B cw Cw a T r₀ K : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    (hCchart : 0 < Cchart) (hB₀ : 0 ≤ B) (hlarge : X.toStepData.IsLarge 20 K)
    (hscale : ComparisonScales X.toStepData R C (muConstant R) c B cw Cw a T r₀)
    (halg : FoldedAlgebra (X.O.fold X.T X.T') X.S.c₀ X.T X.T')
    (hcutRoot : AbsBound X.ker.root)
    (hFull : StepRowBudgets R (X.O.fold X.T X.T'))
    (hCut : StepRowBudgets R X.ker)
    (hErr : StepRowErrors (cutError X.toStepData c B) (X.O.fold X.T X.T') X.ker)
    (hP : RowBudget X.ker.pred R) (hMass : ∀ x, (∑' Y, X.ker.pred x Y) = 1)
    (hPrec : ∀ y j, X.prec y j = X.prec j y)
    (hCov : ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ R)
    (hDef : ∑ y ∈ X.free s.B s.m,
      |windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 y x| ≤
        Cw * Real.exp (-cw * X.range))
    (hDr : ∀ h ∈ X.rows s.B s.m, ∑ y ∈ X.free s.B s.m, |X.rowK h y| ≤ R)
    (hDc : ∀ y ∈ X.free s.B s.m, ∑ h ∈ X.rows s.B s.m, |X.rowK h y| ≤ R)
    (hTail : Summable fun Y => |X.ker.pred x Y| *
      (if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ 64))
    {tailB : ℝ} (hTailB : (∑' Y, |X.ker.pred x Y| *
      (if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ 64)) ≤ tailB)
    (hTailSmall : 2 * (8 * C) ^ 8 * tailB ≤
      T * Real.exp (-(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1)))
    {m : ℕ} (hm : m ≤ 8) (A : Fin m → G' → Skew n)
    (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖)
    (hspin : ∀ (A : Fin m → G' → Skew n) (V : Config G' n) (i : G'),
      ContDiff ℝ 8 (fun z => (rotateSpins A z V i : Amb n)) ∧
      ∀ w : ℝ, 0 ≤ w →
        (∀ j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
        ∀ z (j : ℕ), j ≤ 8 →
          ‖iteratedFDeriv ℝ j (fun z => (rotateSpins A z V i : Amb n)) z‖ ≤ (C * m * w) ^ j)
    (hChart : ∀ {e : (Fin m → ℝ) → Sph n} {w : (Fin m → ℝ) → Amb n} {a b : ℝ},
      b ≤ 1 / 16 → PointJets 8 0 a (fun z => (e z : Amb n)) → PointJets 8 0 b w →
      (∀ z, inner ℝ (e z : Amb n) (w z) = 0) →
      PointJets 8 0 (Cchart * a * b ^ 2)
        (fun z => (chartSpin (e z) (w z) : Amb n) - ((e z : Amb n) + w z))) :
    PointJets 8 (0 : Fin m → ℝ) (comparisonConstant R C Cchart * X.big ^ 16 * X.u ^ 2)
      (fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
        ∑' Y, X.ker.pred x Y • (rotateSpins A z s.V Y : Amb n)) ∧
      ‖X.mu s x‖ ≤ 1 / 16 := by
  let δ := deltaScale X.toStepData C
  have hδ : 0 ≤ δ := hscale.delta_pos
  have hu : 0 ≤ X.u' := hlarge.ratioU.1.le.trans hlarge.ratioU.2.1
  have hsmall : C * 8 * (X.u' * (1 + (X.M : ℝ)) ^ 8) ≤ 1 := by
    have h := hscale.delta_small
    unfold deltaScale at h
    linarith
  have hu' : X.u' ≤ 1 := by
    have h := hscale.delta_small
    have hp : 1 ≤ (1 + (X.M : ℝ)) ^ 8 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
    have hle : X.u' ≤ δ := by
      unfold δ deltaScale
      exact (le_mul_of_one_le_right hu hp).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    exact hle.trans h
  obtain ⟨hv, hrel⟩ := local_spin_jets X s o A hg.lawful hc hgood hf hscale.geometry
    hu hA hC hm hspin hsmall
  obtain ⟨hloc, hμ⟩ := comparison_local X s o A hg hc ha hc₀ hB hf hscale.geometry hx ho
    (R := R) (δ := δ) (τ := cutError X.toStepData c B) (Cchart := Cchart)
    hR hδ hscale.delta_small hscale.delta_mean hscale.chart
    (by unfold cutError; positivity) hscale.cut hChart halg hcutRoot hFull hCut hErr hP hMass
    hPrec hCov (hDef.trans hscale.defect) hDr hDc hv hrel
  have htail := exterior_jet X s o A hm hu hu' hA hC (fun i => hspin A s.V i) x
    halg.pred hTail hTailB
  have htail' := htail.weaken (hTailSmall.trans hscale.exterior)
  have h := hloc.sub htail'
  have he : (fun z => ((X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
      act X.ker.pred (fun Y => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)) x) -
      (act X.ker.pred (fun Y => (rotateSpins A z s.V Y : Amb n)) x -
        act X.ker.pred
          (fun Y => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)) x)) =
      fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
        ∑' Y, X.ker.pred x Y • (rotateSpins A z s.V Y : Amb n) := by
    funext z
    simp only [act]
    abel
  rw [he] at h
  refine ⟨h.weaken ?_, hμ⟩
  have hp : 1 ≤ X.big ^ 16 := one_le_pow₀ hlarge.normal.big
  have hmean : 0 ≤ meanConstant R := by unfold meanConstant; positivity
  have hconstant : 0 ≤ Cchart * (muConstant R) ^ 2 + meanConstant R + R * 32768 := by positivity
  have hδsq := pow_le_pow_left₀ hδ hscale.upper 2
  calc
    _ ≤ (Cchart * (muConstant R) ^ 2 + meanConstant R + R * 32768) *
        (128 * C * X.big ^ 8 * X.u) ^ 2 + X.big ^ 16 * X.u ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hδsq hconstant)
        (le_mul_of_one_le_left (sq_nonneg _) hp)
    _ = _ := by unfold comparisonConstant; ring

end SigmaModel.FarPrediction
