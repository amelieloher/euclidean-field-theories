module

public import SigmaModel.Proofs.Cost.FixedPrediction.ChordPaths
public import SigmaModel.Proofs.Cost.FixedPrediction.RowEstimate
public import SigmaModel.Proofs.Cost.FixedPrediction.SpatialSum

/-! Counting norm of the scalar prediction contribution (L4965–L4986). -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
open Classical

namespace SigmaModel.CostFixedPrediction

variable {L J n : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ j, NeZero (t j)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- The mixed-norm estimate given a fixed unweighted chord budget and the
mass-one folded rows with their exponential bound. -/
theorem fixed_estimate (hL : 0 < L) (hX : (X).IsCompatible g J)
    (l h : ℕ) (hk : l + 1 + h < J) {q D a M S : ℝ} (hq : 2 ≤ q)
    (hM : 0 ≤ M)
    (μ : Measure ((X).LocHistory J n)) [IsProbabilityMeasure μ]
    (chords : ChordControl g μ (2*q).toNNReal (l+1+h) D)
    (P : Matrix ((X).Grp l) ((X).Grp (l+1)) ℝ) (hmass : ∀ x, ∑ y, P x y = 1)
    (hdecay : ∀ x y, |P x y| ≤ M * Real.exp (-a *
      (((X).per (l+1)).graphDist ((X).liftAncestor g l 1 x) y : ℝ)))
    (hmoment : ∑ u : (X).Grp (l+1), Real.exp (-a *
      (((X).per (l+1)).graphDist 0 u : ℝ)) *
      (1 + (((X).per (l+1)).graphDist 0 u : ℝ)) ^ 2 ≤ S)
    (F : (X).Grp (l+1+h) → (X).LocHistory J n → Matrix (Fin n) (Fin n) ℝ)
    (hFm : ∀ v, Measurable (F v))
    (hF : ∀ v, MemLp (fun state => Real.sqrt (soNormSq (F v state)))
      (ENNReal.ofReal (2*q)) μ)
    (hvan : ∀ v state, Matrix.toEuclideanLin (F v state)
      (state ⟨l+1+h, by omega⟩ v : Amb n) = 0) :
    let E := (X).liftAncestor g (l+1) h
    let e := (X).liftAncestor g l 1
    let horizontal := fun x (state : (X).LocHistory J n) =>
      Matrix.toEuclideanLin (F (E (e x)) state - ∑ y, P x y • F (E y) state)
        (state ⟨l, by omega⟩ x : Amb n)
    Bg.MixedNorm.squareNorm μ q horizontal ≤
      (Real.sqrt 2 * M * 2 * (4 * (L : ℝ)) * S) * D * (1 + (h+1 : ℕ)) *
        (L : ℝ) ^ ((h+1 : ℕ) / (2 : ℝ)) *
        Bg.MixedNorm.squareNorm μ (2*q) (fun v state => Real.sqrt (soNormSq (F v state))) := by
  intro E e horizontal
  let T := (X).per (l+1)
  let A := fun v => lpNorm (fun state => Real.sqrt (soNormSq (F v state)))
    (ENNReal.ofReal (2*q)) μ
  let w := fun (u : (X).Grp (l+1)) => Real.exp (-a * (T.graphDist 0 u : ℝ)) *
    (1 + (T.graphDist 0 u : ℝ))
  let c₀ := 2 * D * (1 + (h+1 : ℕ))
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity [chords.nonneg]
  have hP : ((2*q).toNNReal : ℝ≥0∞) = ENNReal.ofReal (2*q) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  have hw (u : (X).Grp (l+1)) : 0 ≤ w u := by dsimp [w]; positivity
  have hsum : ∑ u, w u * (1 + (T.graphDist 0 u : ℝ)) ≤ S := by
    simpa only [w, pow_two, mul_assoc] using hmoment
  have hpoint (x : (X).Grp l) : lpNorm (horizontal x) (ENNReal.ofReal q) μ ≤
      (Real.sqrt 2 * M * c₀) * ∑ u, w u *
        (if E (e x) ≠ E (e x+u) then A (E (e x)) + A (E (e x+u)) else 0) := by
    let u : (X).LocHistory J n → Amb n := fun state => state ⟨l, by omega⟩ x
    let v : (X).Grp (l+1+h) → (X).LocHistory J n → Amb n :=
      fun y state => state ⟨l+1+h, by omega⟩ y
    let c := fun y => c₀ * (1 + (T.graphDist (e x) y : ℝ))
    have hum : Continuous u := by dsimp [u]; fun_prop
    have hmem (y : (X).Grp (l+1)) : MemLp (u - v (E y)) (ENNReal.ofReal (2*q)) μ := by
      have hf : Continuous (u - v (E y)) := by dsimp [u, v]; fun_prop
      exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hb (y : (X).Grp (l+1)) :
        lpNorm (u - v (E y)) (ENNReal.ofReal (2*q)) μ ≤ c y := by
      have hbound := chords.endpoint_chord l h rfl hk x y
      rw [hP] at hbound
      have hb' : eLpNorm (u - v (E y)) (ENNReal.ofReal (2*q)) μ ≤
          ENNReal.ofReal (D * (1 + (h : ℝ) + 2 * (T.graphDist (e x) y : ℝ))) := hbound
      have hle : D * (1 + (h : ℝ) + 2 * (T.graphDist (e x) y : ℝ)) ≤ c y := by
        dsimp [c, c₀]
        push_cast
        rw [show 2 * D * (1 + ((h : ℝ) + 1)) * (1 + (T.graphDist (e x) y : ℝ)) =
            D * (2 * (1 + ((h : ℝ) + 1)) * (1 + (T.graphDist (e x) y : ℝ))) by ring]
        apply mul_le_mul_of_nonneg_left _ chords.nonneg
        nlinarith [Nat.cast_nonneg (α := ℝ) h,
          Nat.cast_nonneg (α := ℝ) (T.graphDist (e x) y),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) h)
            (Nat.cast_nonneg (α := ℝ) (T.graphDist (e x) y))]
      rw [← toReal_eLpNorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hb'.trans (ENNReal.ofReal_le_ofReal hle))).trans_eq
        (ENNReal.toReal_ofReal (by dsimp [c]; positivity))
    have hbase (y : (X).Grp (l+1)) :
        lpNorm (u - v (E (e x))) (ENNReal.ofReal (2*q)) μ ≤ c y := by
      refine (hb (e x)).trans ?_
      dsimp [c]
      rw [ObsLoads.graphDist_self]
      gcongr
      exact Nat.cast_nonneg _
    have hrow := prediction_row_lp (μ := μ) (by linarith : 1 ≤ q) E (e x)
      (P x) (hmass x) F u v hum.measurable hFm hvan hF c hmem
      (fun y => ⟨hbase y, hb y⟩)
    have hbound : lpNorm (horizontal x) (ENNReal.ofReal q) μ ≤
        Real.sqrt 2 * ∑ y, |P x y| * c y *
          (if E (e x) ≠ E y then A (E (e x)) + A (E y) else 0) := hrow
    refine hbound.trans ?_
    calc
      _ ≤ Real.sqrt 2 * ∑ y, (M * Real.exp (-a * (T.graphDist (e x) y : ℝ))) *
          c y * (if E (e x) ≠ E y then A (E (e x)) + A (E y) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdecay x y)
          (by dsimp [c]; positivity))
        split
        · exact add_nonneg lpNorm_nonneg lpNorm_nonneg
        · exact le_rfl
      _ = (Real.sqrt 2 * M * c₀) * ∑ y, (Real.exp (-a * (T.graphDist (e x) y : ℝ)) *
          (1 + (T.graphDist (e x) y : ℝ))) *
          (if E (e x) ≠ E y then A (E (e x)) + A (E y) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        dsimp [c]
        ring
      _ = _ := by
        congr 1
        refine Fintype.sum_equiv (Equiv.addLeft (-e x)) _ _ (fun y => ?_)
        have hd := Tools.graphDist_translate T (e x) y (-e x)
        change _ = w (-e x + y) *
          (if E (e x) ≠ E (e x + (-e x + y)) then
            A (E (e x)) + A (E (e x + (-e x + y))) else 0)
        rw [← add_assoc, add_neg_cancel, zero_add]
        dsimp [w]
        rw [show T.graphDist 0 (-e x + y) = T.graphDist (e x) y by
          simpa [add_comm] using hd]
  have he := weighted_counting hL hX l h hk.le A w hw (Real.sqrt 2 * M * c₀) S
    (by positivity [hM, hc₀]) hsum (fun x => lpNorm (horizontal x) (ENNReal.ofReal q) μ)
    (fun _ => lpNorm_nonneg) hpoint
  unfold Bg.MixedNorm.squareNorm
  refine he.trans_eq ?_
  dsimp [c₀, A]
  ring

end SigmaModel.CostFixedPrediction
