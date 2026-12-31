module

public import SigmaModel.Proofs.Step.Orbit.FirstPrediction
public import SigmaModel.Proofs.Step.OrbitSupport.Rotation
public import SigmaModel.Proofs.Exp.LocalTerms.Geometry

/-! First relative-prediction derivatives in the plane's anchored rotation weights
(L1833–L1839). -/

public section

namespace SigmaModel.Orbit

open OrbitSupport ObsLoads
open scoped Matrix

private theorem row_abs_summable (g : StepGrid) (P : Lattice → Lattice → ℝ)
    {c B : ℝ} (hc : 0 ≤ c) (hB : ∀ x (S : Finset Lattice),
      ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) * |P x Y| ≤ B) (x : Lattice) :
    Summable fun z => |P x z| := by
  apply summable_of_sum_le (c := B) (fun z => abs_nonneg _)
  intro S
  refine (Finset.sum_le_sum ?_).trans (hB x S)
  intro z _
  apply le_mul_of_one_le_left (abs_nonneg _)
  apply Real.one_le_exp
  unfold StepGrid.centreDist
  positivity

private theorem relative_moment (g : StepGrid) (P : Lattice → Lattice → ℝ)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (hg : g.IsLawful)
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
      ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
        |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length)
    (x r : Lattice) :
    Summable fun z => |predArray g P x r z| * (1 + euclNorm z) ^ 8 := by
  obtain ⟨σ, K, _, hK, h⟩ := PredictionArray.proof c B hc hB
  let w : Lattice → ℝ := fun z => (1 + euclNorm z) ^ 8
  let a : Lattice → ℝ := predLinear g P x r
  let b : Lattice → ℝ := predQuadratic g P x r
  let e : Lattice → ℝ := fun z => predArray g P x r z - a z - b z
  have hS (S : Finset Lattice) := h g hg P hrow w (Or.inl rfl) x r S
  have hw (z : Lattice) : 0 ≤ w z := by dsimp [w]; positivity
  have h₁ := summable_of_sum_le (fun z => mul_nonneg (hw z) (abs_nonneg (a z)))
    (fun S => (hS S).1)
  have h₂ := summable_of_sum_le (fun z => mul_nonneg (hw z) (abs_nonneg (b z)))
    (fun S => (hS S).2.1)
  have h₃ := summable_of_sum_le (fun z => mul_nonneg (hw z) (abs_nonneg (e z)))
    (fun S => (hS S).2.2)
  apply ((h₁.add h₂).add h₃).of_nonneg_of_le (fun z => mul_nonneg (abs_nonneg _) (hw z))
  intro z
  have he : predArray g P x r z = a z + b z + e z := by dsimp [e]; ring
  change |predArray g P x r z| * w z ≤ w z * |a z| + w z * |b z| + w z * |e z|
  calc
    _ = |a z + b z + e z| * w z := by rw [← he]
    _ ≤ (|a z| + |b z| + |e z|) * w z :=
      mul_le_mul_of_nonneg_right ((abs_add_le (a z + b z) (e z)).trans
        (add_le_add (abs_add_le (a z) (b z)) le_rfl)) (hw z)
    _ = _ := by ring

theorem plane_first_prediction (n : ℕ) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : StepGrid), g.IsLawful → ∀ P : Lattice → Lattice → ℝ,
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      ∀ (x y : Lattice) (m : ℕ), m ≤ 8 → ∀ u : ℝ, 0 ≤ u →
      ∀ (A : Fin m → Lattice → Skew n) (V : Config Lattice n),
        (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          u * (1 + (Periods.plane.graphDist Y (g.index x) : ℝ)) ^ 8 * ‖v‖) →
        let U := fun t => rotateSpins A t V
        ‖iteratedFDeriv ℝ 1 (fun t =>
          (∑' Y, P y Y • (U t Y : Amb n)) - ∑' Y, P x Y • (U t Y : Amb n)) 0‖ ≤
          C * u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 / g.side := by
  obtain ⟨C, hC, h⟩ := first_prediction_derivative n c B hc hB
  refine ⟨256 * C, by positivity, ?_⟩
  intro g hg P hP x y m hm u hu A V hA U
  let o := g.index x
  let r := y - x
  let w := fun z : Lattice => 256 * u * (1 + euclNorm z) ^ 8
  let A' : Fin m → Lattice → Skew n := fun i z => A i (o + z)
  let V' : Config Lattice n := fun z => V (o + z)
  have hA' (z : Lattice) (i : Fin m) (v : Amb n) :
      ‖Matrix.toEuclideanLin (A' i z : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w z * ‖v‖ := by
    refine (hA i (o + z) v).trans ?_
    have hd : Periods.plane.graphDist (o + z) o = stepNorm z := by
      rw [graphDist_symm, plane_graphDist, add_sub_cancel_left]
    rw [hd]
    have hw : 1 + (stepNorm z : ℝ) ≤ 2 * (1 + euclNorm z) := by
      linarith [ExpLocalTerms.stepNorm_le_two z]
    have hw' : u * (1 + (stepNorm z : ℝ)) ^ 8 ≤ w z := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 8) hu).trans_eq ?_
      dsimp [w]
      rw [mul_pow]
      ring
    exact mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
  have hrow := row_abs_summable g P hc.le (fun x S => by
    simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using hP [] (by simp) x S)
  have hsum (t : Fin m → ℝ) (v : Lattice) :
      Summable fun z => P v z • (U t z : Amb n) := by
    apply Summable.of_norm
    simpa [norm_smul] using hrow v
  have he : (fun t => (∑' Y, P y Y • (U t Y : Amb n)) - ∑' Y, P x Y • (U t Y : Amb n)) =
      fun t => ∑' z, predArray g P x r z • (rotateSpins A' t V' z : Amb n) := by
    funext t
    rw [← (hsum t y).tsum_sub (hsum t x), ← (Equiv.addLeft o).tsum_eq]
    congr 1
    funext z
    change P y (o + z) • (U t (o + z) : Amb n) -
      P x (o + z) • (U t (o + z) : Amb n) = _
    rw [← sub_smul]
    have hr : x + r = y := by dsimp [r]; abel
    simp [predArray, hr, U, A', V', o, rotateSpins]
  have hsum' := relative_moment g P hc hB hg hP x r
  have hw₀ (z : Lattice) : 1 ≤ (1 + euclNorm z) ^ 8 :=
    one_le_pow₀ (le_add_of_nonneg_right (show 0 ≤ euclNorm z from Real.sqrt_nonneg _))
  have hs : ∀ k ≤ 1, Summable fun z => |predArray g P x r z| * w z ^ k := by
    intro k hk
    interval_cases k
    · simp only [pow_zero, mul_one]
      exact hsum'.of_nonneg_of_le (fun z => abs_nonneg _) fun z =>
        le_mul_of_one_le_right (abs_nonneg _) (hw₀ z)
    · simp only [pow_one, w]
      convert hsum'.mul_left (256 * u) using 1
      funext z
      ring
  rw [he]
  have hh := h g hg P hP x r m hm (256 * u) (by positivity) A' V' hA' hs
  refine hh.trans ?_
  have hr : euclNorm r ≤ (Periods.plane.graphDist y x : ℝ) := by
    rw [graphDist_symm, plane_graphDist]
    exact euclNorm_le_stepNorm _
  calc
    _ ≤ C * (256 * u) * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 / g.side := by
      have hn : 0 ≤ euclNorm r := Real.sqrt_nonneg _
      gcongr
    _ = _ := by ring

end SigmaModel.Orbit
