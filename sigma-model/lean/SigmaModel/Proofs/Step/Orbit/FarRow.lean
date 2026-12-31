module

public import SigmaModel.Proofs.Step.Long.RowMoment
public import SigmaModel.Proofs.Step.Long.Prediction
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! The predictor contribution outside the coarse test ball has an exponentially
small jet (L1836). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore MovedLongAux
open scoped Matrix

theorem far_row_jets (n : ℕ) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : StepGrid), g.IsLawful →
      ∀ (P : Lattice → Lattice → ℝ) (S : Finset Lattice) (o y : Lattice)
        (D u R : ℝ) (m : ℕ) (A : Fin m → Lattice → Skew n) (V : Config Lattice n),
      0 ≤ u → 0 ≤ R → 1 ≤ D → u * D ^ 8 ≤ 1 → m ≤ 8 →
      1 + (Periods.plane.graphDist (g.index y) o : ℝ) ≤ D →
      Summable (fun Y => Real.exp (c * (g.centreDist y Y / g.side)) * |P y Y|) →
      (∑' Y, Real.exp (c * (g.centreDist y Y / g.side)) * |P y Y|) ≤ B →
      (∀ Y ∉ S, R ≤ g.centreDist y Y / g.side) →
      (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (Periods.plane.graphDist Y o : ℝ)) ^ 8 * ‖v‖) →
      let a := fun Y => if Y ∈ S then 0 else P y Y
      LiftFlatScore.JetAt 8 (fun t => ∑' Y, a Y • (rotateSpins A t V Y : Amb n)) 0
        (C * Real.exp (-(c / 2) * R)) := by
  classical
  obtain ⟨C₀, hC₀, h₀⟩ := predictor_moment_uniform (show 0 < c / 2 by positivity) 64
  obtain ⟨C₁, hC₁, h₁⟩ := predictor_derivatives n
  refine ⟨C₁ * C₀ * B, by positivity, ?_⟩
  intro g hg P S o y D u R m A V hu hR hD huD hm hd hs hb hfar hA a
  let t (Y : Lattice) := g.centreDist y Y / g.side
  let expR := Real.exp (-(c / 2) * R)
  have ht (Y : Lattice) : 0 ≤ t Y := by dsimp [t, StepGrid.centreDist]; positivity
  have hle (Y : Lattice) : Real.exp (c / 2 * t Y) * |a Y| ≤
      expR * (Real.exp (c * t Y) * |P y Y|) := by
    by_cases hY : Y ∈ S
    · simp [a, hY]
      positivity
    · have he : Real.exp (c / 2 * t Y) ≤ expR * Real.exp (c * t Y) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hh := hfar Y hY
        change R ≤ t Y at hh
        nlinarith only [mul_le_mul_of_nonneg_left hh hc.le]
      simpa only [a, ite_eq_right hY, mul_assoc] using
        mul_le_mul_of_nonneg_right he (abs_nonneg (P y Y))
  have hs' : Summable (fun Y => Real.exp (c / 2 * t Y) * |a Y|) :=
    (hs.mul_left expR).of_nonneg_of_le (fun _ => by positivity) hle
  have hb' : (∑' Y, Real.exp (c / 2 * t Y) * |a Y|) ≤ expR * B := by
    refine (hs'.tsum_le_tsum hle (hs.mul_left expR)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  let P' : Lattice → Lattice → ℝ := fun _ => a
  have hplain (Y : Lattice) : foldKernel Periods.plane.lift Periods.plane.proj P' y Y = a Y := by
    rw [foldKernel_id (lift := Periods.plane.lift) (proj := Periods.plane.proj)
      (fun _ => rfl) (fun _ => rfl)]
  have hsum (k : ℕ) : Summable fun Y => |a Y| *
      (1 + (Periods.plane.graphDist Y (g.index y) : ℝ)) ^ k := by
    obtain ⟨C', _, h⟩ := predictor_moment_uniform (show 0 < c / 2 by positivity) k
    have hh := h (T := Periods.plane) (T' := Periods.plane) (A := P') hg y (g.index y) rfl hs' hb'
    simpa only [hplain] using hh.1
  have hmom (k : ℕ) (hk : k ≤ 64) :
      (∑' Y, |a Y| * (1 + (Periods.plane.graphDist Y (g.index y) : ℝ)) ^ k) ≤
        C₀ * (expR * B) := by
    have hh := h₀ (T := Periods.plane) (T' := Periods.plane) (A := P') hg y (g.index y) rfl hs' hb'
    have hh' : (∑' Y, |a Y| * (1 + (Periods.plane.graphDist Y (g.index y) : ℝ)) ^ 64) ≤
        C₀ * (expR * B) := by simpa only [hplain] using hh.2
    exact ((hsum k).tsum_le_tsum (fun Y => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hk) (abs_nonneg _))
      (hsum 64)).trans hh'
  have h := h₁ Periods.plane a o (g.index y) u (C₀ * (expR * B)) m A V hu hm
    (by positivity) hsum hmom hA
  refine ⟨h.1.contDiffAt, fun j hj => (h.2 j hj).trans ?_⟩
  have hbase : u * (1 + (Periods.plane.graphDist (g.index y) o : ℝ)) ^ 8 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) hu).trans huD
  calc
    _ ≤ C₁ * (C₀ * (expR * B)) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hbase)
    _ = _ := by dsimp [expR]; ring

end SigmaModel.Orbit
