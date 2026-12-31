module

public import SigmaModel.Proofs.Step.Orbit.PlanePrediction
public import SigmaModel.Proofs.Step.Orbit.PredictionPath

/-! Relative predictor bounds, separating the first derivative from orders two to eight
(L1833–L1840 and L1866). -/

public section

namespace SigmaModel.Orbit

open MovedLongAux
open scoped Matrix

theorem relative_prediction_orders (n : ℕ) (c B B' : ℝ)
    (hc : 0 < c) (hB : 0 < B) (hB' : 0 ≤ B') :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : StepGrid), g.IsLawful →
      ∀ (P : Lattice → Lattice → ℝ),
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      ∀ (x y : Lattice) (m : ℕ), m ≤ 8 → ∀ (u D ρ : ℝ),
      0 ≤ u → 1 ≤ D → 0 ≤ ρ → u * D ^ 8 ≤ 1 →
      1 + (Periods.plane.graphDist (g.index y) (g.index x) : ℝ) ≤ D →
      ∀ (A : Fin m → Lattice → Skew n) (V : Config Lattice n)
        (p : Config Lattice n → Lattice → Amb n),
      (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (Periods.plane.graphDist Y (g.index x) : ℝ)) ^ 8 * ‖v‖) →
      (∀ z ∈ ({x, y} : Finset Lattice), ∀ k : ℕ,
        Summable fun Y => |P z Y| * (1 + (Periods.plane.graphDist Y (g.index z) : ℝ)) ^ k) →
      (∀ z ∈ ({x, y} : Finset Lattice), ∀ k ≤ 64,
        (∑' Y, |P z Y| * (1 + (Periods.plane.graphDist Y (g.index z) : ℝ)) ^ k) ≤ B') →
      (∀ z ∈ ({x, y} : Finset Lattice), PolynomialJetAt Periods.plane (g.index z) 8 u
        (fun U => p U z - ∑' Y, P z Y • (U Y : Amb n)) V ρ) →
      let U := fun t => rotateSpins A t V
      let R := fun t => p (U t) y - p (U t) x
      ContDiffAt ℝ 8 R 0 ∧
      ‖iteratedFDeriv ℝ 1 R 0‖ ≤
        C * u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 / g.side +
          C * D ^ 64 * ρ ∧
      ∀ j ≤ 8, 2 ≤ j → ‖iteratedFDeriv ℝ j R 0‖ ≤
        C * D ^ 64 * (u ^ 2 + ρ) := by
  classical
  obtain ⟨C₁, hC₁, hfirst⟩ := plane_first_prediction n c B hc hB
  obtain ⟨C₂, hC₂, hpaths⟩ := predicted_path_orders n
  let C := 1 + C₁ + 2 * C₂ * B' + 2 * (8 : ℝ) ^ 8
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [mul_nonneg (zero_le_one.trans hC₂) hB']
  refine ⟨C, hC, ?_⟩
  intro g hg P hP x y m hm u D ρ hu hD hρ huD hd A V p hA hs hb hf U R
  have hx : x ∈ ({x, y} : Finset Lattice) := by simp
  have hy : y ∈ ({x, y} : Finset Lattice) := by simp
  have hd' (z : Lattice) (hz : z ∈ ({x, y} : Finset Lattice)) :
      1 + (Periods.plane.graphDist (g.index z) (g.index x) : ℝ) ≤ D := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [ObsLoads.graphDist_self, Nat.cast_zero, add_zero]
      exact hD
    · exact hd
  have hp (z : Lattice) (hz : z ∈ ({x, y} : Finset Lattice)) :=
    hpaths Periods.plane (P z) (g.index x) (g.index z) u B' ρ m A V (fun U => p U z)
      hu hB' hm (hs z hz) (hb z hz) hA (hf z hz)
  have he (z : Lattice) (hz : z ∈ ({x, y} : Finset Lattice)) :=
    polynomial_operator Periods.plane (g.index z) (g.index x) hu (hf z hz) A hA
  have hcost (z : Lattice) (hz : z ∈ ({x, y} : Finset Lattice)) (j : ℕ) (hj : j ≤ 8) :
      ((m : ℝ) * (1 + (Periods.plane.graphDist (g.index z) (g.index x) : ℝ)) ^ 8) ^ j *
        ρ ≤ 8 ^ 8 * D ^ 64 * ρ := by
    rw [mul_pow, ← pow_mul]
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    gcongr
    · exact (pow_le_pow_left₀ (by positivity) hm' j).trans
        (pow_le_pow_right₀ (by norm_num) hj)
    · exact (pow_le_pow_left₀ (by positivity) (hd' z hz) _).trans
        (pow_le_pow_right₀ hD (by omega))
  have hR : ContDiffAt ℝ 8 R 0 := (hp y hy).1.sub (hp x hx).1
  refine ⟨hR, ?_, fun j hj hj₂ => ?_⟩
  · let F := fun t => (∑' Y, P y Y • (U t Y : Amb n)) -
        ∑' Y, P x Y • (U t Y : Amb n)
    let E := fun z t => p (U t) z - ∑' Y, P z Y • (U t Y : Amb n)
    have hEq : R = F + (E y - E x) := by funext t; dsimp [R, F, E]; abel
    have hEs : ContDiffAt ℝ 8 (E y - E x) 0 := (he y hy).1.sub (he x hx).1
    have hFs : ContDiffAt ℝ 8 F 0 := by
      have hEq' : F = R - (E y - E x) := by funext t; dsimp [R, F, E]; abel
      rw [hEq']
      exact hR.sub hEs
    rw [hEq, iteratedFDeriv_add_apply (hFs.of_le (by norm_num))
      (hEs.of_le (by norm_num)), iteratedFDeriv_sub_apply
        ((he y hy).1.of_le (by norm_num)) ((he x hx).1.of_le (by norm_num))]
    apply (norm_add_le _ _).trans
    have h := hfirst g hg P hP x y m hm u hu A V hA
    have h₁ := ((he y hy).2 1 (by omega)).trans (hcost y hy 1 (by omega))
    have h₂ := ((he x hx).2 1 (by omega)).trans (hcost x hx 1 (by omega))
    refine (add_le_add h ((norm_sub_le _ _).trans (add_le_add h₁ h₂))).trans ?_
    have hC₁' : C₁ ≤ C := by
      dsimp [C]
      linarith [mul_nonneg (zero_le_one.trans hC₂) hB']
    have hC₈ : 2 * (8 : ℝ) ^ 8 ≤ C := by
      dsimp [C]
      linarith [mul_nonneg (zero_le_one.trans hC₂) hB']
    refine add_le_add ?_ ?_
    · gcongr
    · calc
        _ = (2 * (8 : ℝ) ^ 8) * D ^ 64 * ρ := by ring
        _ ≤ _ := by gcongr
  · have hdif := iteratedFDeriv_sub_apply ((hp y hy).1.of_le
        (show (j : WithTop ℕ∞) ≤ 8 by exact_mod_cast hj))
        ((hp x hx).1.of_le (by exact_mod_cast hj))
    change iteratedFDeriv ℝ j R 0 = _ at hdif
    rw [hdif]
    apply (norm_sub_le _ _).trans
    have hpow (z : Lattice) (hz : z ∈ ({x, y} : Finset Lattice)) :
        (u * (1 + (Periods.plane.graphDist (g.index z) (g.index x) : ℝ)) ^ 8) ^ j ≤
          u ^ 2 * D ^ 64 := by
      have hu1 : u ≤ 1 := by
        refine (le_mul_of_one_le_right hu (one_le_pow₀ hD)).trans huD
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (pow_le_pow_of_le_one hu hu1 hj₂)
        ((pow_le_pow_left₀ (by positivity) (hd' z hz) _).trans
          (pow_le_pow_right₀ hD (by omega))) (by positivity) (by positivity)
    have hbound (z : Lattice) (hz : z ∈ ({x, y} : Finset Lattice)) :
        ‖iteratedFDeriv ℝ j (fun t => p (U t) z) 0‖ ≤
          C₂ * B' * (u ^ 2 * D ^ 64) + 8 ^ 8 * D ^ 64 * ρ :=
      ((hp z hz).2 j hj).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hpow z hz) (by positivity)) (hcost z hz j hj))
    refine (add_le_add (hbound y hy) (hbound x hx)).trans ?_
    dsimp [C]
    calc
      _ ≤ (2 * C₂ * B' + 2 * (8 : ℝ) ^ 8) * D ^ 64 * (u ^ 2 + ρ) := by
        nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ C₂ * B' by positivity)
          (show 0 ≤ D ^ 64 by positivity)) hρ,
          mul_nonneg (show 0 ≤ (8 : ℝ) ^ 8 * D ^ 64 by positivity) (sq_nonneg u)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

end SigmaModel.Orbit
