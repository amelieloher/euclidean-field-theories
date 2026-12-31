module

public import SigmaModel.Proofs.Step.Orbit.ArrayJets
public import SigmaModel.Proofs.Step.Long.Chart
public import SigmaModel.Proofs.Step.OrbitSupport.Rotation

/-! The relative predictor splitting in the old term's anchored rotation units
(L1836–L1839 and L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore MovedLongAux ObsLoads OrbitSupport

theorem weighted_array_jets (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup E] [NormedSpace ℝ E] (g : StepGrid), g.IsLawful →
      ∀ (P : Lattice → Lattice → ℝ),
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      ∀ (o : Lattice) (r : ℕ) (I S : Finset Lattice) (v : Lattice → D → E)
        (x : D) (A u : ℝ) (γ : Bool × Bool × Bool),
      0 ≤ A → 0 < u →
      (∀ z ∈ S, LiftFlatScore.JetAt r (v z) x (A * u * (1 + euclNorm z) ^ 8)) →
      let w (i : I) := u * (1 + (Periods.plane.graphDist i o : ℝ)) ^ 8
      let d (i : I) := turnAt γ o i - o
      let a := fun t (i : I) => (w i)⁻¹ • ∑ z ∈ S, predLinear g P o (d i) z • v z t
      let b := fun t (i : I) => (w i)⁻¹ • ∑ z ∈ S, predQuadratic g P o (d i) z • v z t
      let e := fun t (i : I) => (w i)⁻¹ • ∑ z ∈ S,
        (predArray g P o (d i) z - predLinear g P o (d i) z -
          predQuadratic g P o (d i) z) • v z t
      LiftFlatScore.JetAt r a x (K * A / g.side) ∧
      LiftFlatScore.JetAt r b x (K * A / (g.side : ℝ) ^ 2) ∧
      LiftFlatScore.JetAt r e x (K * A / (g.side : ℝ) ^ 3) := by
  classical
  obtain ⟨K, hK, h⟩ := pred_array_jets c B hc hB
  refine ⟨K, hK, ?_⟩
  intro D E _ _ _ _ g hg P hP o r I S v x A u γ hA hu hv w d a b e
  have hw (i : I) : 0 < w i := by dsimp [w]; positivity
  have hd (i : I) : euclNorm (d i) ≤ (Periods.plane.graphDist i o : ℝ) := by
    have he := turnAt_graphDist γ o o i
    rw [turnAt_self, plane_graphDist] at he
    rw [graphDist_symm]
    exact (euclNorm_le_stepNorm (d i)).trans (by exact_mod_cast he.le)
  have hpow (i : I) (j : ℕ) (hj : j ≤ 8) :
      euclNorm (d i) ^ j ≤ (1 + (Periods.plane.graphDist i o : ℝ)) ^ 8 := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hd i) _).trans ?_
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hj)
  have hside : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  constructor
  · apply pi_budget (by positivity)
    intro i
    have hi := (h g hg P hP o (d i) r S v x (A * u) (by positivity) hv).1.smul (w i)⁻¹
    refine hi.mono ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw i))]
    calc
      _ ≤ (w i)⁻¹ * (K * ((1 + (Periods.plane.graphDist i o : ℝ)) ^ 8 / g.side) *
          (A * u)) := by
        gcongr
        simpa using hpow i 1 (by decide)
      _ = _ := by dsimp [w]; field_simp [hu.ne', hside.ne']
  constructor
  · apply pi_budget (by positivity)
    intro i
    have hi := (h g hg P hP o (d i) r S v x (A * u) (by positivity) hv).2.1.smul (w i)⁻¹
    refine hi.mono ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw i)), div_pow]
    calc
      _ ≤ (w i)⁻¹ * (K * ((1 + (Periods.plane.graphDist i o : ℝ)) ^ 8 /
          (g.side : ℝ) ^ 2) * (A * u)) := by gcongr; exact hpow i 2 (by decide)
      _ = _ := by dsimp [w]; field_simp [hu.ne', hside.ne']
  · apply pi_budget (by positivity)
    intro i
    have hi := (h g hg P hP o (d i) r S v x (A * u) (by positivity) hv).2.2.smul (w i)⁻¹
    refine hi.mono ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw i))]
    calc
      _ ≤ (w i)⁻¹ * (K * (1 + (Periods.plane.graphDist i o : ℝ)) ^ 8 /
          (g.side : ℝ) ^ 3 * (A * u)) := by
        gcongr <;> first | exact hd i | exact add_nonneg zero_le_one (Real.sqrt_nonneg _)
      _ = _ := by dsimp [w]; field_simp [hu.ne', hside.ne']

end SigmaModel.Orbit

