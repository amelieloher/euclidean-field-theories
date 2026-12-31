module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import SigmaModel.Proofs.Loc.SiteSums.KineticGeometry
import SigmaModel.Proofs.Loc.SiteSums.RootOscillation
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! One-site oscillation of the masked kinetic energy (L2890–L2892). -/

public section

namespace SigmaModel.LocSiteSums

variable {G : Type} [AddCommGroup G] (T : Periods G)
variable {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {S : StepGeometry} {C : ℝ}

private theorem surrogate_bounds (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1)
    {u d : ℝ} (hu : 0 ≤ u) (hd₀ : 0 ≤ d) (hd : d ≤ 2) :
    0 ≤ surrogate S.c₀ S.dStar u d ∧ surrogate S.c₀ S.dStar u d ≤ 4 := by
  have hc₀ : 0 ≤ S.c₀ := by linarith [hv.pos.1, hv.pos.2.1]
  unfold surrogate
  split_ifs with hh
  · refine ⟨by positivity, ?_⟩
    calc
      S.c₀ * d ^ 2 / 2 ≤ 1 * 2 ^ 2 / 2 := by gcongr
      _ ≤ _ := by norm_num
  · have hS₀ := hv.pos.1.le
    have hS₁ : S.dStar ≤ 1 := by linarith [hv.pos.2.1]
    have hu₂ : u ≤ 2 := (le_of_not_ge hh).trans hd
    refine ⟨by positivity, ?_⟩
    calc
      S.dStar * u * d ≤ 1 * 2 * 2 := by gcongr
      _ = _ := by norm_num

open Classical in
private theorem energy_term_near {u b : ℝ} (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1)
    (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u)
    {x : G} {q q' : Config G n} (hq : Set.EqOn q q' ({x} : Set G)ᶜ)
    (e : EdgeOf G) :
    |surrogate S.c₀ S.dStar u ‖T.diff q e‖ - surrogate S.c₀ S.dStar u ‖T.diff q' e‖| ≤
      if T.graphDist e.1 x ≤ kineticRadius S.rStar b then (8 : ℝ) else 0 := by
  classical
  have hR := hv.pos.2.2
  have hu₀ : 0 ≤ u := (by positivity : 0 ≤ (2 * b)⁻¹).trans hu
  split_ifs with he
  · have hA := surrogate_bounds hv hc hu₀ (norm_nonneg (T.diff q e)) (chord_le_two T q e)
    have hB := surrogate_bounds hv hc hu₀ (norm_nonneg (T.diff q' e)) (chord_le_two T q' e)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hA.1, abs_of_nonneg hB.1]; linarith)
  · have hrad := kineticRadius_pos hR hb
    have h₁ : e.1 ≠ x := by
      intro hx
      rw [← hx, graphDist_self] at he
      omega
    have h₂ : T.tip e ≠ x := by
      intro hx
      exact he (hx ▸ (graphDist_tip_le T e).trans hrad)
    rw [Periods.diff, Periods.diff, hq (by simpa using h₂), hq (by simpa using h₁),
      sub_self, abs_zero]

private theorem real_mask_bounds (R u : ℝ) (q : Config G n) (e : EdgeOf G) :
    0 ≤ T.mask R u q e ∧ T.mask R u q e ≤ 1 := by
  unfold Periods.mask
  split <;> norm_num

open Classical in
private theorem masked_square_change {u b : ℝ} (hv : S.IsValid φ L C)
    (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u) (i : ℕ)
    {x : G} {q q' : Config G n} (hq : Set.EqOn q q' ({x} : Set G)ᶜ)
    (e : EdgeOf G) :
    let A (p : Config G n) := S.apply i (bondDiff (T.extend p)) (T.liftBond e)
    |T.mask S.rStar u q e * (‖A q‖ ^ 2 / 2) -
      T.mask S.rStar u q' e * (‖A q'‖ ^ 2 / 2)| ≤
      (if T.graphDist e.1 x ≤ kineticRadius S.rStar b then (2 * C) ^ 2 / 2 else 0) +
      2 * C * ‖A q - A q'‖ := by
  classical
  dsimp only
  let v := S.apply i (bondDiff (T.extend q)) (T.liftBond e)
  let w := S.apply i (bondDiff (T.extend q')) (T.liftBond e)
  let m := T.mask S.rStar u q e
  let m' := T.mask S.rStar u q' e
  change |m * (‖v‖ ^ 2 / 2) - m' * (‖w‖ ^ 2 / 2)| ≤ _
  have hv₂ : ‖v‖ ≤ 2 * C := root_norm_le hv i _ _
  have hw₂ : ‖w‖ ≤ 2 * C := root_norm_le hv i _ _
  have hm := real_mask_bounds T S.rStar u q e
  have hm' := real_mask_bounds T S.rStar u q' e
  have hmask : |(m - m') * (‖v‖ ^ 2 / 2)| ≤
      if T.graphDist e.1 x ≤ kineticRadius S.rStar b then (2 * C) ^ 2 / 2 else 0 := by
    split_ifs with he
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 2 / 2)]
      calc
        _ ≤ 1 * ((2 * C) ^ 2 / 2) := by
          have hdiff : |m - m'| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1, hm'.2],
            by linarith [hm.2, hm'.1]⟩
          gcongr
        _ = _ := one_mul _
    · have heq : m = m' := mask_eq_of_far T hv.pos.2.2 hb hu hq e (lt_of_not_ge he)
      simp [heq]
  have hs : |m' * (‖v‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2)| ≤ 2 * C * ‖v - w‖ := by
    rw [abs_mul, abs_of_nonneg hm'.1, show ‖v‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2 =
      (‖v‖ - ‖w‖) * ((‖v‖ + ‖w‖) / 2) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (‖v‖ + ‖w‖) / 2)]
    have hd : |‖v‖ - ‖w‖| ≤ ‖v - w‖ := abs_norm_sub_norm_le v w
    have hadd : (‖v‖ + ‖w‖) / 2 ≤ 2 * C := by linarith
    calc
      _ ≤ 1 * (‖v - w‖ * (2 * C)) := by
        gcongr
        exact hm'.2
      _ = _ := by ring
  rw [show m * (‖v‖ ^ 2 / 2) - m' * (‖w‖ ^ 2 / 2) =
    (m - m') * (‖v‖ ^ 2 / 2) + m' * (‖v‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2) by ring]
  exact (abs_add_le _ _).trans (add_le_add hmask hs)

theorem kinetic_oscillation [Fintype G] {u b : ℝ} (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1)
    (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u) (i : ℕ)
    {x : G} {q q' : Config G n} (hq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    |T.energy S i u q - T.energy S i u q'| ≤
      (2 * (2 * (4 * S.rStar + 2) + 3) ^ 2 * (8 + (2 * C) ^ 2 / 2) + 32 * C ^ 2) * b ^ 2 := by
  classical
  have hC : 0 ≤ C := by simpa using hv.bound i 0 ∅
  let R := kineticRadius S.rStar b
  let B := Finset.univ.filter fun e : EdgeOf G => T.graphDist e.1 x ≤ R
  let A (e : EdgeOf G) (p : Config G n) := S.apply i (bondDiff (T.extend p)) (T.liftBond e)
  let cost := 8 + (2 * C) ^ 2 / 2
  have hR := hv.pos.2.2
  have hrad : (R : ℝ) ≤ (4 * S.rStar + 2) * b + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcard : (B.card : ℝ) ≤ 2 * (2 * (4 * S.rStar + 2) + 3) ^ 2 * b ^ 2 := by
    have h := nearby_edges_card T x R
    have hr : 2 * (R : ℝ) + 1 ≤ (2 * (4 * S.rStar + 2) + 3) * b := by linarith
    calc
      (B.card : ℝ) ≤ 2 * (2 * (R : ℝ) + 1) ^ 2 := by exact_mod_cast h
      _ ≤ 2 * ((2 * (4 * S.rStar + 2) + 3) * b) ^ 2 := by gcongr
      _ = _ := by ring
  unfold Periods.energy
  refine (abs_sum_sub_le _ _ _).trans ?_
  calc
    _ ≤ ∑ e : EdgeOf G, ((if T.graphDist e.1 x ≤ R then cost else 0) +
        2 * C * ‖A e q - A e q'‖) := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add
        (energy_term_near T hv hc hb hu hq e)
        (masked_square_change T hv hb hu i hq e)).trans_eq ?_)
      dsimp only [R, cost]
      split_ifs <;> ring
    _ = (B.card : ℝ) * cost + 2 * C * (∑ e : EdgeOf G, ‖A e q - A e q'‖) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      simp [B]
    _ ≤ (2 * (2 * (4 * S.rStar + 2) + 3) ^ 2 * b ^ 2) * cost + 2 * C * (16 * C) :=
      add_le_add (mul_le_mul_of_nonneg_right hcard (by dsimp [cost]; positivity))
        (mul_le_mul_of_nonneg_left (root_differences_sum_le T hv i hq) (by positivity))
    _ ≤ _ := by
      dsimp [cost]
      have hh : 1 ≤ b ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg C)]

end SigmaModel.LocSiteSums
