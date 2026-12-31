module

public import SigmaModel.Proofs.Loc.Near.ShortBonds
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summing the exponential edge tails in `LocDerivativeNear` (L2890 and L3008). -/

public section

namespace SigmaModel.LocNear

private theorem distance_price (a : ℝ) (ha : 0 < a) :
    Summable (fun d : ℕ => (d : ℝ) ^ 2 * Real.exp (-a * d)) := by
  have h : ‖Real.exp (-a)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  simpa only [← Real.exp_nat_mul, mul_comm (-a)] using
    (summable_pow_mul_geometric_of_norm_lt_one 2 h)

open Classical in
theorem edge_distance_sum (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (T : Periods G) (x : G) (D : ℝ),
      (∑ e : EdgeOf G, if D ≤ (T.graphDist e.1 x : ℝ) then
        Real.exp (-a * T.graphDist e.1 x) else 0) ≤ C * Real.exp (-a / 2 * D) := by
  let W := fun d : ℕ => 16 * ((d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-a / 2 * d)
  have hW (d : ℕ) : 0 ≤ W d := by dsimp [W]; positivity
  have hWs : Summable W := by
    have hs := (distance_price (a / 2) (by positivity)).comp_injective Nat.succ_injective
    convert hs.mul_left (16 * Real.exp (a / 2)) using 1
    ext d
    simp only [W, Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [show Real.exp (-a / 2 * (d : ℝ)) =
      Real.exp (a / 2) * Real.exp (-(a / 2) * (d + 1 : ℝ)) by rw [← Real.exp_add]; congr 1; ring]
    ring
  refine ⟨1 + ∑' d, W d, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hW), ?_⟩
  intro G _ _ T x D
  let H := (Finset.univ : Finset (EdgeOf G)).image (fun e => T.graphDist e.1 x)
  let w (e : EdgeOf G) :=
    if D ≤ (T.graphDist e.1 x : ℝ) then Real.exp (-a * T.graphDist e.1 x) else 0
  have hsplit (e : EdgeOf G) :
      (∑ d ∈ H, if T.graphDist e.1 x = d then w e else 0) = w e :=
    Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hpiece (d : ℕ) : (∑ e : EdgeOf G, if T.graphDist e.1 x = d then w e else 0) ≤
      Real.exp (-a / 2 * D) * W d := by
    by_cases hD : D ≤ (d : ℝ)
    · let I := nearbyEdges T {x} d
      have hcard : (I.card : ℝ) ≤ 16 * ((d + 1 : ℕ) : ℝ) ^ 2 := by
        have h := nearbyEdges_card T {x} d
        have hh : I.card ≤ 4 * (2 * d + 1) ^ 2 := by simpa [I] using h
        have hcast : (I.card : ℝ) ≤ 4 * (2 * (d : ℝ) + 1) ^ 2 := by exact_mod_cast hh
        refine hcast.trans ?_
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hloc (e : EdgeOf G) : T.graphDist e.1 x = d → e ∈ I := by
        intro he
        refine (mem_nearbyEdges T).mpr ⟨x, by simp, ?_⟩
        rw [← ObsLoads.graphDist_symm T e.1 x, he]
        exact min_le_left _ _
      calc
        _ ≤ ∑ e : EdgeOf G, if e ∈ I then Real.exp (-a * d) else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases he : T.graphDist e.1 x = d
          · simp [he, w, hD, hloc e he]
          · simp [he]; split <;> positivity
        _ = I.card * Real.exp (-a * d) := by
          rw [← Finset.sum_filter]
          simp
        _ ≤ (16 * ((d + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-a / 2 * D) * Real.exp (-a / 2 * d)) := by
          apply mul_le_mul hcard _ (by positivity) (by positivity)
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        _ = _ := by dsimp [W]; ring
    · have hz (e : EdgeOf G) : (if T.graphDist e.1 x = d then w e else 0) = 0 := by
        by_cases he : T.graphDist e.1 x = d <;> simp [he, w, hD]
      simp only [hz, Finset.sum_const_zero]
      positivity
  change (∑ e : EdgeOf G, w e) ≤ _
  calc
    _ = ∑ d ∈ H, ∑ e : EdgeOf G, if T.graphDist e.1 x = d then w e else 0 := by
      simp_rw [Finset.sum_comm (s := H), hsplit]
    _ ≤ ∑ d ∈ H, Real.exp (-a / 2 * D) * W d := Finset.sum_le_sum fun d _ => hpiece d
    _ ≤ Real.exp (-a / 2 * D) * (1 + ∑' d, W d) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hWs.sum_le_tsum _ (fun d _ => hW d)).trans
        (le_add_of_nonneg_left zero_le_one)) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

end SigmaModel.LocNear
