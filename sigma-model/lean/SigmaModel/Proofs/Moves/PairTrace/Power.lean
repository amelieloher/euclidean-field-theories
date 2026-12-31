module

public import SigmaModel.Proofs.Moves.PairTrace.PowerDerivative
public import SigmaModel.Proofs.Moves.PairTrace.Geometry
public import SigmaModel.Proofs.Moves.PairTrace.Young

/-!
# CompactPowerTrace (P2:L1618–1625)
The pair trace, a scaled Young inequality and the square mass ratio.
-/

public section

namespace SigmaModel.PairTrace

open Compact
open scoped InnerProductSpace
noncomputable section

private def scale : ℝ := 2 ^ (5/4 : ℝ)

private theorem scale_pos : 0 < scale := by unfold scale; positivity

private def edgeDeficit {R n : ℕ} (q : Config (Site R R) n) (e : Bond R) : ℝ :=
  1 - ⟪(q e.1 : Amb n), (q e.tip : Amb n)⟫_ℝ

private theorem edgeDeficit_nonneg {R n : ℕ} (q : Config (Site R R) n) (e : Bond R) :
    0 ≤ edgeDeficit q e := by
  have h := abs_real_inner_le_norm (q e.1 : Amb n) (q e.tip : Amb n)
  simp only [show ‖(q e.1 : Amb n)‖ = 1 by simp,
    show ‖(q e.tip : Amb n)‖ = 1 by simp, mul_one, abs_le] at h
  exact sub_nonneg.mpr h.2

private theorem chord_power {R n : ℕ} (q : Config (Site R R) n) (e : Bond R) :
    chord q e ^ p = scale * edgeDeficit q e ^ (5/4 : ℝ) := by
  exact chord_pow_deficit _ _ (by simp) (by simp)

private def edgePath {R n : ℕ} (η : Site R R → ℝ) (q : Config (Site R R) n)
    (i : Fin n) (e : Bond R) (t : ℝ) : ℝ :=
  pairDeficit (η e.1) (η e.tip) (basisSpin i) (q e.1) (q e.tip) t ^ (5/4 : ℝ)

private theorem edgePath_first {R n : ℕ} (η : Site R R → ℝ)
    (q : Config (Site R R) n) (i : Fin n) (e : Bond R) (t : ℝ) :
    HasDerivAt (edgePath η q i e) (deriv (edgePath η q i e) t) t := by
  have h := pair_power_first (η e.1) (η e.tip) (basisSpin i) (q e.1) (q e.tip) t
  exact h.deriv ▸ h

private theorem edgePath_second {R n : ℕ} (η : Site R R → ℝ)
    (q : Config (Site R R) n) (i : Fin n) (e : Bond R) :
    HasDerivAt (deriv (edgePath η q i e)) (deriv (deriv (edgePath η q i e)) 0) 0 := by
  have h := pair_power_second (η e.1) (η e.tip) (basisSpin i) (q e.1) (q e.tip)
  exact h.deriv ▸ h

private theorem flowTrace_power_eq {R n : ℕ} [NeZero R] (η : Site R R → ℝ)
    (q : Config (Site R R) n) :
    flowTrace η (fun v => ∑ e : Bond R, chord v e ^ p) q =
      ∑ e : Bond R, scale * ∑ i : Fin n, deriv (deriv (edgePath η q i e)) 0 := by
  have hcurve (i : Fin n) : (fun t =>
      normalizedExtension (fun v : Config (Site R R) n => ∑ e : Bond R, chord v e ^ p)
        (fun x => projectedFlow (η x) t (basisSpin i) (q x))) =
      fun t => scale * ∑ e : Bond R, edgePath η q i e t := by
    funext t
    rw [normalizedExtension_flow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [chord_power]
    simp [edgePath, edgeDeficit, flowConfig, pairDeficit]
  have hfirst (i : Fin n) :
      deriv (fun t => scale * ∑ e : Bond R, edgePath η q i e t) =
        fun t => scale * ∑ e : Bond R, deriv (edgePath η q i e) t := by
    funext t
    exact ((HasDerivAt.fun_sum fun e _ => edgePath_first η q i e t).const_mul scale).deriv
  have hsecond (i : Fin n) : deriv (deriv (fun t => scale *
      ∑ e : Bond R, edgePath η q i e t)) 0 =
        scale * ∑ e : Bond R, deriv (deriv (edgePath η q i e)) 0 := by
    rw [hfirst]
    exact ((HasDerivAt.fun_sum fun e _ => edgePath_second η q i e).const_mul scale).deriv
  unfold flowTrace
  change (∑ i : Fin n, deriv (deriv (fun t => normalizedExtension _
    (fun x => projectedFlow (η x) t (basisSpin i) (q x)))) 0) = _
  simp_rw [hcurve, hsecond, Finset.mul_sum]
  exact Finset.sum_comm

private theorem edge_trace_bound {R n l : ℕ} [NeZero R] (hn : 4 ≤ n) (hl : 2 ≤ l)
    (q : Config (Site R R) n) (y : Site R R) (η : Site R R → ℝ)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hone : ∀ x ∈ ball y l, η x = 1)
    (hzero : ∀ x ∉ ball y (2*l), η x = 0)
    (hslope : ∀ e : Bond R, |η e.1 - η e.tip| ≤ 2 / (l : ℝ))
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (e : Bond R) :
    let K := (4*(5/4*n)/κ)^(5/4 : ℝ)
    scale * (∑ i : Fin n, deriv (deriv (edgePath η q i e)) 0) ≤
      -(if e.1 ∈ ball y l ∧ e.tip ∈ ball y l then chord q e ^ p else 0) +
      (if e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l) then
        κ * chord q e ^ p + scale*K*(l : ℝ)^(-5/2 : ℝ) else 0) := by
  intro K
  let s := edgeDeficit q e
  let m := chord q e ^ p
  have hs : 0 ≤ s := edgeDeficit_nonneg q e
  have hm : 0 ≤ m := Real.rpow_nonneg (norm_nonneg _) _
  have hmass : m = scale*s^(5/4 : ℝ) := chord_power q e
  have htr := pair_power_trace hn (η e.1) (η e.tip) (hη e.1).1 (hη e.tip).1
    (q e.1) (q e.tip)
  change (∑ i : Fin n, deriv (deriv (edgePath η q i e)) 0) ≤
    -(η e.1 * η e.tip) * s ^ (5/4 : ℝ) +
      (5/4*n) * (η e.1 - η e.tip)^2 * s ^ (1/4 : ℝ) at htr
  have hneg : (if e.1 ∈ ball y l ∧ e.tip ∈ ball y l then m else 0) ≤
      η e.1 * η e.tip * m := by
    split
    · rename_i h
      rw [hone _ h.1, hone _ h.2]
      simp
    · exact mul_nonneg (mul_nonneg (hη e.1).1 (hη e.tip).1) hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have herr : scale * ((5/4*n) * (η e.1 - η e.tip)^2 * s ^ (1/4 : ℝ)) ≤
      (if e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l) then
        κ*m + scale*K*(l : ℝ)^(-5/2 : ℝ) else 0) := by
    split
    · have hy := young_slope (5/4*n) κ (l : ℝ) s (η e.1 - η e.tip)
        (by positivity) hκ hκ1 hL hs (hslope e)
      have hy' := mul_le_mul_of_nonneg_left hy scale_pos.le
      rw [hmass]
      change _ ≤ κ * (scale * s^(5/4 : ℝ)) + scale *
        (4*(5/4*n)/κ)^(5/4 : ℝ)*(l : ℝ)^(-5/2 : ℝ)
      linarith only [hy']
    · rename_i h
      have hout : ¬ (e.1 ∈ ball y (2*l) ∨ e.tip ∈ ball y (2*l)) := by
        intro h'
        have hb := bond_endpoints_ball y e h'
        exact h ⟨ball_subset y (by omega) hb.1, ball_subset y (by omega) hb.2⟩
      rw [not_or] at hout
      rw [hzero _ hout.1, hzero _ hout.2]
      simp
  have hh := mul_le_mul_of_nonneg_left htr scale_pos.le
  change _ ≤ -(if e.1 ∈ ball y l ∧ e.tip ∈ ball y l then m else 0) +
      (if e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l) then
        κ*m + scale*K*(l : ℝ)^(-5/2 : ℝ) else 0)
  have hneg' : (if e.1 ∈ ball y l ∧ e.tip ∈ ball y l then m else 0) ≤
      η e.1 * η e.tip * (scale * s^(5/4 : ℝ)) := by
    rw [← hmass]
    exact hneg
  linarith only [hh, hneg', herr]

private theorem sum_square_error {R n l : ℕ} [NeZero R] (hR : 100*l ≤ R)
    (hl : 2 ≤ l) (q : Config (Site R R) n) (y : Site R R) (κ K : ℝ)
    (hK : 0 ≤ K) :
    (∑ e : Bond R, if e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l) then
      κ * chord q e ^ p + scale*K*(l : ℝ)^(-5/2 : ℝ) else 0) ≤
      κ * squarePower q y (4*l) + (162*scale*K)*(l : ℝ)^(2-p) := by
  classical
  let S := Finset.univ.filter fun e : Bond R => e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l)
  have hmass : (∑ e ∈ S, chord q e ^ p) = squarePower q y (4*l) := by
    unfold squarePower
    exact Finset.sum_filter _ _
  rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum]
  change κ * (∑ e ∈ S, chord q e ^ p) +
    ∑ _e ∈ S, scale*K*(l : ℝ)^(-5/2 : ℝ) ≤ _
  rw [hmass, Finset.sum_const, nsmul_eq_mul]
  have hcard : S.card ≤ 2*(2*(4*l)+1)^2 := square_bonds_card y (by omega)
  have hcard' : (S.card : ℝ) ≤ 162*(l : ℝ)^2 := by
    have h := (show (S.card : ℝ) ≤ 2*(2*(4*(l : ℝ))+1)^2 by exact_mod_cast hcard)
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  have hL : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h := mul_le_mul_of_nonneg_right hcard'
    (mul_nonneg (mul_nonneg scale_pos.le hK) (Real.rpow_nonneg hL.le (-5/2 : ℝ)))
  have he : (l : ℝ)^2 * (l : ℝ)^(-5/2 : ℝ) = (l : ℝ)^(2-p) := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    norm_num [p]
  calc
    _ ≤ κ * squarePower q y (4*l) +
        162*(l : ℝ)^2*(scale*K*(l : ℝ)^(-5/2 : ℝ)) := add_le_add_right h _
    _ = _ := by rw [show 162*(l : ℝ)^2*(scale*K*(l : ℝ)^(-5/2 : ℝ)) =
          (162*scale*K)*((l : ℝ)^2 * (l : ℝ)^(-5/2 : ℝ)) by ring, he]

end
end SigmaModel.PairTrace

namespace SigmaModel

open Compact PairTrace

theorem CompactPowerTrace.proof : CompactPowerTrace.Stmt := by
  intro n hn N hN
  let κ : ℝ := 1 / (2*(N+1))
  let K : ℝ := (4*(5/4*n)/κ)^(5/4 : ℝ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    rw [div_le_iff₀ (by positivity : 0 < 2*(N+1))]
    linarith
  have hκN : κ*N ≤ 1/2 := by
    dsimp [κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*(N+1))]
    ring_nf
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1/2, 162*scale*K, by norm_num, mul_pos (mul_pos (by norm_num) scale_pos) hK, ?_⟩
  intro R l _ hl hR y q hratio η hη hone hzero hslope
  dsimp only
  rw [flowTrace_power_eq]
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Bond R))) =>
    edge_trace_bound hn hl q y η hη hone hzero hslope κ hκ hκ1 e)
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  change _ ≤ -squarePower q y l +
    (∑ e : Bond R, if e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l) then
      κ * chord q e ^ p + scale*K*(l : ℝ)^(-5/2 : ℝ) else 0) at hsum
  have herr := sum_square_error hR hl q y κ K hK.le
  have hmass : 0 ≤ squarePower q y l := by
    unfold squarePower
    apply Finset.sum_nonneg
    intro e _
    split
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hratio' := mul_le_mul_of_nonneg_left hratio hκ.le
  have hsmall := mul_le_mul_of_nonneg_right hκN hmass
  linarith only [hsum, herr, hratio', hsmall]

end SigmaModel

