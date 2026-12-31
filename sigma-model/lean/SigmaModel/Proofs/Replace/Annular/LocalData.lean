module

public import SigmaModel.Proofs.Replace.Annular.Geometry
public import SigmaModel.Proofs.Replace.Annular.EnergyBounds
public import SigmaModel.Statements.Replace.Filling

/-! Geometry and admissibility of the filled endpoint, P2:L1411 and L1425. -/

public section

namespace SigmaModel.Replace

open Compact

structure AnnularData {R : ℕ} [NeZero R] (P : Problem R) (l : ℝ) : Prop where
  localData : P.Local
  u_le_one : P.u ≤ 1
  lower : 8/P.u ≤ l
  upper : l ≤ P.u^(-5/4:ℝ)

namespace AnnularData

variable {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ} (H : AnnularData P l)
include H

theorem u_pos : 0 < P.u := (delta_pos H.localData.1).trans_le H.localData.2.2.1

theorem lambda_pos : 0 < Replace.lambda P.d := by
  unfold Replace.lambda
  have hd := delta_pos H.localData.1
  have hz := H.localData.1.2.2.1
  positivity

theorem scale_ge_one : 1 ≤ scale (Replace.lambda P.d) P.u := by
  unfold scale
  linarith [mul_nonneg H.lambda_pos.le (Real.sqrt_nonneg P.u)]

theorem l_ge_eight : 8 ≤ l := by
  refine le_trans ?_ H.lower
  rw [le_div_iff₀ H.u_pos]
  linarith [H.u_le_one]

theorem floor_ge : 8 ≤ radius l := by
  have h := Nat.floor_mono H.l_ge_eight
  simpa [radius] using h

theorem floor_le : (radius l : ℝ) ≤ l := Nat.floor_le (by linarith [H.l_ge_eight])

theorem floor_half : l/2 ≤ (radius l : ℝ) := by
  have h := Nat.lt_floor_add_one l
  change l < (radius l : ℝ)+1 at h
  linarith [H.l_ge_eight]

theorem side : 2000*(radius l+P.s₀+1) ≤ R := by
  have hδ := delta_pos H.localData.1
  have h := Real.rpow_le_rpow_of_nonpos hδ H.localData.2.2.1
    (show (-5/4:ℝ) ≤ 0 by norm_num)
  have hr : (radius l : ℝ) ≤ P.d.δ^(-5/4:ℝ) := H.floor_le.trans (H.upper.trans h)
  have hh := H.localData.2.2.2.1
  exact_mod_cast (show (2000:ℝ)*((radius l : ℝ)+P.s₀+1) ≤ R by linarith)

theorem radius_candidate {m : ℕ} (hm : 2*l ≤ m) (hm' : m ≤ 3*radius l) :
    2 ≤ m ∧ 4*m+3 ≤ R := by
  have hm2 : (2:ℝ) ≤ m := by linarith [H.l_ge_eight]
  have hh := H.side
  exact ⟨by exact_mod_cast hm2, by omega⟩

theorem radius_support {m : ℕ} (hm : m ≤ 3*radius l) :
    m ≤ radius (4*P.u^(-5/4:ℝ)) := by
  have hmr : (m:ℝ) ≤ 3*(radius l : ℝ) := by exact_mod_cast hm
  have hp := Real.rpow_pos_of_pos H.u_pos (-5/4:ℝ)
  have h : (m:ℝ) ≤ 4*P.u^(-5/4:ℝ) := by linarith [H.floor_le, H.upper]
  exact Nat.le_floor h

theorem radius_large : 12*radius l ≤ radius (50*P.u^(-5/4:ℝ)) := by
  apply Nat.le_floor
  push_cast
  linarith [H.floor_le, H.upper, Real.rpow_pos_of_pos H.u_pos (-5/4:ℝ)]

theorem radius_touching : radius (4*P.u^(-5/4:ℝ))+1 ≤ radius (50*P.u^(-5/4:ℝ)) := by
  have hp : 1 ≤ P.u^(-5/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
      (show (-5/4:ℝ) ≤ 0 by norm_num)
  have hh : (radius (4*P.u^(-5/4:ℝ)) : ℝ) ≤ 4*P.u^(-5/4:ℝ) :=
    Nat.floor_le (by positivity)
  apply Nat.le_floor
  push_cast
  linarith

theorem small_on_large (e : Bond R)
    (he : e ∈ insideBonds (ball P.x (radius (50*P.u^(-5/4:ℝ))))) :
    chord P.q e ≤ 2*P.u := H.localData.2.2.2.2 e he

end AnnularData

structure Filled {R : ℕ} [NeZero R] (P : Problem R) (m : ℕ) (M : ℝ)
    (v : Config (Site R R) 3) : Prop where
  eq_out : ∀ y ∉ ball P.x (m-1), v y = P.q y
  max_bound : ∀ e ∈ insideBonds (ball P.x m), chord v e ≤ M*P.u
  power_bound : ∀ j : ℝ, j = 2 ∨ j = p →
    ∑ e ∈ insideBonds (ball P.x m), chord v e ^ j ≤
      (M/4)*min (m*boundaryPower P.q P.x m j)
        ((m:ℝ)^(1/j)*boundaryPower P.q P.x m j^(1-1/j))

namespace Filled

variable {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ} {m : ℕ} {M : ℝ}
    {v : Config (Site R R) 3}

theorem exists_filled (H : AnnularData P l) (hM : 10 < M)
    (hfill : CompactReplaceFillAt (M/4)) (hm : 2*l ≤ m) (hm' : m ≤ 3*radius l) :
    ∃ v : Config (Site R R) 3, Filled P m M v := by
  obtain ⟨hm2, hside⟩ := H.radius_candidate hm hm'
  obtain ⟨v, hv, hmax, hpow⟩ := hfill R m hm2 hside P.x P.q
  refine ⟨v, hv, ?_, hpow⟩
  intro e he
  have h : chord v e ≤ (M/4)*(2*P.u) := hmax (2*P.u) (by positivity [H.u_pos])
    (fun e he => H.small_on_large e
      (annular_insideBonds_mono (ball_mono_radius P.x (hm'.trans (by
        have h := H.radius_large
        omega))) (boundaryBonds_subset P.x m he))) e he
  nlinarith [H.u_pos]

theorem chord_bound (H : AnnularData P l) (hf : Filled P m M v) (hM : 10 < M)
    (hm : 1 ≤ m) (e : Bond R)
    (he : e ∈ insideBonds (ball P.x (radius (50*P.u^(-5/4:ℝ))))) :
    chord v e ≤ M*P.u := by
  by_cases h : e ∈ insideBonds (ball P.x m)
  · exact hf.max_bound e h
  · rw [chord_eq_outside_inner P.x m hm P.q v hf.eq_out e h]
    exact (H.small_on_large e he).trans (by nlinarith [H.u_pos])

theorem chart (H : AnnularData P l) (hf : Filled P m M v) (hm : 1 ≤ m)
    (hsmall : M*P.u < P.d.τ/8) : v ∈ Compact.chart (P.d.τ/8) := by
  intro e
  by_cases h : e ∈ insideBonds (ball P.x m)
  · exact (hf.max_bound e h).trans_lt hsmall
  · rw [chord_eq_outside_inner P.x m hm P.q v hf.eq_out e h]
    exact H.localData.2.1 e

theorem eq_off (hf : Filled P m M v) {r : ℕ} (hm : m ≤ r) :
    ∀ y ∉ ball P.x r, v y = P.q y := by
  intro y hy
  exact hf.eq_out y (fun h => hy (ball_mono_radius P.x (by omega) h))

theorem touching_bound (H : AnnularData P l) (hf : Filled P m M v) (hM : 10 < M)
    (hm : 1 ≤ m) :
    ∀ e ∈ touchingBonds (ball P.x (radius (4*P.u^(-5/4:ℝ)))), chord v e ≤ M*P.u := by
  intro e he
  simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and] at he
  apply hf.chord_bound H hM hm
  apply annular_insideBonds_mono (ball_mono_radius P.x H.radius_touching)
  apply edge_touches_inner P.x (radius (4*P.u^(-5/4:ℝ))+1) (by omega)
  simpa using he

end Filled
end SigmaModel.Replace
