module

public import SigmaModel.Defs.Replace.Energy
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.Abel

/-! # Square geometry for the comparison estimate (P2:L1292–1315). -/

public section

open SigmaModel.Compact
open SigmaModel.Bg SigmaModel.Bg.PathGeometry SigmaModel.CostTuples

namespace SigmaModel.Replace.Compare

variable {R : ℕ} [NeZero R]

/-- A site in a square of radius r has a centered offset bounded in each coordinate. -/
theorem ball_coord {o x : Site R R} {r : ℕ} (hx : x ∈ ball o r) :
    (x.1-o.1).valMinAbs.natAbs ≤ r ∧ (x.2-o.2).valMinAbs.natAbs ≤ r := by
  obtain ⟨i, hi, j, hj, he⟩ := mem_square_coords.mp hx
  have h₁ : x.1-o.1 = ((i : ℤ)-(r : ℤ) : ℤ) := by
    rw [he]
    simp [squareCorner]
    ring
  have h₂ : x.2-o.2 = ((j : ℤ)-(r : ℤ) : ℤ) := by
    rw [he]
    simp [squareCorner]
    ring
  constructor
  · exact (ZMod.natAbs_min_of_le_div_two R _ _ ((ZMod.coe_valMinAbs _).trans h₁)
      (ZMod.natAbs_valMinAbs_le _)).trans (by omega)
  · exact (ZMod.natAbs_min_of_le_div_two R _ _ ((ZMod.coe_valMinAbs _).trans h₂)
      (ZMod.natAbs_valMinAbs_le _)).trans (by omega)

omit [NeZero R] in
/-- Conversely, bounded centered offsets give membership in the coordinate square. -/
theorem mem_ball_of_coord {o x : Site R R} {r : ℕ}
    (h₁ : (x.1-o.1).valMinAbs.natAbs ≤ r) (h₂ : (x.2-o.2).valMinAbs.natAbs ≤ r) :
    x ∈ ball o r := by
  let a := (x.1-o.1).valMinAbs
  let b := (x.2-o.2).valMinAbs
  have ha : a.natAbs ≤ r := h₁
  have hb : b.natAbs ≤ r := h₂
  have hna : 0 ≤ a + (r : ℤ) := by omega
  have hnb : 0 ≤ b + (r : ℤ) := by omega
  refine mem_square_coords.mpr ⟨(a+r).toNat, by omega, (b+r).toNat, by omega, ?_⟩
  have hca : (((a+r).toNat : ℕ) : ZMod R) = (a : ZMod R) + (r : ZMod R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hna, Int.cast_add, Int.cast_natCast]
  have hcb : (((b+r).toNat : ℕ) : ZMod R) = (b : ZMod R) + (r : ZMod R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnb, Int.cast_add, Int.cast_natCast]
  apply Prod.ext
  · simp [squareCorner, hca, a]
  · simp [squareCorner, hcb, b]

theorem siteDist_of_mem_ball {o x : Site R R} {r : ℕ} (hx : x ∈ ball o r) :
    siteDist o x ≤ 2*r := by
  obtain ⟨h₁,h₂⟩ := ball_coord hx
  rw [dist_centered]
  simp only [centeredSite, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_sub,
    Prod.snd_sub]
  omega

omit [NeZero R] in
theorem mem_ball_of_siteDist {o x : Site R R} {r : ℕ} (hx : siteDist o x ≤ r) :
    x ∈ ball o r := by
  apply mem_ball_of_coord
  · exact centered_coord_small o x r hx 0
  · exact centered_coord_small o x r hx 1

theorem ball_mono {o : Site R R} {r s : ℕ} (h : r ≤ s) : ball o r ⊆ ball o s := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := ball_coord hx
  exact mem_ball_of_coord (h₁.trans h) (h₂.trans h)

/-- The hypotheses used for the geometric bounds on the Dirichlet region. -/
structure LocalBox (P : Problem R) (l : ℝ) : Prop where
  localData : P.Local
  small : P.u ≤ 1
  largeRadius : 64 ≤ l
  radiusBound : l ≤ 1 / P.u

namespace LocalBox

variable {P : Problem R} {l : ℝ} (H : LocalBox P l)
include H

theorem delta_pos : 0 < P.d.δ := H.localData.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem u_pos : 0 < P.u := H.delta_pos.trans_le H.localData.2.2.1

theorem tau_pos : 0 < P.d.τ := H.localData.1.2.2.2.2.1

theorem u_lt_tau : P.u < P.d.τ/8 := H.localData.2.1 P.central

theorem lam_pos : 0 < lambda P.d := by
  unfold lambda
  exact mul_pos H.localData.1.2.2.1 (Real.rpow_pos_of_pos H.delta_pos _)

theorem inv_le_range : 1 / P.u ≤ P.u ^ (-5/4:ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge H.u_pos H.small (by norm_num)

theorem side_large : 2000 / P.u ≤ R := by
  have h := H.localData.2.2.2.1
  have hd : P.u ^ (-5/4:ℝ) ≤ P.d.δ ^ (-5/4:ℝ) :=
    Real.rpow_le_rpow_of_nonpos H.delta_pos H.localData.2.2.1 (by norm_num)
  have h' := H.inv_le_range.trans hd
  simp only [div_eq_mul_inv, one_mul] at h' ⊢
  linarith [Nat.cast_nonneg (α := ℝ) P.s₀]

theorem radius_le : (radius (l/2) : ℝ) ≤ l/2 :=
  Nat.floor_le (by linarith [H.largeRadius])

theorem radius_pos : 1 ≤ radius (l/2) := by
  unfold radius
  exact Nat.le_floor (by push_cast; linarith [H.largeRadius])

theorem radius_side : 8 * radius (l/2) + 4 ≤ R := by
  have hi : 1 / P.u ≥ l := H.radiusBound
  have hs := H.side_large
  have hr := H.radius_le
  simp only [div_eq_mul_inv, one_mul] at hi hs
  exact_mod_cast (show 8*(radius (l/2):ℝ)+4 ≤ R by linarith [H.largeRadius])

theorem mem_stationary {x : Site R R} (hx : x ∈ ball P.x (radius (l/2))) :
    x ∈ ball P.x (radius (6/P.u)) := by
  apply mem_ball_of_siteDist
  apply (siteDist_of_mem_ball hx).trans
  unfold radius
  apply Nat.le_floor
  push_cast
  have hr := H.radius_le
  have hb := H.radiusBound
  simp only [div_eq_mul_inv, one_mul] at hb ⊢
  change (2:ℝ)*(radius (l/2):ℝ) ≤ 6 * P.u⁻¹
  linarith

theorem mem_large_square {x : Site R R} (hx : siteDist P.x x ≤ 4/P.u) :
    x ∈ ball P.x (radius (50*P.u^(-5/4:ℝ))) := by
  apply mem_ball_of_siteDist
  unfold radius
  apply Nat.le_floor
  calc
    (siteDist P.x x : ℝ) ≤ 4/P.u := hx
    _ ≤ 50*P.u^(-5/4:ℝ) := by
      have hi := H.inv_le_range
      simp only [div_eq_mul_inv, one_mul] at hi ⊢
      linarith [Real.rpow_nonneg H.u_pos.le (-5/4:ℝ)]

theorem siteDist_le_inv {x : Site R R} (hx : x ∈ ball P.x (radius (l/2))) :
    (siteDist P.x x : ℝ) ≤ 1/P.u := by
  have hd : (siteDist P.x x : ℝ) ≤ 2 * (radius (l/2) : ℝ) := by
    exact_mod_cast siteDist_of_mem_ball hx
  linarith [H.radius_le, H.radiusBound]

theorem short_chord_near {x : Site R R} (hx : x ∈ ball P.x (radius (l/2)))
    (e : Bond R) (he : (bondDistance x e : ℝ) ≤ 1/P.u) :
    chord P.q e ≤ 2*P.u := by
  have hstep : siteDist e.1 e.tip ≤ 1 := dist_step_le e
  have hbase : (siteDist x e.1 : ℝ) ≤ 1/P.u + 1 := by
    unfold bondDistance at he
    rw [Nat.cast_min] at he
    rcases min_le_iff.mp he with h | h
    · linarith
    · have h' := dist_triangle x e.tip e.1
      rw [dist_comm e.tip e.1] at h'
      have h'' : (siteDist x e.1 : ℝ) ≤ siteDist x e.tip + siteDist e.1 e.tip :=
        by exact_mod_cast h'
      linarith [show (siteDist e.1 e.tip : ℝ) ≤ 1 by exact_mod_cast hstep]
  have htip : (siteDist x e.tip : ℝ) ≤ 1/P.u + 1 := by
    unfold bondDistance at he
    rw [Nat.cast_min] at he
    rcases min_le_iff.mp he with h | h
    · have h' : (siteDist x e.tip : ℝ) ≤ siteDist x e.1 + siteDist e.1 e.tip :=
        by exact_mod_cast dist_triangle x e.1 e.tip
      linarith [show (siteDist e.1 e.tip : ℝ) ≤ 1 by exact_mod_cast hstep]
    · linarith
  have hu1 : 1 ≤ 1/P.u := (le_div_iff₀ H.u_pos).mpr (by linarith [H.small])
  have hlocal (y : Site R R) (hy : (siteDist x y : ℝ) ≤ 1/P.u+1) :
      y ∈ ball P.x (radius (50*P.u^(-5/4:ℝ))) := by
    apply H.mem_large_square
    have ht : (siteDist P.x y : ℝ) ≤ siteDist P.x x + siteDist x y :=
      by exact_mod_cast dist_triangle P.x x y
    have hi := H.siteDist_le_inv hx
    simp only [div_eq_mul_inv, one_mul] at hi hy hu1 ⊢
    linarith
  apply H.localData.2.2.2.2 e
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hlocal e.1 hbase, Finset.mem_univ _⟩, hlocal e.tip htip⟩

theorem chord_dist_bound {x : Site R R} (hx : x ∈ ball P.x (radius (l/2)))
    (y : Site R R) :
    ‖(P.q y : Amb 3)-(P.q x : Amb 3)‖ ≤ 2*P.u*siteDist x y := by
  by_cases hd : (siteDist x y : ℝ) ≤ 1/P.u
  · have h := (TorusPaths.proof R R x y).2.2.2.2.2.2.2.2.2 (Amb 3)
      (fun x => (P.q x : Amb 3))
    calc
      _ ≤ ∑ j, ‖pathIncrement (fun x => (P.q x : Amb 3)) x y j‖ := h.2.1
      _ ≤ ∑ j : Fin (coordinatePath (centeredSite (y-x))).length, 2*P.u := by
        apply Finset.sum_le_sum
        intro j hj
        have hv := bond_vertices x y j
        let e : Bond R := pathBond x y j
        have hb : bondDistance x e ≤ siteDist x y := by
          dsimp only at hv
          unfold bondDistance
          split at hv
          · have hbase : siteDist x e.1 = (j : ℕ) := by
              rw [hv.1, dist_vertex x y j.isLt.le]
            exact (min_le_left _ _).trans (hbase.trans_le (j.isLt.le.trans_eq
              (path_length x y)))
          · have ht : siteDist x e.tip = (j : ℕ) := by
              rw [Bond.tip, hv.2, dist_vertex x y j.isLt.le]
            exact (min_le_right _ _).trans (ht.trans_le (j.isLt.le.trans_eq
              (path_length x y)))
        have hshort := H.short_chord_near hx e
          ((by exact_mod_cast hb : (bondDistance x e : ℝ) ≤ siteDist x y).trans hd)
        unfold pathIncrement
        split <;> simpa [e, chord, Bond.tip, norm_sub_rev] using hshort
      _ = _ := by simp [path_length, mul_comm]
  · have hnorm : ‖(P.q y : Amb 3)-(P.q x : Amb 3)‖ ≤ 2 := by
      simpa [one_add_one_eq_two] using norm_sub_le (P.q y : Amb 3) (P.q x : Amb 3)
    apply hnorm.trans
    have hh : 1 ≤ P.u * siteDist x y := by
      have := (div_le_iff₀ H.u_pos).mp (not_le.mp hd).le
      linarith
    linarith

end LocalBox

end SigmaModel.Replace.Compare
